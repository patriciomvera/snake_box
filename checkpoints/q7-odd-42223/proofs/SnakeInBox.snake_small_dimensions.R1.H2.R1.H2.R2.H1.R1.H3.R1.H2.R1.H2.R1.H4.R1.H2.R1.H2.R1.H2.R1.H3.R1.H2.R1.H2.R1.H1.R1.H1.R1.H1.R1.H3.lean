import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (lf 155653) (lf 3154468903) (lf 977398781112287384) (lf 70926889394241)) (node (lf 1286291) (lf 12752216218) (lf 1843297) (lf 3506473)) (node (lf 2214846487) (lf 55531042054213) (lf 132506789388489) (lf 3473761)) (node (lf 125355869667490) (lf 62128917192777) (lf 1974385) (lf 1966192))) (node (node (lf 9740205143287027277828) (lf 1450033) (lf 53332555767885) (lf 3195139)) (node (lf 10256777044239291965458) (lf 35738356211743) (lf 9445746397715736690848) (lf 3277119)) (node (lf 14966841503) (lf 179226167279687) (lf 62129722712109) (lf 3162479)) (node (lf 127005338443943) (lf 14430150867) (lf 9445818464106941382832) (lf 127005338443943))) (node (node (lf 253969) (lf 132503030849709) (lf 139103322218709) (lf 3162383)) (node (lf 10330573015638421454856) (lf 140200686117039) (lf 130307497681093) (lf 3408201)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 139104127639725) (lf 3391869)) (node (lf 11879653543) (lf 1761367) (lf 1040491) (lf 11879653543))) (node (node (lf 11879456905) (lf 34638307581975) (lf 53332690001951) (lf 3522841)) (node (lf 120409073885339) (lf 35738356162593) (lf 62129454243941) (lf 3539285)) (node (lf 8265006124671490523280) (lf 5436448781) (lf 69826572574767) (lf 123156577386536)) (node (lf 129205167022243) (lf 53332287348809) (lf 141304358887615) (lf 129205167022243)))) (node (node (node (lf 1327250) (lf 7449468967) (lf 14967087323) (lf 141304359002305)) (node (lf 1745053) (lf 35738222026781) (lf 106389051217826615441096736) (lf 3309867)) (node (lf 6375596055) (lf 55531042021381) (lf 1080992019110461608) (lf 3375461)) (node (lf 30239724216359) (lf 12396716465226405969936) (lf 111225898279995991998988336) (lf 30239724216359))) (node (node (lf 110512261243017) (lf 62126769446959) (lf 53332555702301) (lf 3350935)) (node (lf 118209782161559) (lf 34638576148527) (lf 15369789603) (lf 3408193)) (node (lf 35736342749209) (lf 14362935495) (lf 62129722662989) (lf 3342703)) (node (lf 1035923583082487970) (lf 14430134419) (lf 1859795) (lf 1035923583082487970))) (node (node (lf 1433745) (lf 106114751766673) (lf 139103322218653) (lf 3293455)) (node (lf 10330573028833030774792) (lf 140200551866551) (lf 1612349146718330950) (lf 3195211)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 139104396091565) (lf 3506557)) (node (lf 1400875) (lf 1540279456911376406) (lf 2072701) (lf 1400875))) (node (node (lf 14027202705) (lf 105015642742935) (lf 12913153249393756520478) (lf 3391773)) (node (lf 1286173) (lf 96718788228421268288241696) (lf 62129454243881) (lf 3490135)) (node (lf 1368227) (lf 14027432133) (lf 13503584176538450182190) (lf 117659958689846)) (node (lf 59926672416781) (lf 53332287332377) (lf 1153061708850118846) (lf 59926672416781)))) (node (node (node (lf 1170973287317045253) (lf 12819243183) (lf 14967070875) (lf 141304224686305)) (node (lf 47830433718291) (lf 68723839311901) (lf 123710025212121) (lf 3522861)) (node (lf 10805829783) (lf 125907840344261) (lf 7449960491) (lf 3506533)) (node (lf 56628003266595) (lf 132506252353741) (lf 132507192107217) (lf 56628003266595))) (node (node (lf 15944059559941) (lf 35737416605713) (lf 68725718556701) (lf 3514795)) (node (lf 118209782210711) (lf 96114251522628260181950494) (lf 1053968771944571042) (lf 3522881)) (node (lf 35736342732825) (lf 48933703852103) (lf 62129722466349) (lf 3457393)) (node (lf 57727649128487) (lf 51133264076869) (lf 17114783927) (lf 57727649128487))) (node (node (lf 1140957193) (lf 132504104607913) (lf 8265136760400524181660) (lf 3424531)) (node (lf 972865490711134344) (lf 140200551833759) (lf 1612349146650951718) (lf 3178833)) (node (lf 123708011454621) (lf 1794253) (lf 139104127393965) (lf 3408255)) (node (lf 58827831877675) (lf 9076798002144061571222) (lf 17181941996) (lf 58827831877675))) (node (node (lf 150634838016019) (lf 135252212498582) (lf 140202833862875) (lf 3522847)) (node (lf 10478164998020239958042) (lf 141300197744801) (lf 57731139051561) (lf 3211615)) (node (lf 15235080355) (lf 15906480325) (lf 132507192058031) (lf 1638472)) (node (lf 90673421238059478307651596) (lf 119311441764553) (lf 2105473) (lf 90673421238059478307651596)))) (node (node (node (lf 40134925950981) (lf 16040452267) (lf 53332555817045) (lf 1157564758318907584)) (node (lf 30238650327059) (lf 35738356244535) (lf 9445746397716005191888) (lf 3473719)) (node (lf 12819095707) (lf 125358017413317) (lf 16040943787) (lf 3457383)) (node (lf 10847144912193109418018) (lf 123709085524113) (lf 9445818464107210014928) (lf 10847144912193109418018))) (node (node (lf 9887797112474236461060) (lf 62126769446953) (lf 123709890977949) (lf 3227913)) (node (lf 1253401) (lf 140200686117051) (lf 1603340847951945796) (lf 3162439)) (node (lf 53330676293661) (lf 99135754527523827993837576) (lf 132507057873125) (lf 3449251)) (node (lf 10920940896786848227366) (lf 186922882998340) (lf 1040509) (lf 10920940896786848227366))) (node (node (lf 82209907429036952849055752) (lf 8855301943827497320616) (lf 1826911) (lf 3408153)) (node (lf 50031738724379) (lf 1581121) (lf 9076843046387410583718) (lf 3391829)) (node (lf 123708011454609) (lf 1679437) (lf 62129856929895) (lf 102264782405656)) (node (lf 102815948431523) (lf 1777753) (lf 8523735135) (lf 102815948431523))) (node (node (lf 10403111059) (lf 31339772715033) (lf 140202699612375) (lf 3375401)) (node (lf 10537361549) (lf 1153027620231053472) (lf 128108608659657) (lf 3342687)) (node (lf 1876131) (lf 1712209) (lf 1080995317913796782) (lf 1835104)) (node (lf 1433647) (lf 123709622493385) (lf 70927023743041) (lf 1433647))))) (node (node (node (node (lf 286725) (lf 4228243499) (lf 1794139) (lf 70926084087873)) (node (lf 1745043) (lf 12550750362) (lf 53332690051153) (lf 3522857)) (node (lf 2080595991) (lf 46734143692805) (lf 132506789388457) (lf 3490145)) (node (lf 1368103) (lf 53331750363153) (lf 111225898279995991999184976) (lf 2064508))) (node (node (lf 9740205152083120300036) (lf 35737416622125) (lf 68725987057749) (lf 3227907)) (node (lf 100615582834835) (lf 69823350956087) (lf 9445746396616225063072) (lf 3326271)) (node (lf 1318945) (lf 179227241021511) (lf 59930565189677) (lf 3211631)) (node (lf 127005875314855) (lf 14698586323) (lf 9445818463007429755056) (lf 127005875314855))) (node (node (lf 385041) (lf 106114751783081) (lf 123709890928797) (lf 3211535)) (node (lf 10330573028833030774806) (lf 140200686117023) (lf 15906676963) (lf 3457353)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 139104396091621) (lf 3416479)) (node (lf 11342766217) (lf 52232641372183) (lf 1040475) (lf 11342766217))) (node (node (lf 14026940553) (lf 1396149973103861798) (lf 69825498701855) (lf 3244315)) (node (lf 120409073868947) (lf 70922862583841) (lf 57731273498697) (lf 3359063)) (node (lf 1335331) (lf 6241755205) (lf 69826438324327) (lf 131952670539816)) (node (lf 1053937981860438178) (lf 53332287348761) (lf 140204310257855) (lf 1053937981860438178)))) (node (node (node (lf 872488965) (lf 7449600047) (lf 14832853203) (lf 141304358904033)) (node (lf 116558702772370) (lf 33539064438813) (lf 106390194929471084095537184) (lf 3375405)) (node (lf 6375858207) (lf 11953868503918762827780) (lf 1049465172316979368) (lf 3391845)) (node (lf 56628003282983) (lf 12396716473473078755344) (lf 111225898279995991730552880) (lf 56628003282983))) (node (node (lf 92369178460297) (lf 35737416605737) (lf 68725987057693) (lf 3391749)) (node (lf 100615985488019) (lf 69823216705591) (lf 15772475619) (lf 3440961)) (node (lf 53328528793625) (lf 15436677319) (lf 62129722662957) (lf 3375473)) (node (lf 1035927981531652258) (lf 14698569875) (lf 16510632146) (lf 1035927981531652258))) (node (node (lf 1433759) (lf 132504104607917) (lf 139103053717709) (lf 3326223)) (node (lf 10805780631) (lf 140200551866543) (lf 1612349146718330918) (lf 3244363)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 132507057627309) (lf 3539325)) (node (lf 25841543503907) (lf 12617996333166656798742) (lf 8658067549) (lf 25841543503907))) (node (node (lf 7674638256168252833928) (lf 104465886920854) (lf 12913288357932669026334) (lf 3440925)) (node (lf 51131384602653) (lf 96718788228421268288176160) (lf 57731273269289) (lf 3539287)) (node (lf 1400995) (lf 14832771277) (lf 132507192090855) (lf 1490998)) (node (lf 11068316686594672508940) (lf 48933972287513) (lf 1153061708849987774) (lf 11068316686594672508940)))) (node (node (node (lf 1122313) (lf 16040468655) (lf 14698569883) (lf 141304224686273)) (node (lf 30238650343447) (lf 68723570745373) (lf 141302345490653) (lf 3457327)) (node (lf 12819112095) (lf 125908377215173) (lf 16040960235) (lf 3539301)) (node (lf 56628540137507) (lf 123709085556881) (lf 132507192107185) (lf 56628540137507))) (node (node (lf 24740957921293) (lf 62126769446957) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 819742003801809042) (lf 106115691405495) (lf 1876069) (lf 3547567)) (node (lf 53328528777241) (lf 44535120453641) (lf 68726792429613) (lf 3482023)) (node (lf 57728185999399) (lf 1531274456747122756) (lf 16577781975) (lf 57728185999399))) (node (node (lf 5435957261) (lf 132503030800529) (lf 9298167940976811344028) (lf 3522835)) (node (lf 1269787) (lf 7084410014100092207262) (lf 9076870068535266394310) (lf 3211601)) (node (lf 106113677861009) (lf 1925325) (lf 8855504637150434525356) (lf 3473791)) (node (lf 58827026554915) (lf 9076770979996205891734) (lf 17181941980) (lf 58827026554915))) (node (node (lf 1237139) (lf 1107989974220062870) (lf 140202833862871) (lf 3359011)) (node (lf 10478164998020038606860) (lf 106115624206496) (lf 62129453998121) (lf 3244383)) (node (lf 15235113123) (lf 13758931085) (lf 140203907735727) (lf 1736788)) (node (lf 11068532865973856059404) (lf 123709622509769) (lf 70927023841377) (lf 11068532865973856059404)))) (node (node (node (lf 22541666230281) (lf 12819226791) (lf 53332555816989) (lf 1157563658807279808)) (node (lf 47830836371475) (lf 35738356244527) (lf 8302034753247350751392) (lf 3506487)) (node (lf 14966579355) (lf 125358554316997) (lf 1071986469458690218) (lf 3506535)) (node (lf 100616656707747) (lf 132505178546321) (lf 9445818464107210014896) (lf 100616656707747))) (node (node (lf 9887797121270329483268) (lf 62125695639569) (lf 139103053766869) (lf 3326217)) (node (lf 18143619768329) (lf 106115691372719) (lf 195720049893444) (lf 3211591)) (node (lf 35736342700049) (lf 99135754527527676485877768) (lf 139104396091627) (lf 3187075)) (node (lf 10920940896786378440712) (lf 186923151433796) (lf 1024107) (lf 10920940896786378440712))) (node (node (lf 10805715085) (lf 8855234388183685070992) (lf 53332690034775) (lf 3424537)) (node (lf 10404369013426501148690) (lf 70922862583869) (lf 9076870068535266164902) (lf 3424597)) (node (lf 7084274890716363292816) (lf 5436448837) (lf 69826572574827) (lf 1245208)) (node (lf 129205167038635) (lf 53332287348821) (lf 69826438225983) (lf 129205167038635))) (node (node (lf 14161207443) (lf 35737953443865) (lf 140202699579551) (lf 3408169)) (node (lf 14832345243) (lf 140750441808032) (lf 132506789404873) (lf 3375457)) (node (lf 1417385) (lf 53331750395977) (lf 1144046262788374702) (lf 131956697071716)) (node (lf 3288719399) (lf 123709622493337) (lf 70927023611969) (lf 3288719399))))) (node (node (node (node (lf 141839281831940) (lf 7449468971) (lf 6376104027) (lf 141304359002353)) (node (lf 1286297) (lf 104466155389082) (lf 53332689952801) (lf 3162411)) (node (lf 4228112411) (lf 55530236715013) (lf 128108474212521) (lf 3514795)) (node (lf 30239321546787) (lf 62128917192721) (lf 111225898279995991999184944) (lf 2080894))) (node (node (lf 110511187435657) (lf 62125695688749) (lf 53332555767837) (lf 3252619)) (node (lf 118207768879251) (lf 69823350956079) (lf 15504023779) (lf 3350935)) (node (lf 18144022470681) (lf 179227241136199) (lf 68726792478765) (lf 3285391)) (node (lf 127005875298467) (lf 14295916691) (lf 2023651) (lf 127005875298467))) (node (node (lf 148437157003280) (lf 132503030849705) (lf 139103322218701) (lf 3244303)) (node (lf 10330573028832560988168) (lf 105015911309487) (lf 1062977070778040516) (lf 3490121)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 132507057823949) (lf 3441021)) (node (lf 15637749927) (lf 1540282755513507910) (lf 1040443) (lf 15637749927))) (node (node (lf 11879587985) (lf 1396149973103861782) (lf 69825364451415) (lf 3277083)) (node (lf 981871590655615122) (lf 96716463925156082222497824) (lf 57731273498665) (lf 3408215)) (node (lf 2886000675) (lf 7315497029) (lf 13503521126143666995246) (lf 1376296)) (node (lf 1417261) (lf 48934106505241) (lf 140203773386943) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 91277957943850287122169894) (lf 14832853147) (lf 141304358904001)) (node (lf 1237015) (lf 35738221912093) (lf 106390194929471083827036192) (lf 3391789)) (node (lf 86441664369572614550798358) (lf 11953940561512800755716) (lf 1080992018976014504) (lf 3424613)) (node (lf 56628540153895) (lf 123709085556937) (lf 111225898279994892218925104) (lf 56628540153895))) (node (node (lf 109961364504713) (lf 26941055115281) (lf 68725718556749) (lf 3449251)) (node (lf 118208171532435) (lf 69823216672815) (lf 15504007331) (lf 3473729)) (node (lf 53330676293663) (lf 15436792007) (lf 68727060930637) (lf 3408241)) (node (lf 1384489) (lf 981902380739747986) (lf 17114783975) (lf 1384489))) (node (node (lf 11678236816) (lf 132503030833297) (lf 139103053717661) (lf 3490065)) (node (lf 10805780617) (lf 140200551866527) (lf 1612345848116068390) (lf 3260747)) (node (lf 106113677893777) (lf 876621) (lf 139104127590605) (lf 3359103)) (node (lf 32438747504683) (lf 9076798002144061571270) (lf 14020102025498287898684) (lf 32438747504683))) (node (node (lf 1204243) (lf 135252682399910) (lf 12913288357382577635358) (lf 3522845)) (node (lf 10478020867438799962124) (lf 96718788228421268019740704) (lf 62129454227529) (lf 3195229)) (node (lf 1859747) (lf 15906513101) (lf 140203907735787) (lf 1523770)) (node (lf 11068532865974057410602) (lf 53332287234073) (lf 1153061708313116862) (lf 11068532865974057410602)))) (node (node (node (lf 22541666164741) (lf 11745452199) (lf 999920078253867162) (lf 141304224555201)) (node (lf 47830836387863) (lf 11658900734477227884572) (lf 123710025212065) (lf 3359031)) (node (lf 14966595743) (lf 125908377247941) (lf 15906726115) (lf 3359079)) (node (lf 56628540203047) (lf 132505178579089) (lf 141303419363561) (lf 56628540203047))) (node (node (lf 24740957888517) (lf 62125695672337) (lf 123709890978005) (lf 3178761)) (node (lf 963857191877664914) (lf 106115691405487) (lf 1603340847951945796) (lf 3178821)) (node (lf 35736342732817) (lf 57729796874309) (lf 59930162339885) (lf 3539313)) (node (lf 57727112241161) (lf 1531274456747122756) (lf 16577781943) (lf 57727112241161))) (node (node (lf 5435957257) (lf 132504104607889) (lf 9298154428528259072156) (lf 3277079)) (node (lf 32437673631771) (lf 9371810785588483047582) (lf 9076870068535266394278) (lf 3342673)) (node (lf 123705863905425) (lf 1925339) (lf 9298226494919463764140) (lf 3539327)) (node (lf 10994736881380318601250) (lf 9076798002144061472918) (lf 16980476124) (lf 10994736881380318601250))) (node (node (lf 1269907) (lf 35737953558569) (lf 123710025162911) (lf 3227943)) (node (lf 10478164998020239958028) (lf 140750441922736) (lf 13282160193960348811304) (lf 3277151)) (node (lf 1384611) (lf 15906611405) (lf 140203773485287) (lf 1753174)) (node (lf 11068532865974057410572) (lf 123709622509721) (lf 70927023841345) (lf 11068532865974057410572)))) (node (node (node (lf 40134926016521) (lf 16040452263) (lf 68725718605909) (lf 3162371)) (node (lf 47832446984211) (lf 69823350956091) (lf 9445746397716005191840) (lf 3522871)) (node (lf 12819095703) (lf 1630279) (lf 1941613) (lf 3539303)) (node (lf 127004935774371) (lf 132506252353681) (lf 8892402629997261095088) (lf 127004935774371))) (node (node (lf 112710479126669) (lf 62126769446929) (lf 139103053766813) (lf 3178765)) (node (lf 48929945346057) (lf 106115691372703) (lf 195720318328900) (lf 3227975)) (node (lf 53328528744465) (lf 119311039013063) (lf 132507057873069) (lf 3219847)) (node (lf 89464347826477860678582280) (lf 121510330785989) (lf 1024091) (lf 89464347826477860678582280))) (node (node (lf 14026940557) (lf 8855301943827363070096) (lf 69825498701915) (lf 3473689)) (node (lf 102815008792731) (lf 35738356228129) (lf 9076870067985174806694) (lf 3473749)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 69826572574823) (lf 123155772080156)) (node (lf 102816082649251) (lf 48934106603593) (lf 14093889002892771967038) (lf 102816082649251))) (node (node (lf 14161240211) (lf 1531963) (lf 1008928926708973726) (lf 3424553)) (node (lf 990879889489084556) (lf 1613893) (lf 132506789404841) (lf 3408225)) (node (lf 1876137) (lf 62128917192781) (lf 1144046262788341934) (lf 1867876)) (node (lf 4228259887) (lf 123709622395033) (lf 70926889525345) (lf 4228259887))))) (node (node (node (node (lf 1335443) (lf 4228243495) (lf 6376087579) (lf 141304359002337)) (node (lf 1745049) (lf 35738222026797) (lf 106390194929471084095537232) (lf 3195179)) (node (lf 4228112407) (lf 55531042086981) (lf 132506789159081) (lf 3539297)) (node (lf 56627600613411) (lf 12396644407632368042000) (lf 111225344864161882050265136) (lf 56627600613411))) (node (node (lf 110512261177481) (lf 35737416622121) (lf 68725987057741) (lf 3285391)) (node (lf 100615985504407) (lf 69823350956063) (lf 15772459235) (lf 3375425)) (node (lf 35736342749213) (lf 127008023060679) (lf 68727060930661) (lf 3309935)) (node (lf 819750800968704162) (lf 14698602707) (lf 2023635) (lf 819750800968704162))) (node (node (lf 1302673) (lf 132504104607919) (lf 123709890863261) (lf 3260687)) (node (lf 84628054252200188107210760) (lf 105015911309471) (lf 1892455) (lf 3162443)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 139104396091597) (lf 3473789)) (node (lf 1044931881915957384) (lf 1540282755513507862) (lf 745531) (lf 1044931881915957384))) (node (node (lf 14027071633) (lf 1396146674501730326) (lf 69825364418591) (lf 3326235)) (node (lf 981886983952621714) (lf 96718788228421268288241712) (lf 62129454243913) (lf 3424599)) (node (lf 159432004911139) (lf 5167947789) (lf 13503584177088541573166) (lf 1409068)) (node (lf 26941055131661) (lf 53332287332425) (lf 1153061708850118878) (lf 26941055131661)))) (node (node (node (lf 4630618117) (lf 11879702695) (lf 14967070931) (lf 141304358772929)) (node (lf 30238247673875) (lf 68723839311917) (lf 106390194929469984315408416) (lf 3440941)) (node (lf 10805829787) (lf 117111747322053) (lf 1925227) (lf 3457381)) (node (lf 30239724199971) (lf 132505178579145) (lf 141303419363565) (lf 30239724199971))) (node (node (lf 1155085) (lf 62125695672361) (lf 51132995575837) (lf 3482023)) (node (lf 118209782145171) (lf 69823216672799) (lf 15772442787) (lf 3506497)) (node (lf 18143888220177) (lf 1646665) (lf 68727060930605) (lf 3441009)) (node (lf 26940786663433) (lf 1744981) (lf 17114783959) (lf 26940786663433))) (node (node (lf 1187857) (lf 106114751733905) (lf 139103053652125) (lf 3358995)) (node (lf 14563877001) (lf 140200551833775) (lf 13208364209916567142438) (lf 3342667)) (node (lf 123705863938193) (lf 181426532859980) (lf 139104127590573) (lf 3383707)) (node (lf 32438613270563) (lf 8191327264458147414166) (lf 140754468831452) (lf 32438613270563))) (node (node (lf 1812127763) (lf 135252682399894) (lf 123710025195735) (lf 3359007)) (node (lf 10478164982626875817996) (lf 96718788228420168508112928) (lf 62129454227497) (lf 3277149)) (node (lf 11476983971) (lf 14832738501) (lf 140203907735783) (lf 1572928)) (node (lf 11068532859376786292748) (lf 123709622509781) (lf 1148553160883421374) (lf 11068532859376786292748)))) (node (node (node (lf 40133852209157) (lf 12819226795) (lf 1810525) (lf 141303419248833)) (node (lf 47832447000599) (lf 1564735) (lf 141302345474265) (lf 3408183)) (node (lf 10671579287) (lf 116561924391109) (lf 15906726059) (lf 3408231)) (node (lf 10846928735012546469922) (lf 132506252353737) (lf 132507057660081) (lf 10846928735012546469922))) (node (node (lf 42334217805837) (lf 35737416572945) (lf 139103322218715) (lf 3211529)) (node (lf 963870386419851410) (lf 106115691405471) (lf 195720318353509) (lf 3227973)) (node (lf 53328528777233) (lf 44535120437257) (lf 68726792233005) (lf 3252619)) (node (lf 10920724719606218145800) (lf 186923151458389) (lf 16577650871) (lf 10920724719606218145800))) (node (node (lf 5436219409) (lf 7084346957107568115856) (lf 9298167940976408625308) (lf 3375385)) (node (lf 32437539397651) (lf 9371806279240076607646) (lf 8781695141208057757862) (lf 3375445)) (node (lf 123708011454617) (lf 15705260236) (lf 1957999) (lf 92369177608216)) (node (lf 102816082665643) (lf 9076798001593970114710) (lf 2089087) (lf 102816082665643))) (node (node (lf 1728659) (lf 35737953558553) (lf 140202833862815) (lf 3326247)) (node (lf 10805813403) (lf 140750441922720) (lf 132506789404901) (lf 3318163)) (node (lf 1417379) (lf 8707854109071898083468) (lf 140203773452463) (lf 125359358771296)) (node (lf 15906218155) (lf 119311441666201) (lf 70927023743073) (lf 15906218155)))) (node (node (node (lf 40134926082057) (lf 16040583343) (lf 51133398294557) (lf 3187075)) (node (lf 47832447049751) (lf 35738356211759) (lf 9445746397716005126304) (lf 3326269)) (node (lf 14966579351) (lf 56630687899719) (lf 62129722712165) (lf 3211625)) (node (lf 100617059377319) (lf 1008921229187940496) (lf 9445818464107209818288) (lf 100617059377319))) (node (node (lf 112161730035853) (lf 106114751783085) (lf 123709890928845) (lf 3326221)) (node (lf 10330428900450345598984) (lf 140200686117047) (lf 1603340847951945796) (lf 3342663)) (node (lf 53330676293657) (lf 128107668906183) (lf 139104127639781) (lf 3375485)) (node (lf 10920940896786848227336) (lf 990910679573217476) (lf 1024059) (lf 10920940896786848227336))) (node (node (lf 10805715081) (lf 1499191) (lf 69825498701911) (lf 3490073)) (node (lf 102814874558611) (lf 70922862583865) (lf 1908841) (lf 3490133)) (node (lf 8265006124671624773784) (lf 7315529805) (lf 62129856897071) (lf 1277980)) (node (lf 129205167055019) (lf 48934106603545) (lf 141304358887647) (lf 129205167055019))) (node (node (lf 1253523) (lf 12752216234) (lf 1144037465621479582) (lf 3457321)) (node (lf 1302559) (lf 55530505183301) (lf 128108608430249) (lf 3440993)) (node (lf 1876141) (lf 62127843418129) (lf 1144045712696983726) (lf 1884262)) (node (lf 7449485359) (lf 1008925627905638552) (lf 70926889525313) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a3c3c313077d 0x123a3c4c41b08b6 0xf1a214c37d0852 0xd5a3c5c09f08c2) (w 0x132a3c6c43d089e 0x5ac004478f831a 0x1e4e0ba80088f23 0x5160a781450099)) (q (w 0xd3c31187370d95 0x11141ab4795800a 0x1d0c36c4797886e 0x10ec22583568f33) (w 0x1ac631986b08897 0x188a3cdc7330e1d 0x190a311c0050c4a 0x1402286210e7a))) (q (q (w 0xd406b80d50c4b 0x1aaa3cec0f501e2 0x5b4258479f8e72 0x1e8e00381808f43) (w 0x240d4807304e1 0x1e9e3a786948f4b 0xb9413187a98d4e 0x1eae13a822b031a)) (q (w 0x1c243d6c74f0e29 0x1ebe0c684b70996 0x1d023d8c39d093d 0x1ece35487418e86) (w 0x1b7a3dac7430d51 0x10ac24546318c62 0x114314864a8f6f 0x18d2325c6bf0c53)))) (q (q (q (w 0x11401186410e76 0x1eee3a186588f73 0x17423dec3a10799 0xe841e847bf8a3a) (w 0x1f0e0bc80088f83 0x122a3e2c13105dd 0x1e405947c788be 0x1d3c3a647c9822e)) (q (w 0x109409c848a8e9b 0x1a76319869c8f97 0x1bf23e6c7410e59 0x1c1438147cf8e86) (w 0x122c3e8c6af0e07 0x1f563d982ee8fa7 0x9b4138811d0169 0x1f6639e86c88faf))) (q (q (w 0x1f6e022834f0c86 0x195a3eec55f0ab2 0x1caa34ac6950e9e 0x1e9c33c47df8e9e) (w 0x1f8e1fb87748fc3 0x1de2386c7390e19 0x1ed433443fd87fa 0x1a1e39e86868fcb)) (q (w 0x3d23f3c54f0ba1 0x1ed438547e98cd6 0x123c3e786d88f6b 0x1a363a1868c8f9f) (w 0x1fc3e147eb8d52 0x18b631686fe8fdb 0xd241a383690635 0xda62a485d0868f))))) (q (q (q (q (w 0x1cb4385c7430e15 0x1fc62c684bf0fdf 0x19b2121c2430099 0x44c026466d8c66) (w 0x1c143a447f38422 0x1c3c39986dc8feb 0x1fe615b804c8fef 0x1fee17d811305e9)) (q (w 0x19aa3fec7330e8d 0xf4a3ffc6db0e72 0x17a21e9c3270b66 0xdbc2e748018ade) (w 0xb44137480386e2 0x1d0c33448058b62 0x201e25284c48cd3 0x71a404c2170099))) (q (q (w 0xacc137480b848a 0x1c563ef8714901b 0x1e0a3efc2c904dd 0x44c404480f8c02) (w 0x43e08782810506 0x17aa3fcc2b50ff1 0x181c404c4730b5e 0xb2c166804c9023)) (q (w 0x20562d8826e9027 0xf5a40bc6c9069d 0x16dc1374819864e 0x207618984c49037) (w 0x1b6a40fc2ab04c9 0x20863a286db8e72 0x208e08d841108fd 0x57e0af804702c1)))) (q (q (q (w 0x5862ae84e90f1d 0x15ec10f821904fd 0xe142c6478f8a26 0x187c363834e904b) (w 0x1b1c39d86b48c3f 0x84c0264827861a 0xe6c026482980ca 0x954123804c9057)) (q (w 0x20be25384c4905b 0xf32122c2450099 0xd5a418c46f074e 0x1940264315862a) (w 0x191c39286a09067 0x392350c0450562 0x20de03a8835881a 0x1b8a41cc2b30501))) (q (q (w 0x1cec31e46e38e9e 0xe141a780390d8e 0x17e417346c786fa 0x13ac0dd483b8546) (w 0x6340dc41bb831a 0x634131483d89ca 0xc9c27c84d8907f 0x9c2420c4a50b66)) (q (w 0x1e7c32d48438152 0xa5c06182e5108b 0x211e138826d011a 0x1e5e25387970b9d) (w 0x1b3232fc7050cbd 0xb9a313c34f0c4e 0x66c13646cd850e 0x212e28385a29093)))))) (q (q (q (q (q (w 0xfac426c01f0191 0x2136099884c909f 0xed2428c0a904dd 0xc041dc48538602) (w 0x214e1f3885290ab 0x214a42bc52b096d 0x4fc0614859884a 0x13b425f485b87d2)) (q (w 0x1c2c33d485d8602 0x1b663dd86d890bf 0xd3a3ddc13105d1 0xa243dd46cb8d96) (w 0x218605782708f77 0x19f2431c381091d 0x6fc176879f8f3e 0x219e3e8848e90cb))) (q (q (w 0x6fa33ec7390cf9 0x86c137479f8f3e 0x9b23d2c7a504e2 0x68c42348698346) (w 0x1b4439d8640908f 0x18bc33f486b808a 0x19fe18f84c88c5f 0x1982321c6430089)) (q (w 0x1ce432d46338c66 0x19863fe870e8cb7 0x8fe124823f0099 0x1f5a387c09704c9) (w 0x20841db419b8336 0x208618084b48ffb 0x21b6049808f0c49 0x21be17287a90e1d)))) (q (q (q (w 0x12d2438c423076d 0xc041dc88738fee 0x1bfc247487587ba 0x21e621d841490ef) (w 0x12da43dc51d0ba9 0x20f6272883d10be 0x21f6063884505dd 0xb2367c6cf069d)) (q (w 0xaa016c05f019a 0x1b9a066c05f019a 0xf1c245862d8c5a 0x16aa373c0970266) (w 0x1cdc31c487f895a 0x220601481c68c73 0x1ada441c0970189 0x187400246b78e6e))) (q (q (w 0x9c0e3461d8e76 0x14640f1488584a6 0x115c1a88452910f 0x115e28084c488a7) (w 0x1dea444c3810b19 0x17323bdc5330a5e 0x128236fc6df0fea 0xb4402647f58732)) (q (w 0x16c42f5488b859e 0x90e1278242911b 0x223e15e82bb0099 0x22461b7836b0681) (w 0x224e20584090799 0xdd444ac51306ad 0xf4244bc5a10b46 0xa5c13f40a5814a))))) (q (q (q (q (w 0x115607484549133 0x226e27d856f0b41 0xa0244ec54b0b3d 0x1c94323489f881a) (w 0x1c96413834e8c8f 0x209e2d9832707a9 0xf3e1e785a707a9 0x167a1eac55709b9)) (q (w 0x9fa2d3c36b06ea 0x2a41e748a183b6 0x229623985ee9147 0x1c8a453c4090bd5) (w 0xd3c2b286c90e7a 0x1b260ec827e8acb 0x90612682410099 0x11cc1cb83f30931))) (q (q (w 0x22ae057826e9153 0x12032c0650fe5 0x1f6437840058c42 0x16c42f7434f869e) (w 0x191e32380448c43 0x134a3ecc097078d 0x132a3f9c5b3064e 0x3ec41b48ad8aba)) (q (w 0x221e10c8886906f 0x21e2310c2c90c41 0x141c44248798746 0x1f661ef87d8910b) (w 0x21323d7c4e50f5d 0xa2c3ce484d87ce 0x4631580108517 0x112315c6450089)))) (q (q (q (w 0x192402246418c82 0x1663268058808b 0x1c2322c65100e1 0x194c03846498c9e) (w 0x1936337810c80e3 0x59a086c6710219 0x1a4c10641678ce6 0x19263a78648841b)) (q (w 0x59a326c74f0c99 0x1ccc36141678e9e 0x194639987188c9f 0x832329c7330e61) (w 0x1c14362420d8e66 0x19c638286e88cdf 0x4202cc70500b1 0x1ce432240118e86))) (q (q (w 0x19ce35986908c8b 0x1c2341c6b30d05 0x1acc08640718d66 0x1a4639d86b8821b) (w 0x1c82342c73b0d09 0x1cec32046938e76 0x1ace39e86ec8c83 0x205a002c73d0009)) (q (w 0x1cdc35e46b98e7a 0x19d639b86748d7b 0x18ea022c6f70089 0x1a9431f463b8d4a) (w 0x199e35286668c7f 0x1a7a33bc6a50ced 0x1a94351469f8d4a 0x1a9629e83568d47))))))) (q (q (q (q (q (q (w 0x136a361c0e30011 0x9fa26bc4d70b4a 0x1b0c14044db8592 0x1b1625385aa8d87) (w 0xf3c1e885b30655 0x1ba631486f8879f 0x1bb61ce860b0945 0x16237bc18904c5)) (q (w 0x96a37cc0330706 0x614131425b808e 0x1d5a382c6f710da 0x1e1238cc27504ee) (w 0x8cc2c647218b8a 0xc9632583248e63 0x1634399c67d0e5d 0x1ce6117858c8e6f))) (q (q (w 0x1cee1c0865b10ed 0x1c1239ec18510d9 0x1c1600d80150f4e 0x1cf23a1c4590915) (w 0x64008473d8312 0x1dc2008c0350606 0x1cc3ba877f07a6 0x1c3c41f884f00ee)) (q (w 0x1a9c35587a70cb6 0x4c40bb87bb0012 0x1d6c3b6875f0532 0x1d0a00cc7190ee6) (w 0xc9c3bc83d7084a 0x1dfc3b885b307e6 0x213c03b80730eea 0x196c381870f107e)))) (q (q (q (w 0x1a9c35586af0f4e 0x4c40bb87bb0012 0x1d6c3b6875f0532 0x1c6400c83d90ee6) (w 0xc0e3f081b88033 0x10941f4873b1099 0x8ac366473b8266 0x1d0e09f884e8d9b)) (q (w 0x39e07e808101cd 0x223a7c52b10b9 0x1e760bb87578102 0x1c1406440198032) (w 0xfa409f829910b6 0x17143c286070ef2 0x1aac32d86a70ba6 0x643b382990d9a))) (q (q (w 0x1d6c3b987830e32 0x156c3ca40198eda 0x8b401981f48e0b 0x1f862ab87ae8e33) (w 0x21b20e7c1cf02cd 0x9e406480c30036 0x1d9c3ce875e902f 0x134c193877090b7)) (q (w 0x21de2d984df09e6 0x22be00f84f3037d 0x22c600d813d0191 0x22ce22e84630fb5) (w 0x22d63b786090e41 0x21de3be84a510ed 0x1db400c88b50ba5 0x18ac35e83228033))))) (q (q (q (q (w 0x6600c8782916f 0x127a45cc55b0d71 0xe043f848bb86f2 0x69a3f8c22f0a56) (w 0x134c10e88bd82d2 0xc9c2528841117f 0x196c13d87429183 0x1c04547438d56)) (q (w 0x1ee03d85aa9187 0xfa4462c425076d 0x23263f78584918f 0x1d72465c6e30cad) (w 0x2d23aec13f0262 0x9c408e88cd80e6 0x144c2bc48cf84da 0x234e3cc885291a3))) (q (q (w 0x2136212884d0cb2 0x235615282a70c55 0x235e353874d0bb9 0x23660c1808d04e5) (w 0x1de23ddc29d0f75 0x23763c288db8c0e 0x1b34177829d027e 0x18a2366c28704f6)) (q (w 0xdc06186cf012a 0xf7c3af81310e32 0xe9c209877501fa 0x237e201802f04f6) (w 0x74446f84c30b55 0x7d40f68357039a 0xa1c28e854d0a7e 0x1aac32d86a90d1a)))) (q (q (q (w 0x7462ea82390d9a 0x7460e885b10e41 0x1752261c1c903e1 0x126c3bc48df8a7e) (w 0x5fc0e8876691c3 0x7463ad876d0ee6 0x13bc2ea851d096d 0x4c417786a90e16)) (q (w 0x1d7c11c827b0512 0x1df43ad876d0f3a 0x1c2c25b48e383a2 0x14ac473c6a911cb) (w 0x13bc47187670d9a 0x1db411c81d10efa 0x1dfa0e8c75b0ed6 0x181439046cd895a))) (q (q (w 0x7463b681d10f02 0x1c8618884f90989 0x174c3b681d11169 0x22d617e837683a3) (w 0x161222bc31108ad 0x12da471c55b0a3e 0xc9c26e451f8a3e 0x640e848e98ee2)) (q (w 0x66633a81988033 0x9ec09f874305dd 0xaf441641d18472 0x6600c87828ceb) (w 0x1d921eac18307a9 0xc1c35c40198032 0x22e225fc51f097e 0x1d0e2c6858506fa)))))) (q (q (q (q (q (w 0x30a202c405076d 0x175245cc1290212 0x13e446048eb8a9e 0x101423448c18b66) (w 0x189c377843291db 0xedc1b183b88ddf 0x1c9e393856886c7 0x23be1ae835b0769)) (q (w 0x1bba478c4190915 0xe1432146ef86c6 0x3223a1c58d0e86 0xd5a479c01b0276) (w 0x4bc06448f58a9a 0xe4424f412f8036 0x23e62a185ce91ef 0x1fca47dc13f05d1))) (q (q (w 0x21ac1c348fd8aae 0x21ae2c2858d0412 0x23fe2d882bf04d9 0x147c25f85290d71) (w 0x240600a81be897f 0x18aa481c3210999 0x1cf413249058276 0x6140dc490784c6)) (q (w 0x242448086229213 0xbec33a82f69217 0x20662d988188ceb 0xe1a486c3a70b55) (w 0xafc40a490f8da2 0x1c2c18484ba9223 0x12b40d284d49227 0x245e27d89158b6a)))) (q (q (q (w 0x122a48cc56d0bcd 0x16aa080c1010212 0xfa4438491b8756 0xe141be87dc923b) (w 0x3c23eec58d0b0a 0xeda06ac0d5024a 0x8e43e2491f87be 0x24861ef83b88f8b)) (q (w 0x248e05783a907a5 0x213a492c6710d35 0x1b3a427c27b0262 0x1b6406246678cce) (w 0x14cc25b49278772 0x24ae12582fa9253 0xbe20ddc01f0375 0x196c37f492d8496))) (q (q (w 0x24c613c81ba925f 0x22723eac7d50b99 0x20fa44ec24d072a 0x9d4266871d0d3a) (w 0x20f2499c4eb031a 0x12da49ac22f0a56 0x5406445238a46 0xc6618c83be802b)) (q (w 0x15e249bc1110165 0x192c1904939843a 0x192e26584c90316 0x91247dc5fb11f5) (w 0x5bc0f1424584a6 0x1c3c49287d89277 0x24f606f8280924b 0x214a49dc2151275))))) (q (q (q (q (w 0x214e18084f110e6 0xba2439c6bb0641 0xbba49fc2a1025a 0x14fc47a479f8f3e) (w 0x9ec11c88ae91eb 0x193e32787009283 0x1742380c7a905d9 0xc7c49947a98a86)) (q (w 0x250e09980c29267 0x25161e388cb0185 0x162c17685db0919 0x196c32986ab0dfe) (w 0xe0427980c90cba 0x9ec09f8239003e 0xedc36c80c28bb7 0x1a0c45746d98262))) (q (q (w 0x1fdc1d949478e26 0x8ac41e4949896a 0x25363cc86e49297 0x3124a7c3b7078a) (w 0xbea4a8c2670d2a 0x19c41e24953849e 0x174a4aac4c90e36 0x255e2e8853b0896)) (q (w 0x16124acc799076d 0x13cc2c5495b8a56 0x1f44176495d8702 0x258637183c692bf) (w 0x258e1f188fb0d4e 0x168c2cc82130afd 0x15fe2e187da8427 0x15742ee85c11165)))) (q (q (q (w 0x15fe2e0857e92cb 0x259e320863d0071 0xf1a4b4c3170989 0x9ca338c69b0ce2) (w 0xb9a34dc5b5034a 0x157433f496b851e 0x13842ae84c892db 0x25c64ac86fc92df)) (q (w 0x1f6a3dbc1330f6d 0x1b722adc5610ab6 0x116c3ed49738ca2 0x1d04372497588c2) (w 0x25e6211848a92ef 0x25f609f897b87d2 0xf24375869d04cd 0x25c1f2831f12ff))) (q (q (w 0x260e37183ca9303 0x18960c481850c49 0x31c2c686530cb9 0x247211dc13d0476) (w 0x1bd423649858f32 0xbba4c4c627130f 0xeca4c5c13f0c02 0xde42d0498d8f32)) (q (w 0x179c09085e8931f 0x179a4c8c56f0b5a 0x20aa4c9c4730c16 0x1b42415c89b1322) (w 0x12ac26a46918d22 0x12ac3f9489b8ad6 0x151c2ea49958ad6 0x13dc4034997889e)))))))) (q (q (q (q (q (q (q (w 0x18142d688009333 0x15dc16085e89003 0x187435a830a9337 0x266e2d6899a8c3b) (w 0x122a243c381090d 0x24324cec41b08ba 0xfb4064490d8b5e 0x14ec1ab499f803e)) (q (w 0x20ea4d1c5471343 0x110418c483b84ee 0x255218cc3a107de 0x255618f83e108be) (w 0x247a4d2c70b0975 0x69413849a78862 0x26ae23885ea9353 0x26b626a833f09b9))) (q (q (w 0x267a4d7c1170169 0x1dd24d8c13f04f6 0x16c42db878508be 0x1b9e21286e69367) (w 0x122a4dac799123d 0x138425b49b792e2 0xbd24ddc5271373 0x85c0f149bd8566)) (q (w 0x27060418008937f 0xc6a4e1c94d078d 0x105c2e949c586e2 0x10c436f83b6938f) (w 0x4e421289b68dbf 0x26be03c89ae936f 0x16124e4c1a304e1 0xb3c13647158e2a)))) (q (q (q (w 0xeb42d549cb833e 0x15e428985d0939b 0x17ac2f3821f139f 0x9c408e826c93a3) (w 0x12ee18084ba93a7 0xc1617f83050f29 0x27561c18141091d 0x275e1d480af07ad)) (q (w 0x13520cdc0070335 0x21620cec4ad033a 0x1f3e09984250f9e 0x2766273855d12a9) (w 0x3024edc0730011 0x14fc2e849dd811a 0xc4c282882e93bf 0xf5c19f83d08a0b))) (q (q (w 0x20be2db89ae867f 0xa0a4f0c2b304d9 0x1c1aa86c3137e 0x277413846c381c6) (w 0xa0c0b581e2937f 0x103c23f49dd856a 0xe843ba49e38242 0x9ec3e249e58ee6)) (q (w 0x279e05b80d08f8b 0x30a4f4c18d1301 0xf8c4a14845908a 0x17f42e64943812e) (w 0x27b62a085d093d7 0xee24f7c6830371 0xf7418084cd12e6 0x10c436c44cd863e))))) (q (q (q (q (w 0x13a411c81b88db3 0x27c60b781a892e7 0x26524ccc5431331 0x16dc4eb499589f6) (w 0x21862db886093af 0x115a087c047021d 0x129439044578a8a 0x264e2d789928e43)) (q (w 0x20824e5c5b11395 0x9e44f4482189c6 0x23ce13d88f293d3 0x25b24bec60112f9) (w 0x152c352496d89c2 0x4de09b86f88d4b 0x74200cc1ad0031 0xfac3e741d18c06))) (q (q (w 0x176e30185da8df3 0x1fc2373c3e90dcd 0x117c4b147cf89e6 0x241e13c89068fe3) (w 0x2592485c2791215 0xe1411d49638bee 0x1d0e2fb87428477 0x96612c804904b9)) (q (w 0x8ea12ec3ed0bb5 0x38420a423b8036 0x259628b82848bb7 0x76c29e856b0a35) (w 0x27d637083b893e7 0x21724fbc4f1037d 0x1a54132485f90be 0x151429c83568d2b)))) (q (q (q (w 0x191c32a80a093f3 0x2961d480a48143 0x268232ac53b0ba1 0x27ee2e88997087a) (w 0x9fa4fec43d0ba5 0x38414049ff8a2e 0x280e0bb80089403 0x77e15a81df04fd)) (q (w 0x1f3a07ec0e101f9 0x11242e947cf8602 0x23262ae88c8940b 0x1e02155c2ab04c5) (w 0x281e3c287790c16 0x28262e883750ba5 0x1df43c085270f05 0x243e30f890e9417))) (q (q (w 0x9b20ccc19911a9 0xeb2506c5b5034a 0x144c2d584dd064e 0x232646489b8941f) (w 0x284614784230fa9 0x1f6a015c0cf0055 0x9a426e40cf8462 0x28560c980049427)) (q (w 0x21424c5c22b1315 0x5bc0d348518b6e 0x286622f89b6942f 0xe960bc83a50011) (w 0x9aa50dc6390041 0xa02417c26d105e 0xa443e249dd93ba 0x287e11c82e6943b)))))) (q (q (q (q (q (w 0x1612296c52d0b99 0x117c33847bf8f7e 0xfc44ed83d28ce3 0x1752510c4ad0b52) (w 0x1e0c3b387810a92 0x1a4e34986d09447 0xd76245835d0919 0x1dcc3af844d0f05)) (q (w 0x1dc4420877c944b 0x16aa513c77f0eea 0x27943b987711442 0xd5a510c77f0eea) (w 0x174c222843713da 0x28ae27784b69453 0x1e1a2edc3a70bb5 0x12ac4f94a2d87e2))) (q (q (w 0x18c03481c693e7 0x71e256800880c7 0x28b2514ca290ecd 0x8043ed4a2d8742) (w 0x28be2b784d48403 0x28c609f860305dd 0x180c4314a338466 0x11ec2b9804c90c7)) (q (w 0x28d644585eb0bd2 0x28de2a3838f0b31 0x28e62b784fb0b31 0x264a3ebc1a50fad) (w 0x12a42d54a3b8ade 0x28fe1d085aa947b 0x16aa520c3f30941 0xb241394a438752)))) (q (q (q (w 0x291e30285d2948b 0xd5a524c10b0d41 0x17fc3c04a4b8aea 0x293e30385e6949b) (w 0x6f2455c8ab0011 0x11f42f74a518c5e 0x96012804c94a7 0x25d252ac7d105dd)) (q (w 0x69426c49758a1e 0x2966034859a94af 0x296e25a87f70775 0xe7a52ec78d0ebd) (w 0x16642cd880300d2 0x129427b89990fe6 0x166e23c85e680d3 0x132352c6a50ecd))) (q (q (w 0x17ba52fc153028e 0xff43b84a6188f2 0x29e053880494c7 0x1372034c54300d1) (w 0x1c3eb4805895a 0x295e2568a568faf 0x121a532c9a30ba9 0x17443c144878bee)) (q (w 0x29a603f800894cf 0x122a535c3171331 0x16d44d44a6d825a 0x17542a486189353) (w 0xdbc5354a6f8ba6 0x235411382ec94d7 0x1e6442c48d58c56 0x29ce22f83c494e3))))) (q (q (q (q (w 0x122c1ae84190d71 0x49c09a862a8833 0x9fc10a81a88c57 0x5bc13f4a7584e6) (w 0x186253aca7504e6 0x29de2ea85d30a86 0x1d7a4f8c21513e1 0x21c3b94a79810a)) (q (w 0x25de4bb83c894f7 0x29a22ecc5d90995 0x11744784a7d82ea 0x23c622f83c688bb) (w 0x9c253fc2910ebd 0x16dc05487a502d2 0x2144db875e9503 0x1dd43b9845f07b6))) (q (q (w 0x26de2fd84c71502 0x26da540c4e51251 0x1e243ed49b7810e 0x26dc3b7478986ba) (w 0x278c14049b78ef2 0x2a44d4800893c7 0x2a1620983ac9507 0x5ac54185ab0506)) (q (w 0x16d45348007095a 0x2a44d48a689507 0x2a1e2dc87828153 0x21c2e28a830ed9) (w 0x26de4db8a838efe 0xd22544c107078d 0xf6c3e543498736 0x2a36253851a9517)))) (q (q (q (w 0xd22547c0770b55 0x27fc3c643498a0e 0x26da548c5d30ba2 0x1eb426549b794fa) (w 0x2a561ed87729527 0x20fa4dbc9b70f09 0x6bc1314a978f4e 0x22fe45f84d8835f)) (q (w 0x1dba54cc22b12d5 0x9d43b54a9b8bf6 0x2a7e3b28a9d8ede 0x29a2550c9b70ed5) (w 0x2a963b38aa382ee 0x4e42fd82ed0456 0x6e40368624954f 0xeca554c1790012))) (q (q (w 0x1dc43b98aa9066a 0x2aa4469877c9553 0x1dcc212822b0022 0x2a94008c7990ee2) (w 0x1f2c24789d508c6 0x1aac357867d0e06 0x17ec1ec8aa70d52 0x4e43b984250546)) (q (w 0x26dc54e83f70ee2 0xfde042875f1542 0x1d7c1fb8a190ee9 0x17ec04283d90ee6) (w 0xb9a1fbc76f0eca 0xbb2553c22b051a 0x1de2554c237026a 0x123a1fbc08707ee))))))) (q (q (q (q (q (q (w 0x208c4f14aab80aa 0x98a4f1c82707a6 0x11642d485dd07aa 0x2ab6046826487ab) (w 0x1862557c7a7104e 0x5fc3b34ab19346 0x20fa55acaa71567 0x2ade35387a70546)) (q (w 0x2abc3b889d50021 0x1a9c1518ab70efe 0x1dd4355867d0d52 0x116409c8425091e) (w 0x2a6c3b987cb08c6 0x2ad455986af0e06 0x2a741fb8aa10546 0x4654d8a79136e))) (q (q (w 0x1dc44608a970efd 0x1a9c3ba801107ce 0x2a841518773156a 0x2a6c53c89b7153a) (w 0x275622f8a8a8023 0x2ad435787030022 0x2a7455082a30ee6 0x4654d8a79136e)) (q (w 0x17741d983070ac9 0x170c3a68a970f32 0x1f2c37d86fd0b82 0x8e411384250546) (w 0x29c432889028acb 0x139441f86970d32 0xce2481c6bd031a 0xc0434b86c1035e)))) (q (q (q (w 0x11420d7c4f114e2 0x13ec1e68891074e 0x16cc0d78771064e 0x2354481877f064a) (w 0x29bc2b2845908c6 0x1d9c11382390f02 0x3a45538aa905da 0xa8c09c85b90f06)) (q (w 0x6be3ba8a9b0ee6 0x1dfc55788d30ee1 0x1c0c3e58459107e 0x1a9c35486af0f4e) (w 0x1dcc21282a3035e 0x2a920d7c7751536 0x278a192c2a3154e 0x1714132876d011a))) (q (q (w 0x1a9c3d38a970efe 0x6bc1f38771064a 0x2a8415187730eea 0x29e44db8a9d07ee) (w 0x6be008877d1536 0xf6c4ea856512bd 0x443be81af08be 0x2a7455082a30ee6)) (q (w 0x29e409c8a9b136e 0x14c07740118eca 0x443b741af891e 0x1d4c32881608023) (w 0x586151855d0bba 0x19440c684e90bb1 0xbb2192c83f0d32 0xfde11c855d11ae))))) (q (q (q (q (w 0x218a2b2c11901c9 0x170c2ad45d987ce 0x1574549455b8bba 0x235621d83148d83) (w 0xf4a008c0870021 0xa4417448d7955a 0x159414149038272 0xf84243456584fe)) (q (w 0x443bc43e188be 0xa8c19281608023 0xa34174416184ea 0x1f4417543258272) (w 0x4653e8010890f 0x5041768057091d 0x257e2318a6c80af 0x13b429583810e61))) (q (q (w 0x26de0bd87668e63 0x13224f1c6db0765 0x25ca536c55d0f5a 0x260c3534973831a) (w 0x24fe49f809f08c2 0x123a008c0110f09 0x15442ea49838e0e 0xdf42474a71889e)) (q (w 0x15841064a938842 0x2a6e18383b4952f 0x3f2550c89f08a1 0x282455040fd887a) (w 0x23e453589989543 0x33e2dd80ce94d7 0x1d6a556c54d0ba9 0x17ec50c40118022)))) (q (q (q (w 0x176e21e85da9433 0x8ac55ac79d0ecd 0x4fc2fd827b05da 0x170435c4ab78022) (w 0x22c455cc3890da6 0x1e6422e858111de 0x123c32d89b10d52 0x1aac1f485fb027e)) (q (w 0x2aee008827b156e 0x1b4a1adc35b13c5 0x12341c485c10832 0x2af62e2876c8833) (w 0x1dd42ea89a30bb6 0x17ec20c845908be 0x105c21088b10b02 0x1aac32d89b11576))) (q (q (w 0x4fc13d83e9156e 0x1a7c36744198022 0x17142e085c3052a 0x1df214ac0e90b92) (w 0xfa414a8ab31536 0x105c53742958022 0xbb41158767052a 0x1bf4358879911f6)) (q (w 0x17ec13d84190e0e 0xa563b28011027e 0x299220cc17d0ef9 0x2043c9469f8bb6) (w 0x1e3214ac29511f7 0x1aa2532c5d313da 0x271c1f48ab792b2 0x8cc09f85fb05da)))))) (q (q (q (q (q (w 0x2afe3c987649577 0x2aec13d8ac18102 0x18643c08a650ece 0x2ae214ac011052a) (w 0x89c2bf4abb866e 0x2b160bd87649587 0x257c17687671586 0x4fc21285fb00ae)) (q (w 0x7ec2684ac387d2 0x1af4323832103fe 0x206433186650efe 0x3bc046806f01b6) (w 0x1eb4319866d0186 0x1dc436b86e10816 0xdec1b088ef08a2 0x11643ba8ac306b2))) (q (q (w 0x27544af848f00ae 0x10941f4845d0f96 0x17ec3dd813f05da 0x5fc3be40578ebe) (w 0x29bc4b8805683f7 0x1d7c212801107d2 0x2aea02bc767052a 0x1174247805511de)) (q (w 0x196c38183b50192 0x1aa435586af0f32 0x4fc1f485fb00ae 0xa543af84250022) (w 0x8e456240578b02 0x2adc09f85fb05da 0x1d7c212801107d2 0x15c3c08767052a)))) (q (q (q (w 0x15c55b832480af 0x109400883e90bf6 0x1fa202bc2950ebe 0xcbc55c803706b6) (w 0x123c22c89d70656 0x10942fd845d0f96 0x25c41188233051a 0x2adc17541ff884a)) (q (w 0x10942fd81ff06b7 0x1dd443081a3051a 0x5ec3c987671432 0x9dc13d876b0eca) (w 0xfa414a875f00ae 0x7ea02bc011027e 0xec07741ff909a 0x260c319866d002a))) (q (q (w 0x190436a863d0712 0x1bfc0d7403b8c52 0x4bc32c865b0cd2 0x5ec3b281ff0076) (w 0xd6450486190b02 0x10343c684510ebe 0x22841408a6f01a6 0xa5c1f4876d0ece)) (q (w 0x15c15282a7053a 0xee00885fb027e 0xec20b8a6f0ecd 0xbbc3f280f08077) (w 0x3ec2ea40ef851a 0x2a4407086191346 0x4fc2fd80ef0ebe 0x1e4a0d7c28101a6))))) (q (q (q (q (w 0x8ac0d741ff80ea 0x1db414081ff0eca 0x4402b829d052e 0x2c4b3403b8076) (w 0x17540708ab0835f 0x1db43af82811522 0xa5c01d8417084a 0xa0201dc057053a)) (q (w 0x1db43b281ff83fe 0xa5c14e803b04f6 0xbb2008c01100ae 0xee11e838510ce) (w 0x196c3818aab0191 0x1be202bc6ab0d5e 0x1bbc1db42958702 0xdee374846886c3))) (q (q (w 0xbb2008c0110ef1 0x232c062445d908a 0x2ab231ec3c9018b 0x244c4834663889e) (w 0x199633c867b0f4e 0x1962008c011150d 0x2bc3c946d58cd2 0x2b143b346e984de)) (q (w 0xea405783d08ddf 0xb641d780108df3 0x13f43bf40118bae 0x1fa63ab875e8fcb) (w 0x190a422c27b0eb5 0x2a943ad48678276 0x21a62da88689197 0x9fa477c4e5096d)))) (q (q (q (w 0x2322483c1ed0392 0x1d43c849138a56 0x1d644afc28104fe 0x29a40b5827e8eb3) (w 0xa7414b87590eda 0x133627184cc8eb3 0x259e2d580770011 0x1d924b8c42d0d71)) (q (w 0x29f43ad498389d6 0x174421b89a293ab 0x2aae3088a198ba6 0x13944898aad8f02) (w 0x1d9c3b2822b0efa 0x1e0c53e87ed1546 0x2a8e3ad80110b72 0xa0a054c0a90efd))) (q (q (w 0x2ac62d585650826 0x2a0e3ad8aa31505 0x140c2a187970989 0xe4410945038c22) (w 0x150c281831706a6 0x139c3be87810c22 0x1dfc19784df09c6 0xc5e119895a8427)) (q (w 0x2a0c281c2d9153d 0xa3c3b3479793aa 0x2a8e4d185d09507 0x1e0255dc2110b41) (w 0x1e0c2f880111432 0x17d63cb85f90bea 0x276a3cbc17d0ec9 0x1d9414b826f1092))))))))) (q (q (q (q (q (q (q (q (w 0x286647d875e93b7 0x2afa374c5b70dd1 0x1cc3c94ac3927a 0x1384464427184e2) (w 0x17e43be852b1193 0x5ec3b3817d0466 0x9c2562c27b0eca 0x1dfc2da82718346)) (q (w 0x9dc3b58781158a 0x17d62fa827b0eca 0x17d2562c8030635 0x17d60088a871556) (w 0x1622489c4e91225 0x247c2344ac7870e 0x7c0de44338866 0x217e42f89409593))) (q (q (w 0xc044a089a50cf5 0x1194219494189de 0x1b841ef83c506c6 0x4a448244338dd6) (w 0x26963d3870e920b 0x15920b0c5f902c1 0x2152565c28300ea 0x4a44334acd87ba)) (q (w 0xc1c11e890e90cf 0x160e25a85850b06 0x12c2487c3eb10a9 0x4c422e44b18a2a) (w 0x210e2db8842959f 0x2b46147829110b5 0x1f0a45dc4171175 0x23640634ad3927a)))) (q (q (q (w 0x17042e1836091b3 0x2b5611989b686c3 0xbb256bca790eb5 0x1f6a56cc13b047a) (w 0x30a202c8b9080a 0xe4c03548b98262 0x8f409a82ee95b7 0x10bc01b80f295bb)) (q (w 0x162c1af838681e7 0x105c475435f8b0a 0x2b7e2da877e8b17 0x5b43be8ab11226) (w 0x1d9453487c30f22 0x3a42fc823300fe 0x1e463ad8a7d154a 0x295a10ac215142d))) (q (q (w 0x16c43ef4a178b6a 0x29162d88a448fbf 0x29822cdc5af0b35 0x16dc37c4a578b5e) (w 0x29862d885aa8df3 0x25ca1a4c0270691 0x1804481497384ea 0x28d62d88a349207)) (q (w 0x6ba455c5b71155 0x180450841af80a2 0x15e09e80569423 0xd8201dc6030075) (w 0xd54507413d8b72 0x283e30987a886c3 0x29ca3ebc5b50fad 0x16dc51f4a7387b6))))) (q (q (q (q (w 0xee0a0803a9563 0xd820a0c22f1225 0x88c06743618956 0x2b5c3c88abc95c3) (w 0x27564ea87648f23 0x17d42fc82e70472 0x1e6c25f4ae38eb2 0xc1c1dd86dd097f)) (q (w 0x280a572c6430afe 0x1dd41fa85b3014a 0x29622c8ae508ca 0x156c183852914b5) (w 0x7642b240a5814a 0x23ac03f8a69086e 0x119618383ba83b3 0x1dfc3ac85f90149))) (q (q (w 0x49c3c8876b02c2 0x1d6c0ec877d09de 0x2b960088a8701d2 0x2b940c4830304c5) (w 0x1e443b587590bea 0x7643be84ef0472 0x4454380e90eb6 0x2b96093857e8607)) (q (w 0x119457281890371 0x1d543a886830f32 0x7643be84ef0606 0x8e455482ed01d6) (w 0x1dac3ad876713aa 0x1d6454385f50bf2 0xa3407487910022 0x10bc2bf40eb95c6)))) (q (q (q (w 0xdc0ea81f08607 0x1a242bf834d0a62 0x1aa4346827d008a 0xd36355867d1212) (w 0x119647a86c30f85 0xbf41dd4531900e 0x137c277877d0a62 0x1dac3548799069a)) (q (w 0xd3618181e50efe 0x1754141851d0985 0x3d4076841701a6 0x130e09a803301db) (w 0x1a263d3810304c9 0x161204cc0990c89 0x1932322c9090e0a 0x21da04fc467013e))) (q (q (w 0x14743c7864509de 0xd420b841f0baa 0x3b404c80f101e6 0x26633e85810bae) (w 0x1294079ca430f85 0x2643ba44678b66 0xd340938689013e 0x1aa434686690986)) (q (w 0x17e435686530d56 0x1bdc0b0877f0472 0x1e443b58a8713aa 0x1d6407586a70f4e) (w 0xc0c05240998bea 0x1440df409f89de 0x1540df40a581ea 0x105c2ea851d0b1a)))))) (q (q (q (q (q (w 0x17e404f8135014a 0x1bdc0b0877f0472 0x7643be84ef0bea 0x27e0088a8701d2) (w 0x1b442c6885d070d 0x10bc2ea861f0a3a 0x1a240788417083e 0x238c04f8041024e)) (q (w 0x1d9c0ec877d09de 0x4424085f50132 0x1c2c33487a701d2 0x194c355867d0d52) (w 0x3ac353874d0d5a 0x8e43ad87590bf2 0x1e443b58a8713aa 0x27e3d386f68133))) (q (q (w 0x1d6c04c828d1549 0x176204ccad7157a 0x109409c82eb0fa2 0x21843c940a58512) (w 0x22075c7650346 0x244c3b386c900ea 0x8e42fc82810efa 0x22dc1e241d9852e)) (q (w 0x9ec4798363080a 0x7660ec877e869b 0x280433188df06ad 0x1ac43e244058892) (w 0x16143b38735051a 0x10be11c851d0a9e 0x3bc1ab88a10ecd 0x175420b8445086e)))) (q (q (q (w 0x10143af8131085e 0x17e43bf855d09d2 0x2a1c04c827b0472 0x34c00881d901df) (w 0x1d9a0ecc2970502 0x1df448984059406 0x16dc53a80af0efe 0x7643b645d9835a)) (q (w 0x1a0c4fa41d9853a 0x8e400f8301037a 0x13bc04c83df04f6 0x191613d89ee8c3f) (w 0x1f6c32e801b14a1 0xedc471841f069a 0x1b84375873506c6 0xf7c13d82390bf2))) (q (q (w 0x8e4322809909de 0x1d5a1a6c4ef0132 0x191614089af0d36 0xa9c3be861f0699) (w 0x187e0ec84c7054a 0x1d7a03ec07d1509 0x60c3ba86450c3e 0x26405c89af04e6)) (q (w 0xa0403e85ab094a 0x7642da83af052e 0x2c408d88268c3f 0xfcc491883101ca) (w 0x3a44a08771064e 0x1372326c77d0b6a 0x1dc419381c7838e 0xd5c538893b10be))))) (q (q (q (q (w 0x175428e89ff0f1e 0x1d7c49e84491402 0x16d42c0877d0c9a 0x1936233827f0502) (w 0x26454385d70c3e 0x1db40ec82970022 0xf0c53641d9853a 0xbb422e83f70d4e)) (q (w 0x9ec11c85f90262 0x187e04c83df09d2 0x161439687990279 0x1d7c22485d50a3a) (w 0x17e43ba83df0c3e 0x4424082390132 0x1dfc274855d03b2 0x34c077461f950e))) (q (q (w 0x8e42fc85d90502 0xc84348835e81df 0x1a9c3568a6d0ca6 0x17e4098894105da) (w 0x157404c827b0472 0x1df4489885b09d2 0x13c24082390bf2 0x125c37c87c286bf)) (q (w 0xfdc2e885d508b2 0x9ec2fc8131085e 0x176a1fbc4e90aba 0x1754217c8f508de) (w 0xd7c1fb875f0892 0x3bc16382c5009a 0x2a1c04c861f0782 0x2af43bf81d90022)))) (q (q (q (w 0x250454b834c81df 0x11743be86ad012a 0x4c40c184a505da 0x7243af82730b56) (w 0x9fc32289af00fa 0x2e42fc83af0502 0x131c0ec827b0472 0x1dd41ef80ef0b6a)) (q (w 0x14742c1434d8132 0xc0c20f85d50ac2 0x247c27788e3082e 0x442408a870efa) (w 0x1c2c3cc845d012a 0x213c35686530d52 0x8e417686ab0cb6 0x9ec1ef81310bf2))) (q (q (w 0xbf449043038132 0xc0c0bf84f90a62 0x1e6432d884f0ee2 0x4c417686a90d56) (w 0x2a1c13d82390bf2 0xd441d643038132 0x6941b085ab0aa6 0x1dc43ab8081095a)) (q (w 0x16041d7877d10be 0x7942ea851d0b6a 0x6944d6840086bf 0x103c3ab805d0936) (w 0x129447a85ab01fa 0x175442d878f06be 0xc0c3af8449028a 0xb1c162804d009e))))))) (q (q (q (q (q (q (w 0x175c1d78775069a 0x4404c80b90b02 0x2a1c07785b503b2 0x24ec40281e280bb) (w 0x1e3c28b83570aa2 0x12ac28c8a128607 0x11142498357104e 0x159418185d10baa)) (q (w 0xc9c1f989231062 0x1aac32d884f0ee2 0x9ec074813105da 0x1d5a162c2c50b6a) (w 0x248c0e34303834a 0x71e2da832707e6 0x1dc442f842f0ef9 0x14743c78303038e))) (q (q (w 0xb143af84490baa 0x16042eb805d0c9a 0x8e454380990bf2 0x2af407781d90022) (w 0x1bd4038843280bb 0x22dc35986651216 0x7e443389050c8e 0xa0c069811905aa)) (q (w 0x217c094813b04fe 0x1df422e816b09de 0x17543e187570a3a 0x2040b085c90bae) (w 0x25c567875f05b2 0x1743b582a307be 0x17e404c823904f6 0x48c3804071950e)))) (q (q (q (w 0x1c43b68019103e 0x25c567875f0892 0x2e42fc83af07be 0x9ec11c8a870b92) (w 0x1dac15184810132 0xf5446b407180ba 0x1dc419383f3155e 0x1e9c3a6865b109e)) (q (w 0x4c417686a70d56 0x26413d82390bf2 0x5843bf85b30546 0x5a442f88e881df) (w 0x14743c7877d095a 0x16042ea84670eae 0x112455e875f0b66 0x1c43ba80ef0ebe))) (q (q (w 0x175c3b581610efe 0x4402e8099150e 0xa740ff876c80bb 0x25bc20c4071852e) (w 0x3be2ae85dd0786 0x3bc3bf85b5108d 0xbb435387ad0e9a 0x17e4098828d159e)) (q (w 0x1c40bd87670466 0x2641ef805d0eca 0x1be41f9832a81df 0x177422c879313ae) (w 0x1d34138877f0aba 0xbb43ba86a70b6e 0x17e42fa801101de 0x1c40bd87670466))))) (q (q (q (q (w 0x1d9447d875f0262 0x4f2077c09900ba 0x195c45c86d70902 0x25c1ef82a3134a) (w 0x1dac008809904ee 0xd3a08cc77501de 0x17042e188ed06c6 0x1aa43a687990bba)) (q (w 0x2b3c17680930d4e 0x120415182770bf2 0x264098855d0022 0x9dc34a88b8827b) (w 0x584049837a82c3 0x2642fc85dd0b86 0x157400884810546 0x5c50a84ca838f))) (q (q (w 0x1df200bc77f0426 0x344b783b50b16 0x1afc00b87b90642 0x24c04786430c52) (w 0x1e6432888b90192 0x1d543a887530c66 0x8a41198767038e 0x175c1d7813d047a)) (q (w 0x4413b8765150e 0x264098877f0aba 0x4f656a82ec802f 0x1aba0e3c7a70d4e) (w 0xdfc11e8ad900b2 0x188c35c86470062 0x11a437986f10dea 0x23c05e8193032a)))) (q (q (q (w 0x71c13282630126 0x17e42ee85c10b86 0xa8c13b805d0eca 0x3bc3b580110902) (w 0x4c42ae81190782 0x1ac409e40318132 0x17e400b80310eaa 0xa8c13b805d0eca)) (q (w 0x1dfc08c83c10ed6 0x5e04c813101de 0x5c018cac10ebd 0x18e4011401780ba) (w 0x156c476890f0de6 0x3b40198037006a 0x44240805d051a 0x24c54381190782))) (q (q (w 0x1e643468669159e 0x1aac32d80c90d52 0x4c42fc82a305da 0x264077876b04ee) (w 0x206442e877080b3 0x15441ab846f074e 0x147402c87670a82 0x46400b8011150e)) (q (w 0x1aa43858acf011a 0x1dac13b82a305da 0x17e404c813101de 0x2f620b83b680b3) (w 0x1aa43cc80590baa 0xa8c13b85f905da 0x26409880ef0ed6 0x23f42ee4059950e)))))) (q (q (q (q (q (w 0x2abc46b84590b52 0xf641f5877109fe 0x1d340be877d00b2 0x2b5417686a70f4e) (w 0x9dc02e87650bf2 0x464077876b0546 0x2af404c8131002e 0x209a00bc05d0062)) (q (w 0x16d44e4405987e6 0x40c03780a080bb 0x16e455587828133 0x28600b87810022) (w 0x1d6a076c07f157d 0x1632050c0a114f6 0x194c25c81bf066e 0x1aac356870b0cfa))) (q (q (w 0x12e2077c52b0d52 0x13bc2958aa70f6a 0x4f615281988207 0x13220ccc5490ecd) (w 0xcea0e3c55d09ce 0x1e7a0ecc48d0c9e 0x196c4d841f98456 0x84e2a585a283ff)) (q (w 0x8a632086d10715 0x8f63b381771381 0x1dcc138c083157d 0xb56044875e858b) (w 0x1dcc181c0830f25 0x1d7c0448772866f 0x14dc29286ce869b 0xd7e0bc89c0869f)))) (q (q (q (w 0x421b0c5170505 0x2a1c3b98017155a 0x25b42ae871486c7 0x1dfc50b89c086f7) (w 0x1dac15189a486ff 0x60c0de837f0cf2 0x8e41bd877f09ae 0x1e0428685f10a3a)) (q (w 0x2aac2e985d50f1e 0x7c13d83290eea 0x1dc43b284f10142 0x175c1b184410efa) (w 0x1dc20decabd150e 0x976050876504ba 0x1bfc1c1878905a9 0x25540ff81d90ac6))) (q (q (w 0x7c1f2877f063e 0x4fc22f85fb0ee2 0x27020ffc7650142 0x1dac4d781ff0d36) (w 0xa8c15382a50502 0x2843ba80b9052e 0xa96115886483ff 0x167445082c70481)) (q (w 0x1dac0ec855706f2 0x142c4f4831f12aa 0x13c400f83e50efe 0x117c3be87710eca) (w 0x288c2a4844b13e6 0x17240ff82a50ece 0x1df4278801f04f6 0xd8c12e87810bf6))))) (q (q (q (q (w 0x28409f87750ee2 0x1d940de8779150e 0x46419b41bd957a 0x2a1c0de8aab0f02) (w 0x7fe338870e83b3 0x6f40ec8011066d 0x9ec2fa82c4837b 0x11942ea41d98142)) (q (w 0x4643b9844111d6 0x2a1c0de8aab0f02 0xbbc11582708233 0xa5c4508767051a) (w 0x17ec24587070d62 0x976050813f08be 0x1ac412e83251565 0x112c512848b0e0e))) (q (q (w 0x117c3b98a77082e 0x1de4008813f0bf6 0x172416c81d90232 0x1dd41f285d7150e) (w 0x2af40de87710142 0x6f613d82708233 0xefc18c83710ba9 0x27943b983ef0882)) (q (w 0x2a1c5558781002e 0x1d9a12ec1190782 0x1f241e7417782ee 0xc54558846f10f2) (w 0xefc12e88df0952 0x279422083ef1382 0x2aac3c080170ee6 0x4641e080a10172)))) (q (q (q (w 0x443b94017950e 0x1a7c30c4011802e 0x28941408a911046 0xa3414b876d0ebe) (w 0xb640fc82a5050e 0x20c2b241f98b92 0x112c22681db83b6 0x267a12eca6f0876)) (q (w 0x1db43dd86ab0cb6 0x13c40fc876704ba 0x1d943b8801f075e 0x1de409f85fb03b2) (w 0x2a1c08c80170022 0xb5416c85d70142 0x441af80110efa 0x5c1818010802f))) (q (q (w 0x5e2ae83168023 0xd5a08cc4ad1381 0x1fac0f641f9861e 0xf8c0ff425d9462) (w 0x1ba43b241ff812e 0x1db436489c0854b 0x1dfa153c297053a 0xe943c342c787a6)) (q (w 0xc564eb8008861f 0x1aa40e4868d03d9 0x8cc29587c504fe 0x1db43b38765051a) (w 0xa5c14e82a700e2 0x1c62fc83630142 0x7241df83a31595 0x1d9408181ed05fa)))))))) (q (q (q (q (q (q (q (w 0x14ac14680e90606 0xfe42208abd0efa 0x1a340088a8706c6 0x1df403882ed0d52) (w 0x40e05081310bf2 0x27043bf8adf10fd 0xd5c2c283a30aba 0x14742a0855109de)) (q (w 0x1d9c0bd85d50eca 0xbb435686530206 0xd8c22080a10262 0x1df403885f9150e) (w 0x8e411986ee80e3 0x40c0de80708207 0x1d92038c3630142 0x1c455641bd804e))) (q (q (w 0x271c2454071950e 0x174c4f6844a853b 0x26c3f842a78ece 0x4f42ad861d1442) (w 0x59401b88b315be 0x238c2c28017040a 0x7d425c81b91202 0x19f4329871904ba)) (q (w 0x13bc3a6868d0e16 0x1a9c35486ab0d5a 0x7641818a330eca 0xcbc050828d0a56) (w 0x97c1b183af0022 0x1de43c081030bf6 0x175c16c8619054e 0x2ae204dca8706c6)))) (q (q (q (w 0x130c246899d06ba 0x1abc334868d0e06 0x1d9411582ef0d52 0x7642e2876d0606) (w 0xf641f8877508be 0x2a1c1b18011065e 0x16042fd80a10262 0x139425c413d851a)) (q (w 0xefc48b82fd0efe 0x268c2c783a31382 0x1d942e985d50a3a 0xf8c3e3425d8606) (w 0x16ac25789c08633 0xc643ba89e50b6e 0x1c0c12e84170896 0xbbc35486af0e16))) (q (q (w 0x76418187650456 0xebc008828d027a 0x2840988a8706c6 0x26e04d87790bf6) (w 0x112c55e81db0ecd 0x26c3b38a6f0876 0x2a1c1b185d705b2 0xb543be807101d2)) (q (w 0xfe4187407186c6 0x175c53b409b8882 0x2a1c1b180710136 0x1b1209ec2d90022) (w 0xc643ba89e50b6e 0x1c0c09e84170896 0x1d9411582ef0d5e 0xb540ec8303051a))))) (q (q (q (q (w 0x1de42fd813f075e 0x2a1c1b180710136 0x1c455980a10022 0xa8c13b89a480e3) (w 0x1dac119883b0d4e 0x5a04dc0a100e2 0x279446b401789c2 0x1dfc04d813d8eea)) (q (w 0x1ab43d38653002e 0xebc119883b0d4e 0x1dac15180a104ee 0x2aac3c083f900e2) (w 0xd8c00885d30be2 0x5e1b1823d150e 0x2243af828d0479 0x2afa00bc363002e))) (q (q (w 0x1e9c09e877f1296 0x20c3af83250d4e 0x29bc3b383af0112 0x17542eb82d90a3a) (w 0x17ec0ff877507e2 0x9dc15180170ef2 0x4405080710ed6 0x21b200bca8706c6)) (q (w 0x98c13281950326 0x1dfc01980350137 0xc9435387a7027a 0x1dd41f885c9144a) (w 0x11043bc85fb03fe 0x28413b82a3150e 0xd8c1d780710ed6 0x1aa433480f50022)))) (q (q (q (w 0x289420b828d064a 0xebc226875d0b92 0x5c22087790bf6 0x1dac13b82a3150e) (w 0x8f41b180a100e2 0xe8c47a401786c6 0xce1fc87870baa 0xa8c050827703fd)) (q (w 0x1de209ec0710ed6 0x28b43ba813d0066 0x4400b877d150e 0x19f44b9403386c6) (w 0x13e435587810efe 0x1d942fd82e90a02 0x1de43ae828d103a 0x289447a84a70a0a))) (q (q (w 0x10ec2258441089a 0xebc54385c90066 0x1dac15180a104ee 0x4400b877d00e2) (w 0x5c3be8ab306c6 0x5e28385a08023 0x189a019c42d0a59 0x17344c685bb06ca)) (q (w 0x2512038c7410b7a 0x34c14040a1812e 0x261437e897a827b 0xa0403a808a832b) (w 0x3a414b83af0172 0x4f407841d990b6 0x8a09ec4310cd2 0x1be43c9400d801a)))))) (q (q (q (q (q (w 0x1dd43b2877908e6 0x24741ec87850ed6 0x19ac36d891f076e 0x4414080d301e2) (w 0x16c43b441db8862 0x97630589930bd2 0x1dda151c17d0ef5 0x14cc151825d02fa)) (q (w 0x1d8412e87628547 0x16ec367425d8546 0x107421680ce8547 0xc3e15081d903fa) (w 0xa8e31485bd0545 0xd9c3a286db0775 0x7243a5867303e6 0xd3c151829704fe))) (q (q (w 0x1732151c6290b7a 0x16f406783258a6e 0xa8418782a3019f 0xa8e0ec81fd0462) (w 0x1fa2187cac30ebd 0x7ca0b1c79502c6 0x19241dc8163001e 0xbf41dc41f38b76)) (q (w 0x3e41ab839306ee 0x1464026808b1402 0x7cc28e825d0432 0x195c32c868d0f32) (w 0x34c1d780b90186 0xa0403a827f0392 0x19240b141f38ef2 0x18ec01180bf0cae)))) (q (q (q (w 0x2b6c02641638d9e 0x1fa40ee81e106ae 0x5bc513435d8026 0x134427a84b50fd2) (w 0x195c32c87ad0e16 0x3e407b835d017e 0xc04581971402 0x1d406980b902c6)) (q (w 0x1de438f86cf0cee 0x16ec35c86bb0642 0x53c37687808007 0x97410c804d0116) (w 0xf641f583b10006 0x1c8c2b3877903e6 0x41c03a85bb0d72 0xa0413f86a101fe))) (q (q (w 0x108c20e842d0f0a 0xa5c1d780b9082e 0xe0fe822104fa 0x173428e88b50775) (w 0x2fc32c87990e82 0xd5c1c9806b0026 0x13407080f901ee 0x1fa40ee81e10116)) (q (w 0x3fc083883700ea 0x1de4140827f0d42 0x9f414b83af0172 0x1c0c524897a81f3) (w 0x42c0ca40ff8e92 0xc07c80ff019e 0x8cc110827d0022 0x76411581fd0462))))) (q (q (q (q (w 0x29143b540038546 0x26bc3c287e902de 0xc1e0828104fe 0xa5c00880b90546) (w 0x3e606e875e8007 0x261a07fc297061d 0x108c4bd80710216 0xe40f5414f87d2)) (q (w 0x1dd20b1c63f002a 0x7ce50381979012 0xa5c00887790f0a 0x1abc3818011029e) (w 0xc17786a90b7a 0x1bd400d8646829f 0x1f6404b846b10fa 0x1b8c008829f0542))) (q (q (w 0x6e17783df0d4e 0xac20b1c1630d9d 0x58c35180430082 0xa5c13f81c90d9e) (w 0x14dc3ea404184fa 0x6c0204163885a 0x1aac32d868d0022 0xbbc35485bb0b7a)) (q (w 0x3fc0ec800302c6 0x6fa00dc14f07be 0x1adc186801f066a 0x123c4c685330d96) (w 0x5400d84231422 0x196c07f814f07be 0x1abc38186ab0cfa 0xbbc35485bb0b7a)))) (q (q (q (w 0x6e0ec800302c6 0x1de43ba85af1149 0x241a07fc7850083 0x1aa4346814f852e) (w 0x11641e3425d85de 0x14bc12e42a38bd6 0xe0ec80030036 0x2fc130816710d9)) (q (w 0x18d436f83eb0046 0x7a401a86410d42 0x3c407a810503ce 0x1cfc3a586330cda) (w 0xeea00dc1fd0862 0x196c36d80bf001a 0x18ec36c866b07d6 0x7a41a7810701ea))) (q (q (w 0x6c2de85cd019e 0xc218827d0022 0x76411581fd0462 0xeec1f58724801b) (w 0x3d42de8035076e 0x14cc29286690f32 0xbbc0b187d50d52 0xc21881d9001a)) (q (w 0x10c1058ac68007 0x6e13b876a801b 0x9fc417816f0fd1 0x146449d40438502) (w 0x104450385ea817f 0xa1408b807901ca 0x1f7c1368041017e 0x212203cc7850b62))))))) (q (q (q (q (q (q (w 0x1e143b288870b62 0x3c4069828501fe 0x14bc2e6874b0cda 0x3a40f2829700f2) (w 0x221c2f440798862 0x1d9450385b10336 0x3c406982850f0a 0x1b7c370852f0cda)) (q (w 0x1e41e083df123e 0x10c40f282970172 0xc13d801b0086 0x2e4008829703b2) (w 0x14942de898880f3 0xfa400886df0a6e 0xccc01a8022819f 0x19b41e4863b01ea))) (q (q (w 0x116c36f86e1069e 0x1b940ca80cf123e 0x123c32c80c100aa 0x10c41f489850dfa) (w 0x42c4d9826f011a 0x6c0218079032a 0x2e40ec800304f6 0x19cc0f64003852e)) (q (w 0x25c42e640238e96 0x10e01185bd0b76 0x72402185bd069d 0xc098830e8087) (w 0x10c13f4055852e 0xa5c14f86290c86 0xc170813b0252 0x1614279800c8087)))) (q (q (q (w 0x1b4c0f6868d0e5a 0x16f42dd80330d72 0x1e140f9852f0046 0x80c10582970ef2) (w 0x6da006c27d0d42 0x1b8c33e83c70176 0x1bc4345868f08d6 0x173421686b9029e)) (q (w 0xf7c01185bd0b76 0x9f43508203040e 0x1d7c569877c8047 0x3414b80230a66) (w 0x4c400880550086 0xb8409f813b0252 0x4c442d800305ba 0x10b419240038006))) (q (q (w 0x1e745418002801b 0x1daa001c00314fe 0xf7c22c8a450142 0x77402687b1135e) (w 0x1e0440481f302de 0x3dc05c87790012 0x37413f893d01f6 0x8e14b80110502)) (q (w 0x7cc07887ff123d 0x34c3af87790862 0xa5c00880230502 0xb7c2ff86010be2) (w 0x443c282e305b6 0xf407340038006 0x1341ab8023888e 0xf62b9856d028a))))) (q (q (q (q (w 0x1df2021c0af1035 0x13a4277877f08ce 0x1042ab8585054a 0x6f403540558782) (w 0xf203cc2210456 0x17ac2f489ab08ee 0xf62408a070f02 0x262a05dc4ef03f5)) (q (w 0xd043b840cf84f6 0xf241d9831f05fa 0x1dd41ff832d011a 0x16c41d786e904de) (w 0x16fc3b640e78efe 0x1ec2001c00301f7 0x1d9a07fc145088e 0x27bc38941058a96))) (q (q (w 0x167a083c4e51502 0x2c3dc410b8482 0xe5412682128277 0x58e2b68356829f) (w 0x17ac2f48a0908f2 0x6f6001878282df 0x257a0ecc42501e1 0x176a0eec76d052e)) (q (w 0x20443bc41e788f2 0x73e0c381ce83d3 0x5ba0fdc4791545 0x5be2d787810c0a) (w 0x23447d88b90ebd 0x116414e41fd9036 0x13bc0dc42138bd6 0xd5c25380f28483)))) (q (q (q (w 0x9043be40f38cc6 0x24e2079c76501e6 0x11e452b83a71032 0x9cc0c180f306aa) (w 0x30a079c5810b5e 0x4fc33e80f3011a 0x7f43b281d10ee2 0x40c51886ab0cb6)) (q (w 0x262079c8110ef2 0x109445c80f1025e 0x7f43b280f30ebe 0x1aa435586690cb6) (w 0x40c3bc8a31027e 0x3ce408816f0ed6 0x291c2f488a702c5 0x3ca0b7c605132e))) (q (q (w 0x77414b82990536 0x181c50240f3837a 0x3ce079877483bb 0x1e0c0fec1e90ee9) (w 0xc14b80f307d2 0x5c400389cc8007 0x5c604b876a81e7 0x291a126c1311289)) (q (w 0x291a12ec60513f6 0x1db45488aab1542 0x1dac3c082990c0a 0x93213bc297075e) (w 0x5bc2f5875f08b2 0x1e042d883df0c0a 0xa5c13b8815011a 0x227c28b835682df)))))) (q (q (q (w 0x9fc50485d30ba2 0xa5c3b582990eda 0x22e436a81d8849b 0x6bc0f84277827e) (w 0x8cc354887d0d1a 0x29c428e87671466 0x1e341ab85d506b2 0x1fa20f8c75f027e)) (q (w 0x28040f881e183c2 0x34c0e482770ebe 0xa843b6828104fe 0x1dac3bc8299053e) (w 0x5c412685f10c0e 0x5c60b783df052e 0x174c2e885130f19 0x282444a85d083e3))) (q (q (w 0x9de3978586849b 0x180c51887d10425 0x17a40f8875f0262 0x1de44d5824c84fb) (w 0x16c41ef85e904fa 0x5bc0b882970206 0x16c4046826e84fb 0x122a0b8c29702e2)) (q (w 0xa6e20b878d12ea 0x1aac32d81710185 0x181c3bc813f1462 0xf7c0b7810304fa) (w 0x2df 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,631375415076904915870855659545),(2,216056316706820),(6,114852675792869329075666989),(8,1040449),(10,84628054252205136379322373),(11,77380144857950869198864553),(12,544757697216916351233681227817),(13,100059920670745),(17,557138911699592948717769171089),(18,905319193217540233),(21,119308287082633),(22,13423091849),(24,327708),(25,114852675792884722775466044),(29,279803768724218858952743911441),(30,631423777275340859256414912624),(32,1148548759614652502),(33,118210252169363),(34,222654191878160),(42,61149660352926708950763298274050572336),(43,794796194426524534466469371921),(44,8523409194030191943830),(46,127005875314838),(49,1044950023857815697),(50,12819243169),(52,633901773564607953291932598487),(56,1032563192300352999247141576764),(60,515043810768765031977266323501),(61,135255098056851),(62,117661972979867),(76,3173083200348500451344),(77,767553956484439344096070467588),(79,15237289858851003555881),(80,28413003779744716084740121),(82,21269940085029926593766806030467334173),(83,140200014766233),(84,118209782161510),(93,95115339964457),(94,186931808501845),(95,131403183644839),(98,12654862782119964491784),(102,11275608201),(103,792319407653467450360950235161),(106,85837127663796649277497369),(115,255945842456644539345155592298581725865192168446689365),(117,127008022913064),(118,1253416),(119,53337869759104901490456542479332515881),(121,9076779986645838782627),(124,102815008776220),(125,1523837),(126,9335038892430503157900),(127,633898146196781227154322202769),(128,106390194929469984315006999),(129,7583834161),(130,132507057627180),(131,309516143387694676285791215654),(133,77380144857966262831390878),(134,130869688240410236721250326),(135,12550676639),(140,15504007381),(151,84628054252205136177995793),(155,1062181872851422762905601449992),(157,21762362033678585266544649),(158,1032499423640084124405732737053),(160,38690312209626245336768553),(162,123706736386205),(167,9445818460806594273425),(175,1008911880453062808),(176,26598766387504839498342422),(177,1148550412171428044),(179,227051970019363),(183,5172640872888327176404977630773273),(187,1335340),(202,38690238350587407584460825),(203,1153061707440439382),(204,139104396091436),(205,9076761955202013356184),(206,9076870068535265927331),(215,2804112281281264459785),(221,89464311009555305910837273),(222,1134953839704137753),(227,13208440776058034790470),(231,15237474508084322050083),(232,279803768465896887926265290777),(236,85837312243827926880198682),(237,258645672099826374551089567021258649083929),(238,140204712927389),(239,129205569806511),(240,129205167022108),(243,9408979008708549238941),(244,1148557007630352480),(248,140754468855965),(249,77077322891018985135669334),(252,1053962173867958469),(253,9445881522748665880791),(254,1148557005951860822),(255,38386973832962032150175769),(256,32039854976018154646650896),(262,128452426897000134244384806),(265,58491224742820726905684445212072149024),(266,100067035119783),(276,33853465088905123471802384),(285,174243349399718713272202334999125107589137),(286,1744940),(287,106114751766686),(288,89464680070537569198481446),(289,106114751733918),(290,132503030800542),(294,140754468856026),(300,1080969475564863656),(301,8855234388183685071007),(302,140204713058461),(312,1744936),(315,126941380519152061321445424),(325,5760432126237656052822839486816272),(330,316946805938140662435688980505),(333,3925275557419821701443355407514879389832839184),(337,846828367532602911857897562134),(339,140754468642860),(341,11437553315291949621286),(354,688168),(355,7969961829224621981798),(362,1744924),(385,1745065),(386,32040260867454665727688722),(394,999917328065290402),(395,911162558709727164258098618413),(396,871548477969045276132028710937),(411,1384532),(415,74357535088955371766227094),(419,70126110225840184923570312),(420,8892303531561723437201),(422,688156),(429,2596376236834146595018266737246240),(431,1876181),(432,130307900006554),(436,140754468872365),(487,8191327264458147430550),(496,106390158108042179981795401),(510,119310501748832),(514,1196076),(532,871548477452536439868466921501),(553,1135030266232471708),(554,9298154428528259072029),(555,1085493419445952713),(563,15504023767),(579,106692426240241958979502112),(600,1067479570826682530),(605,1603338648727232585),(607,128462867983860224796344405),(614,3800484190580992712742),(619,1071984270166769830),(621,140200283398314),(641,100066832949305),(655,1603343596932366437),(657,1603340298196131885),(703,571998937205162000),(717,1153061708313092311),(723,9445818464106203160752),(784,1148548761762881719),(785,218255339962372),(786,16624242828372074685399044),(788,224853215133712),(789,1783461189653897245),(790,2892119),(791,3481897),(792,3514709),(793,3547417),(798,26599578080273429224931336),(799,3350797),(800,213858098855952),(803,220455168622608),(805,7261375016351812522042289601888272),(808,3481959),(809,3481969),(810,140754468872427),(813,3449113),(815,3514649),(816,3121509),(817,139103590523037),(819,155588009607244),(820,3416349),(822,3547421),(823,3514697),(825,3547437),(826,1153054008711504032),(830,3449129),(831,13208364209916567281737),(833,3547433),(834,3186987),(835,3219755),(836,15237289858851003424795),(838,3416365),(841,3006801),(846,3547447),(850,132507057733676),(856,3547457),(859,3252549),(860,216061149134924),(862,3252551),(864,15237582624166152822822),(865,120409074008211),(867,279806488991789448598548226052),(868,104466155413667),(869,217710416576588),(870,15235047526),(871,224307486343244),(876,309511609325615847861299388438),(877,3449173),(879,38690238400123704950882333),(881,3383639),(883,316941969976562750889574768665),(884,118210252169385),(887,360488),(892,999917878961954963),(897,3514721),(901,3416421),(902,3449189),(903,11437373172956122243097),(908,90673421238057828771667985),(912,1062976521022054601),(915,14905536726140376105006),(920,911162558709686628011282538541),(921,3023145),(923,89767464981835224367890480),(924,911162558709718157057434427433),(925,2596428233035879711148225352409113),(926,16624242828369326241873924),(928,3416445),(929,61147063951932887628704169165414842398),(934,3383679),(935,13134590742770135670829),(939,1327261),(963,8449599696438547857609),(965,12618009843965538787359),(966,139103926198429),(967,1144046262788399291),(969,1384594),(970,3911115109376611991556),(971,1876008),(972,3416405),(973,3481957),(974,1417373),(975,2596405940442843603616966581157896),(976,128658297356515),(977,125355869667475),(978,9076834012795984167062),(979,3383607),(980,140754468872421),(981,255035295425023585710525194272),(982,3383655),(983,4058770141607484645417),(984,77380144799411771899379857),(985,3121473),(987,871548477895258300936769216537),(990,9076798002144061595846),(991,911201249501124242772062961712),(992,9076798002144061595798),(993,1876114),(996,100065961246871),(997,871548476862227118711416299549),(998,3121521),(999,316946805938140662435689111593),(1001,97021019827457707991564320),(1002,2596457946921626782605488106635296),(1003,1040449173949014168),(1004,12617996332616766644249),(1005,3911115109377417396240),(1006,61147084234342491280401618561539637278),(1007,140200283398294),(1008,8818030112624548962345),(1009,119310501748822),(1010,132506788896870),(1011,140754468774061),(1012,1327132),(1014,1876121),(1015,3023205),(1017,8781695141208057897161),(1018,77379554490087314501664913),(1019,2924885),(1020,106115691405456),(1021,140750441808031),(1022,209463139827797),(1024,1148557009375518910),(1025,140754468577477),(1027,1062977070912282820),(1028,1153061707440644286),(1029,8892375574860164022408),(1030,1107991623756079254),(1031,138547122937921),(1032,1148557008301646014),(1033,140200551866512),(1035,5679292583093809250455823604457476),(1036,8523395679382683590806),(1038,8707908163813708046537),(1040,13134568225872584286281),(1042,911162558709718157058575302673),(1044,131403519107230),(1045,77380661380308376332140718),(1046,132504104607902),(1047,855784545655677080),(1048,9076811514592278274246),(1049,97318457319582),(1050,995382389537726610),(1051,14832353435),(1052,106115422937242),(1054,32644797613768524266078249),(1055,11437445230550160171049),(1056,1040457422434017446),(1057,118209782268057),(1058,83567246254121),(1060,1107989974220087459),(1061,77380144848943669944123561),(1062,250093207523047756379608817689),(1064,118210252169369),(1065,32644723808797624141160489),(1066,1531279404549447753),(1067,1603343596731015213),(1068,12544240887016878317597),(1069,360476),(1070,13134590746619500208201),(1072,118209782268051),(1073,871543943390394556651951104032),(1076,127006345191593),(1077,4103511359879034376755541690397597659153285136),(1079,1764730586463366491866564026171417),(1080,1531292599292985429),(1081,215510050996295),(1082,3984965149813686050889),(1085,16980344941),(1086,21269432945554116374103402128552935432),(1088,8560194570494699421849),(1089,84628054391824972708519944),(1090,1085478022457639057),(1091,131403183644834),(1092,911162558709718157058575507504),(1093,140200551833744),(1094,1153061707239112887),(1095,106115691372688),(1096,8560284664479895593158),(1097,9076793500193768792262),(1099,77380144830936419401334960),(1100,12550750271),(1101,9076883580983483097254),(1102,9445818464105129156753),(1103,121510733267131),(1105,8191327264457341984921),(1107,9445881518899032973502),(1108,77380661380305079072645321),(1109,118210252169378),(1110,13208440776058102145062),(1111,89464679944436779632107545),(1112,84628386437721898168295441),(1115,3763460089245669244944),(1116,84628054292745779161538582),(1117,9445746397711977652305),(1118,100067236446375),(1119,74357498236005667501949096),(1120,8523427204579471048872),(1121,116559172567192),(1122,1531277205526192157),(1123,1531277205324406809),(1124,38690312209628994250514480),(1125,360472),(1126,117658348617879),(1127,1108003168359596184),(1128,1080995318115123374),(1129,15385039474368619126857),(1130,9335106469518751998149),(1132,46527969795707080394128591874676695048),(1133,141304359002208),(1134,141304223744096),(1135,139103993372892),(1136,8191345279406278180960),(1138,229255423000677),(1139,176478864867429),(1143,1603340847884836905),(1144,12618144956902229598230),(1146,139104127590618),(1147,77380144799411771899748512),(1148,1153060609002873052),(1149,1384605),(1151,140200686051494),(1152,89464347826477860678475781),(1153,96718677692073663508447261),(1156,89464347826481709439066147),(1157,983013855540413912530955739154),(1158,140202900938967),(1159,1531279404348022809),(1160,140200686051478),(1162,1071984270166646947),(1163,8892402627246401446051),(1164,9445881518900375281886),(1165,135255098613907),(1167,1531274456680013849),(1170,28412966877252668013076505),(1171,26599504284289935131983880),(1172,1603350193800781869),(1173,1153054008711422112),(1174,9445818439365110898848),(1175,2892057),(1176,10920936402533539455001),(1177,31133049917344037797814313),(1178,34155954888286810734436393),(1179,819743653069250706),(1181,128654404575399),(1182,104466155282579),(1183,21269615544193951812132519698879668255),(1185,84628386433218299480481817),(1187,107900798693559874546376729),(1188,32644834507276465109377092),(1189,267426182052032283734584959017),(1190,2810197),(1191,3468402265407464579142),(1192,26598434314576969217523720),(1193,1153027618821636241),(1195,140754468872405),(1196,229254349127765),(1197,911162558709727164258098479149),(1198,911162558709727160407928733737),(1200,1860038329056813078),(1201,7748194939520871458821082179813392),(1202,1067482317055287450),(1203,16510632098),(1204,71335183677961896250147016),(1205,792320315380849830560816037933),(1211,1715919842378825750),(1212,871548477895258300936769675296),(1214,106390084249006641368277017),(1215,26599578080273431238328342),(1216,31133049917339089525587993),(1217,92366024007753),(1218,1878069770600488985),(1222,1878051628054650948),(1223,9445818464106941120593),(1224,1153061708514517151),(1225,1148550412104376535),(1226,1085496718316462281),(1228,1139543212379906244),(1229,1153061707843117231),(1230,871548477969045275582340005917),(1232,1139543212782469324),(1233,139104396091610),(1234,15237402452140289875993),(1235,12544348967910376710169),(1236,127005875265686),(1239,117658147291287),(1242,1878051627987542041),(1243,1384492),(1244,1603343596999467109),(1245,1603350194404778085),(1246,1153027620029784240),(1247,693320777689975230534252699656),(1248,1745058),(1249,1535779155886137366),(1250,130307430449349),(1253,140200014897321),(1255,9445872508402451398830),(1256,77380661434359820815483102),(1257,135252212498591),(1258,327704),(1260,4685981958111478079561),(1261,135252211654696),(1262,1053948428227543194),(1263,140754468823269),(1264,1107991623756079270),(1265,1896066026564132932),(1267,534854781217969167059611959432),(1268,3800421132487614603289),(1269,114852565058374337016070204),(1270,140754468823213),(1272,126455314186407),(1273,1085496718316232877),(1275,89464237222579010602868744),(1276,132507057823962),(1277,1153060609002807453),(1278,140754468692125),(1279,130307900031163),(1280,120409275457693),(1281,1417362),(1282,140754468741277),(1283,141295700803680),(1284,17181941965),(1285,138554573095021),(1286,127006345191587),(1287,139104396026049),(1288,2535568624824531810044838058237984),(1292,1384476),(1293,14647039066893768007684),(1294,792320315381066004991190474777),(1295,792320314938127972792055300137),(1299,747653619948109896),(1300,140754468741164),(1301,1603343596999450665),(1303,77078097884011944036024486),(1305,792315780876008606474164346905),(1306,9445881516149850955920),(1307,77380587593335931865243849),(1308,77380661380311127124738249),(1309,1148550411634614487),(1310,135255299866787),(1311,135255098581205),(1312,77379554490086765215948960),(1313,135255098581139),(1317,1148549312122929356),(1318,131950053400641),(1319,9408979023553500029150),(1321,631423777755109345156205625502),(1322,106692426240240859199438880),(1324,77380144857966264442298513),(1325,3984965149814021595204),(1326,139103926198300),(1327,106114550341785),(1328,140202900865207),(1329,119307280056392),(1330,140754468315293),(1331,17181802620),(1332,1327257),(1333,77380587593332083373277384),(1336,139101979648157),(1337,12618144956902162473030),(1338,74357424264360346458062998),(1340,1253404),(1342,1384601),(1344,13134644787066249257001),(1347,2064511),(1348,12617996333166656741407),(1349,871548476862227118161660485661),(1350,1071986469458714794),(1351,16510632083),(1353,871548477452536439869004161056),(1354,116554742833239),(1356,792320315380849830560816013353),(1357,12544240884268300673101),(1358,105565330546729),(1359,105565331456057),(1362,1253420),(1366,16980385904),(1369,1876012),(1370,1286188),(1371,176477790994517),(1373,77380144857964063808282799),(1374,1523839),(1375,1196072),(1376,1286184),(1378,1153060608130318533),(1380,732891938021731965830582026265),(1382,1531279404482338889),(1384,8389140541),(1387,229400),(1390,792320314938127971692275015697),(1391,16577388646),(1392,37782252619199738525622302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c628c82190af1 0x5cc0f18a7106ad 0x1f428c82190b56 0x5ce140827f1402) (w 0x6f213ec40f0b55 0x1d5a001c00302de 0x1db414b827f02d6 0x5ce0b98a5282df)) (q (w 0x5bc0dec2871569 0x1d4501416f8006 0xa7627087dc850f 0x105c14d8385091d) (w 0x37450081728537 0x2ab43bc41738502 0xa343038a28854b 0xa02158c75f0ef2))) (q (q (w 0xa343b68767050e 0xa5c0b7875f0512 0x1cc55f40038006 0x17ac23b88cc82df) (w 0x7a60f487790c0e 0x276a143c8ab0ee9 0xc13d801b0b62 0x7f61f481fc8007)) (q (w 0xb6e401854d100d 0x3c407a80510131 0x4c4319866d1172 0xb7600887848133) (w 0x26406440038006 0x4c407840998c66 0x1e0c4c2877885bf 0x1de422c897885c3)))) (q (q (q (w 0x1dd42d788090bd6 0xba435787030f06 0x2024407877885c7 0x20243bc430d8eea) (w 0x342de8ae0861f 0x4fc1878774864b 0xb8e001830d05c6 0x281c119852f03d9)) (q (w 0x404132430d8392 0xc34211897d08da 0x16f42dd86b90de2 0x1c0c3c18767001a) (w 0x1abc3d3868d0e82 0xc00886a70d52 0x8cc503430d8be2 0xba4173813f0ece))) (q (q (w 0x4417185f1061a 0x1dac13f879d0006 0x182c02c857885c7 0x86428c880908e6) (w 0x1dd402087790ee2 0x1d7c17183e907d6 0x2e4140827f0f92 0x10e407f81628083)) (q (w 0x162202cc1450f62 0x1d0432985cd1176 0x14bc17386a90d5a 0x1643c0885b0466) (w 0x11cc0a285e70aae 0x58e3ba85af0ebe 0x1bd44be809308d9 0x1e9c038870304ca))))) (q (q (q (q (w 0x16f435386a90d5e 0x1c609f842305d2 0xc00881630ef2 0x11cc02c899282c7) (w 0x18042ff87790f02 0x1d7c3ba881302c6 0x23da02cc2cb0f06 0x179c2b68357088e)) (q (w 0x16602c876a82c7 0x98c0f680930401 0x16f401985bb04ca 0x1aa43d3868d0e82) (w 0x8cc29782e70d4e 0x281c409804f10b6 0x12042f880030022 0x1c2171c76b0403))) (q (q (w 0x1dac3bc80030022 0x1643c185f105c6 0x51410087f480b3 0x1de43b8881308e6) (w 0x1e0c3af876b0eea 0x1641ec83e907d6 0x1de2020c0410596 0x1043b6405987d2)) (q (w 0x132020c7830b7e 0x8641ab857901fe 0x17ac2f685ad0a32 0xa0413f8a0101ba) (w 0xb9c094832480e3 0x1e9c3a086a705d2 0xc42d870f0d2e 0x3fe297885a81bb)))) (q (q (q (w 0x37602080dd0ed5 0x172c38789b50d2d 0x10406e876b0006 0xb2403840418f06) (w 0x1d7c3ba847301f6 0x1ec421c816280e3 0x3fc02a40dd828a 0x14bc55940558592)) (q (w 0x194c02a80fa81ff 0x281c11c82e70d5a 0xc008848100e2 0x1dd4020875f1582) (w 0xba417086a880ab 0x1c60018779027e 0x29d453084ab1275 0xa044d7807d04e6))) (q (q (w 0x16c426d82c90f3a 0x3ec094cac1035a 0x2e403880550782 0x156020875f075e) (w 0x222a038c5f11011 0x11cc03882cf01ba 0x17c43af85b10eea 0x17fc3c086010ef2)) (q (w 0x16c4008803c80e3 0x2e41d783c10252 0x58e29e8766807b 0x8062d580810759) (w 0x1d7c10084af0fd1 0x374238802306ae 0xb44167888b028a 0x1c41e08129007a)))))) (q (q (q (q (q (w 0x18042ff87790f02 0x2e43af80550be2 0x1e0c02085b1075e 0x151428085988047) (w 0x1062ff8a1e807b 0x215a02ac003107d 0x11cc520407189d2 0x22a206ec60b072e)) (q (w 0x9c1a241298c16 0x181c502875e828b 0x116c14e42018046 0x16b43ba877f0f16) (w 0x122c22c85e70b5e 0x1abc37186530e06 0xba411986a70d5a 0x4fc3b386030efa))) (q (q (w 0x1dac0f8878111ea 0x97402c877914ca 0x174c21e84170006 0x7c601185d10a3a) (w 0x1d9c14ec52b1455 0x1dd4460877d1406 0x2043b8870f0efe 0x23ec3b281d100aa)) (q (w 0x1a9c35487a70e16 0x1dac3c0813f05d2 0x9740f885f10ef2 0x15601182010006) (w 0x4fc30187d31465 0x1643bc87810ece 0x14ec2a085e708b2 0x105c21e8357049a)))) (q (q (q (w 0x16c42e985d11412 0x156436381f48103 0x746274858d0b0a 0x7c62d583ab0f85) (w 0x100c0e8877f094a 0x16c42ea887b11ea 0x18143c087790be2 0x72c0f541d19582)) (q (w 0xa6c22d86c70f2a 0x1f0c03683a90eea 0x122c28784a70b56 0x74420b878d091e) (w 0x2a4c56080150b62 0x1e042f880590ef2 0x2ad2036cab30c0a 0x1c0c036877d053a))) (q (q (w 0x1a34385865b0ca6 0x1aa435586ad0d5e 0x2b0409f810305d2 0x17c430287790f02) (w 0x80400180550102 0x2a6a011c75f0046 0x9ec01840558842 0x2c04d40238046)) (q (w 0x18cc33680c901ea 0xedc36b86e10f4e 0x28ec409877f009e 0x1e0409880031012) (w 0x25c36c406d8862 0x1b603687750103 0xd2c48684c11389 0x19402f88970b46))))) (q (q (q (q (w 0x37409485071026 0x1dc43ba81f3072e 0x1b41ec83eb07be 0x12040118011075e) (w 0x1e0c07d87810ed6 0x280c3d08a8e80cb 0x1dfc3d5876702fe 0x1dac09880031476)) (q (w 0x246403287650046 0x1962d7878108e6 0x1943ba83df0101 0xa943b580230f06) (w 0x10dc2e940658902 0x23c33380da80db 0x99416f80330126 0x16fc3d386690e82))) (q (q (w 0x1a9c35485bb0b7a 0x1e0c21885ff05d2 0xce09880030ed6 0x11cc527806d0499) (w 0x8c03280330b5e 0xf7c04b816080cb 0x1b6001876b0eea 0x3ea032c02300ca)) (q (w 0x1e0c40480818592 0xf5c19f832a81b7 0x36e06d806481bb 0x192094c0fb0f05) (w 0xf7c36c808d0fbe 0x36c01187830eea 0x1204152878301f6 0x247c164819681b7)))) (q (q (q (w 0x1aa42df87990eda 0x1e0c21885ff05d2 0x273a0b0c1310006 0x11cc40885e7059e) (w 0x36c0b085810b62 0x5820cbc02300ca 0x19401180db0ba6 0xb944da86a88397)) (q (w 0x72c20b810303a3 0x4c400181970eea 0x8320cbc02301b6 0xb920c8c1cd0322) (w 0x105c08181cd956e 0x36c09880030396 0x111452541cb8046 0x11cc41884990bce))) (q (q (w 0x1dd444583270732 0xfac1ef81fd0ee2 0x16c40cb81cb07b2 0x8c03280db02c2) (w 0xb84354890280cb 0x36e3bc80030f06 0x19406d81fb00d9 0x282406d41618046)) (q (w 0x36a0cbc02300ca 0x72e01180650ba2 0xcac01fc03f00f1 0x1d9c36180b307ae) (w 0xb340e585490b22 0x3a405c815f1026 0xe9c2f385eb05b2 0x58448c819706ae))))))) (q (q (q (q (q (q (w 0x19406d806d0b5e 0x278c33540798046 0x26c0c983090516 0x64c26841eb84c6) (w 0x1a6433486510516 0x88c11881eb0d2e 0x15242a187670efa 0xc74195833d0b46)) (q (w 0x4741eb80dd07a2 0x88403c876d05a6 0x164098800305b2 0x17ac3b58779084a) (w 0xe9c2f385730aae 0x58448c819706ae 0x36c03685af0efe 0x26a03cc02300ca))) (q (q (w 0x3d4064800b00a2 0x1aac3d386690cb6 0x1e417286a70d52 0x16409880030efe) (w 0x8c0328779084a 0x21343b240518ed6 0x169c51c82450ee2 0x1df44d1845106d6)) (q (w 0x15bc4c880690b36 0x3a41d785d300a2 0x19406d806d0ef2 0x63c0b340518046) (w 0x188c35c864703a6 0x1a637986f10dea 0x2c047840708da 0x32424581010852)))) (q (q (q (w 0x1c0c0ec80f51172 0x1aac35786690cb6 0xec17486a70d52 0xf0402887810c06) (w 0xc008876b00da 0x1de421280590262 0x1e02005c02300ca 0x8c03280db03f6)) (q (w 0x216401f87708077 0x1df411180990dc2 0x151c2a185910ece 0xec2f381cb0a92) (w 0x2e40af80590262 0x97c3bc842505b2 0x1e0451a83c10b62 0x3a403280db0016))) (q (q (w 0x4c400181cd0046 0x1943bc842500b2 0x25409d403b8046 0x22e406480f51042) (w 0x1b74319866d0f36 0x8ac11182310dc2 0x15243be8767123e 0x4c42e788f90a3a)) (q (w 0x36c3bc842500b2 0x1dc201fc02300ca 0x1b741a4879b1042 0x8ac48f888b0eca) (w 0x268c3b3877d114e 0x72c28e85490a86 0x36c3bc8425007e 0x1e0400585b10046))))) (q (q (q (q (w 0xebc05c83ff0efe 0xec196877500ca 0xc01d877503a2 0x1943bc84250262) (w 0x263c244403b8046 0x1b6c3b286ff09fa 0x29ac3be8859109a 0x10941d7882b0ee2)) (q (w 0x8840e6403f8ade 0xb3c2f38459007e 0x1e0401d88010ade 0x109402c81310006) (w 0x8c03280db0ef2 0x1efa01dc00b0b62 0x1743b282590176 0x179c4e8806b0aae))) (q (q (w 0x4c22c83791116 0xbc0818213011a 0x22e406487cb091e 0x196c329870301ea) (w 0x1aac35686af0cd2 0x160430182e90d52 0x36c00585b10076 0x4c40018779084a)) (q (w 0x2e4032815f00b2 0x2e16c802301d2 0xa8a01dc48103e5 0xec48f86d70dc6) (w 0x2042d8826f011a 0x8c00887830862 0xa942c0800b0036 0x247a01dc5810902)))) (q (q (q (w 0x116423987751386 0x16c4137888d011a 0x9ba01fc4310102 0x642028c5b103d2) (w 0xdc3ed87950abe 0x35406b80d9006a 0x1b7433682df01ea 0x2f409880030dc2)) (q (w 0x111421b83570a1e 0x40c3bf85cf082e 0x1db40bd87670f02 0x144445804f0592) (w 0x8c01d803f0f06 0x2e413d87650902 0xeb201bc00b0036 0x23d425885ab00ee))) (q (q (w 0x179c23984710336 0xfc3c1803711a2 0x16c401183af0172 0x9ec3b2801b1396) (w 0x233a01bc00b0076 0x2e401b81a301d6 0x6c2d8827b0eca 0x20444640378016)) (q (w 0x1e0c300819508b2 0xdc3bc801b0262 0x2afa01dc00b0046 0xe6c425403f8df2) (w 0x17ac258827c809f 0x2432028c5b11092 0x138c43a40658f42 0x1dd419683490ee2)))))) (q (q (q (q (q (w 0x144445806507fe 0x150c29d89a30efa 0xebc05c85d10a3a 0x122a028c7650efe) (w 0x180c1198459090e 0x1d9c028878113a2 0x4c4001803b02f6 0x6c2d8827b0eca)) (q (w 0x2c01b8779084a 0x18c2d0403b8046 0x1462b784fd048a 0x1e4c1a580af07fd) (w 0x13fc1da806305fa 0x1aa43b88799004e 0x180c08182eb014a 0x222c3b680510f02))) (q (q (w 0x21a402e89d30592 0x1de4212803b0346 0xc1d780b9006e 0x6c2d880230262) (w 0x9e005827b0eca 0x1643ba8473007d 0x6c01383d907be 0xb82005c00b04f6)) (q (w 0x1a2013c6050c16 0xed4203846d001e 0x764037810901ea 0x10a4212894300ae) (w 0x1643bc88b90f96 0x9c3c080330c0e 0x19a43cc865b0e06 0x1a9c35486ab0d5e)))) (q (q (q (w 0x4400d876b05d2 0x9e2f881310006 0x16fc3b682c90279 0x1aa401386070f06) (w 0xc2f8813105d2 0x16446287788067 0xba435487990066 0xce2f881310006)) (q (w 0x4c42df81db0ed9 0x9c040825f04f6 0x2c01986070f06 0xc944db40378046) (w 0x1b6c3ba874508c2 0x1d9405c80e70dd2 0x654212805904f6 0x21a42ca87790262))) (q (q (w 0x16fc3b682c90c42 0x1164175848f06f2 0x65435486e50dfa 0xb643c1861b05c2) (w 0x1d942f881310006 0x164013803304f6 0xd6a013c779084a 0x9c30287810206)) (q (w 0xdc02c8779084a 0x17c401181310006 0x1e644d3400b8016 0x149c3ea40238cb2) (w 0x440058784804f 0xce3c18ad10017 0x26da01bc60506d1 0x23ec005875f051a))))) (q (q (q (q (w 0x21ec515877c8077 0x1462278663007f 0xd5c05e88df007d 0x1aa4385879900a2) (w 0x180c001823905da 0xec3b2825d0f02 0x7743bc813f00b2 0x1db201fc03303ce)) (q (w 0x2c01f8051837a 0x16c41648172807f 0x1dd4387876b00a2 0xbb435387a7007e) (w 0x1e0409f82390c06 0xebc0ee825d0ef2 0x1d94019800b0006 0x2adc176403f8076))) (q (q (w 0xfa421282390c06 0x1d9c01b82b10f02 0xfc3af8131051a 0xcc00580030eca) (w 0x5bc3ef40038076 0x6c01882890eda 0x1e14005800304f6 0x2e19b80038022)) (q (w 0x88c4b540338eca 0x44405a4037853e 0x1aa438584bc8077 0x24a201fc533019e) (w 0x8bc120405189e2 0x1663fb8acc80af 0x18e1a883550aa9 0x1961a883550aa5)))) (q (q (q (w 0xbba034c5ad145d 0x27fa036c139051a 0x16cc51f406f8ff2 0x14bc14985cc80f3) (w 0x2663308a808103 0x250a04dc0750501 0x1bfc18c40238046 0x2be2758ac8814b)) (q (w 0x195c05ac7a704cd 0x2ba05dc0971286 0xd9c25c40bd8e66 0x24da064c53503ea) (w 0xbea06bc0cb00e6 0x54c3fc40d982a6 0x20206dc2fb05ea 0xc6a06ec42b0bfa))) (q (q (w 0x1c2c49440e786e6 0x1c05187a481d7 0x29636d80a48147 0xbec17b82bd0485) (w 0x11c03089e68203 0x4ee1b089dc8207 0x1d3a09ec2b7106e 0x494061405980b2)) (q (w 0x25c47841258126 0x27e156809e82a7 0x1fe20afc52f0e71 0xbdc17d816184aa) (w 0xbdc12487f882cf 0x2954431417385f6 0x1c44515417b8c06 0x64629c8598831f)))))))) (q (q (q (q (q (q (q (w 0xc041f384231291 0x65e27b877e832b 0x14220cdc4c70655 0x131c19641bd898e) (w 0x736252877e8397 0x1e820e8c4ab0efd 0x131c2be41d3898e 0x76e2b7877e83b3)) (q (w 0x1dfa0eec4d30efd 0x13543bf41e789b2 0x7ae26b877e83d3 0x6aa0f9c4dd0efd) (w 0x131c2bc41ab898e 0x6a626381a883f7 0x1dfa0fec4fb0efd 0x13fc3bf420189f2))) (q (q (w 0x84e2d9877e841b 0x1dfa111c5ad0efd 0x15ac3bf41a38346 0x9062ba877e8463) (w 0x1dfa12ec5770efd 0xc9c3bf427d8ae2 0x6960d2877e8513 0x1dfa0d0c1a10efd)) (q (w 0x24543bf429b9082 0xa7e48b877e853b 0x1dfa151c7210efd 0x26643bf42b19322) (w 0xb7e44d877e85a7 0x1dfa170c9950efd 0x20ac3bf42e38fe6 0xbb64cd877e85d3)))) (q (q (q (w 0x1dfa184c8190efd 0x131c4f8430d93e6 0xc96506877e861f 0x1dfa193c8070efd) (w 0x1f5c3bf432b90d2 0xcce4d4877e865b 0x1dfa19ac8bf0efd 0x1743bf433794d6)) (q (w 0x6760ce877e80bb 0x1dfa19ec4670efd 0xb6c3bf41198232 0x1a6034877e85b7) (w 0x5c203cc0790efd 0x131c0514171898e 0x13b429381948147 0x141c1cd8144832b))) (q (q (w 0xcfe1f883cc828b 0x5cc06d8147047d 0x83c088883282e7 0x1b8c1e4434985ee) (w 0xbd415d8a5e869f 0x44417c43598cea 0xb1a059c0b3023a 0x76c2f3411d87e2)) (q (w 0x22c0658332858f 0x32e50787a30302 0xd640a3c1471059 0xd664a3885c8667) (w 0x1021adc657018d 0x13c452d404184ea 0x7342d5435d8602 0x88c0ed85e886c7))))) (q (q (q (q (w 0x65c0e6806886cb 0x2214447832a86cf 0x83c45e41a38346 0xba641682e88657) (w 0xdae3cc8431076d 0xaee43082bb0351 0x22021b9cadf13c1 0x25c1e5437b84a2)) (q (w 0xa240f3437f87c6 0x153415143838426 0xe2e1fc87788547 0x1de21c9c6150ef1) (w 0x183c3bc415182a2 0xeae3088778874b 0x1de21d8c4410ef1 0x185c3bc43b987f6))) (q (q (w 0xf0e24887788777 0x1de21e3c4490ef1 0x182c3bc43cb8886 0xe361c68778879b) (w 0x1de21e8c4450ef1 0xe443bc43d3887e 0xf5623987788723 0x1de21fbc4710ef1)) (q (w 0x11d43bc43f988ee 0x100e24a877887f7 0x1de21cbc3970ef1 0xe743bc43998732) (w 0xfce1f98778873b 0x1de21fac3f50ef1 0x55c3bc43ef87de 0x101e21a877882af)))) (q (q (q (w 0x1de2207c4370ef1 0x52c3bc44198872 0x5260a487788297 0x1de20acc1590ef1) (w 0x128c3bc415582aa 0x107e24c8778883b 0x1de2210c49d0ef1 0x12843bc442d893e)) (q (w 0x10ce2408452885f 0x11fa21ac48108f9 0x12041cf44378902 0x10e6240861a873f) (w 0x57221dc48108a1 0x12041ff415d8902 0xf61c7803c87ff 0x1cc21bdc50706f5))) (q (q (w 0xa3c067438f8c06 0x9d613a894a819f 0x3ba01fc28f007d 0x149c0c740ef89da) (w 0x20b413e85a0831f 0x4540ac843f809a 0x174a220c41f083a 0x19c20f44438762)) (q (w 0xa2419f44458842 0x8040e6881c867f 0xe441e9841e888f 0x112e1e9841c8893) (w 0x113614483f30681 0x19d2209c4130b55 0x12c12d43338666 0x96e008876e8097)))))) (q (q (q (q (q (w 0x1072227c159111d 0x5a40d444518722 0x116e203835688a7 0x1b2a08cc11900f1) (w 0xcfa22ec30b0d6e 0xb1a19fc2130742 0x95417c42c78446 0x8c40c8425582b2)) (q (w 0x119656f85aa8323 0x119e1d184070f0d 0xeec0ac814b087d 0x1074448831a887f) (w 0xfcc144843f089a 0x10fa1f9c39703fa 0x104421b444d872e 0x52c0ac804c88d3))) (q (q (w 0x84c144889288d7 0x11c6144850c88df 0xbd417b814b0485 0x223c0ac810088e7) (w 0xbdc087824288eb 0xf441ab447785ea 0xbb417443d1881e 0xb1e1fb82c685d3)) (q (w 0x20b2176c7f904fd 0x43e33a89bd021e 0x24aa23ec1a11015 0x14cc2e6447f8776) (w 0xa0c15b88348903 0x614002448784fe 0x161328263011e 0xbd20c2c5fd1111)))) (q (q (q (w 0x40423a814b0486 0xe5c2cc42638726 0xe2c1cb841c84cb 0x12261cc841c88eb) (w 0x122e0aa8399085d 0x132246c3990099 0x10d20a4c1550292 0x1f8c3b844918812)) (q (w 0x125627184ba8927 0xc5a0aac15501a1 0x125e29589b90fde 0x552053c0a705b9) (w 0x9a410d804d004a 0x126619481f282ab 0x17213bc37904ed 0x1dba02ec76502de))) (q (q (w 0xcc3b7400b8016 0x1e4a0b7c0ed0eb6 0x9aa055c2430156 0x90c15e80ab0382) (w 0x45c20a40ab8eca 0x1d94055800a822f 0x1e0a005c0ed0eb6 0x20e455e40ab84c6)) (q (w 0x23fc3c281c180ea 0x1e12131c16f157e 0x10561d2826b8b72 0x5bc48880ed1199) (w 0x5bc3b282bf0dd2 0x444179449b808e 0x98c0cf8911009a 0x5bc3b282bf0016))))) (q (q (q (q (w 0xacc374400b8936 0x1e1455e876502de 0x13343b8400b8016 0xc0c3b983ff068e) (w 0x5f43be81c3038a 0x2c0e587750306 0x1d94131805d01da 0x2ac20a81008017)) (q (w 0x98c0cf800b08d6 0xcb2005c76502de 0x124202ec3c113b2 0x7442d540ab8242) (w 0x4061e6836481db 0x20b2088c3fd02a9 0xd2417a41218296 0xbdc09082f482ab))) (q (q (w 0x39c1a541218776 0x16ec2de86ca81cf 0x23842ef841c82df 0x70e08d8468833f) (w 0x24c34484630219 0x43624588128127 0x11d20e2c38b08cd 0x98e30983b1089a)) (q (w 0x1232182c5bd0609 0x11ac210841d07f2 0x104408d84348693 0xd961e983be8237) (w 0x205a1d8c3930885 0xabc04943bf802a 0x28242a940938256 0x1daa095c1d10ba2)))) (q (q (q (w 0x1cdc45744118016 0x11361f6875a882b 0x1262233c2351049 0x1b340d28adf053e) (w 0xe7e52c839e853f 0xbda234c3ef0f79 0xeca245c1570726 0x4342f543b387b6)) (q (w 0x27ac3d98040821b 0x10ac09c87d48083 0x12661158106891b 0x22b224dc24b0ecd) (w 0x5242174187830e 0x11862308a88893b 0x14bc0af87cd0b99 0x127e366800882bf))) (q (q (w 0x29a2250c3df0c79 0x1e0403484a38d9a 0x60c26f877d09de 0xba43b744a5831a) (w 0x21f414887e885d3 0xf8c3b78783027e 0x17c4503860d0c0a 0x129e3ad87810bae)) (q (w 0xf8c09f89a506b5 0xd941ab435b812e 0xd6c1fb838b03f2 0xa5c17480030ee6) (w 0x129c2f485e70562 0x1dd4252875b012e 0x16a436681eb0512 0x1dc403481db05be))))))) (q (q (q (q (q (q (w 0x1df427784f10f02 0x6c40d984df0306 0xac60c68223036a 0x25c0da81b30189) (w 0x1e042798a2707c6 0xac4259818d06ce 0xc741f183c90306 0x137c11181cd03ce)) (q (w 0x1e042798a27012e 0xac4259818d06ce 0xdd41ab40c58306 0x111c1c581c50692) (w 0x12843b942e9874a 0x6cc04b80c505d2 0x9040f3831d036a 0x88c0e681e904ba))) (q (q (w 0x289c3b8876f09be 0x6341b3878109e6 0x3160c182b10966 0xba621783f90049) (w 0xac406287ed0eb5 0x17341308976818b 0x1061ed84230082 0x1d7c01780fd0ed9)) (q (w 0x1b40fa82990246 0x1ac433982e705de 0xa8c0f88356805f 0x88c0e681e90482) (w 0x31416c843909be 0xd9c3c084f30ee2 0x3f60c1818d0562 0x10f43b3828d0ebd)))) (q (q (q (w 0xb6c2e987e706ae 0x16aa0f8cad10f06 0x3c1da42618816 0x1894354868d03ea) (w 0x121404e838505de 0xf141e485890906 0xbc37086eb0e6a 0x173c28e854f0ece)) (q (w 0x155c16d835704c2 0x2a540f8893f0ee6 0x7a412080fd06be 0x13cc51381b30362) (w 0x7340f3831d0966 0x1e04301822309be 0x60c0c682b106ce 0x3fc020402f818a))) (q (q (w 0x180c1af8773063a 0x1e042798a2703ce 0x3f40f884b306ce 0x7340f48241018a) (w 0x137c15882230306 0x27f43af4041831a 0x1040178782813b 0x5241fe8420805f)) (q (w 0x103c3b980030eb6 0xb6c1ab81c507ee 0x43407d404191b6 0xc3ad83fd07ee) (w 0xe34174834a81fb 0x3fe1fe81490622 0x1d6c07f80fd06ad 0x104c14040fd8006))))) (q (q (q (q (w 0x3f42f085bf0eda 0x1dc401780410f06 0x3141b3878109e6 0x7340f4824104ba) (w 0x63411181830562 0xdd419340ff89be 0xd5c188838d11c2 0xff407e85df01fe)) (q (w 0x1e0c001875b0292 0x13cc3b8802f0082 0x90412e83670f02 0x88c0c181cd03d2) (w 0x314158818d09be 0xd2c066819e8083 0xc4c1ab836d06ea 0x1dcc1c581c5088e))) (q (q (w 0x13cc3b8802f0082 0xd9c0f482410f02 0x6b411182b1039a 0xbe26f818d0306) (w 0xd4c0c8839712d1 0x1fb42004041839a 0xdbc216841d07f6 0x168c416843f064e)) (q (w 0xd5c22b83bb0722 0x1e041dd89f90082 0x734008876f09be 0x1e1447a8a868083) (w 0xf7c04b8926818b 0x12cc513807f0eb6 0x1f0c19382fd0306 0x10427980c509be)))) (q (q (q (w 0x6cc0c6835f0ee6 0x1060178785036a 0x171414b893d0ed9 0x17543ad843b03fe) (w 0x1dc415187ed0f86 0x6cc0c184f3144e 0x12cc020802f0f0a 0x1063c188f5031a)) (q (w 0x1e0c0208a0f0f01 0xbc3c280110ede 0xd7c01787850b72 0x1f0c3618abc8083) (w 0x103c2e940c58f0a 0x5fc06240cd8726 0x1d7a020c041005e 0x1b0c24340c582a2))) (q (q (w 0x7ac2198887049a 0xe0c14483f30d9a 0x7ac2c980da81fb 0x1f6418e875b0ba2) (w 0x1dbc22f843314e6 0x59a07fc3af0022 0x1dd407f8397087e 0x1dbc07483af01fa)) (q (w 0x255c54340fd8022 0x6340c180fd0ee6 0x1dc4277878109be 0x794020877d09e2) (w 0x2a1a07ec02f0f0a 0x13bc3c080ff8c26 0x443b780410efa 0x121a086c02f0f0a)))))) (q (q (q (q (q (w 0x268c0f686c30392 0x16e43c185d10a3a 0x43407e86eb0ce6 0x1df427787810362) (w 0x1dbc07481e50082 0x3f601787850022 0x17444d1813d113d 0x3f414987830c26)) (q (w 0xbc3c280110ede 0x1043be84ef0f02 0xbc3c28abd03ca 0x1e0c30989fa81fb) (w 0x1dbc07e875f04d6 0x1e0401787850022 0x3f6020877d09de 0x54613585d30f05))) (q (q (w 0x54400880ff0edd 0x1df4277878101fa 0x3f601787850082 0x1e12042c0850eb5) (w 0x70c1844151957a 0x5fe1d482810f92 0xd5c07181f70505 0xe6c0a785a301c7)) (q (w 0x1dbc186824b0ff2 0x195a0a7c7670022 0xf8c04b80c712c2 0x5fc091877508be) (w 0x92c12f814f05f2 0x443b781730eb6 0x38a0a7c7670f0a 0x53c1cb85a30a96)))) (q (q (q (w 0x443b7830d0496 0x1d9c50187670f0a 0x6cc26f818d157a 0x3f42788771036a) (w 0x13bc3c0802f0f0a 0xbe08680410efa 0xb4c47c88d5066d 0x7cc23881e88083)) (q (w 0x744109853b0a26 0x117c231864a81c7 0x13a42ae8381070a 0x1ae4230887281fb) (w 0x62c2e0857f0992 0x170c07e86c10bba 0x17dc37187ad0e9a 0x15741c0838506fa))) (q (q (w 0xe5c24e40fd89d2 0x169403c8774821b 0x53e44e876680f3 0x174c1d5865507a1) (w 0x8bc4ad41738756 0x62e23f876682ff 0x1d9a0cfc07301a1 0x87c0fd41b183ae)) (q (w 0x27840aa880c8367 0x9243b341b58566 0x7160f281e28387 0x6020ebc1e504ad) (w 0x7942a9418183ca 0x7c60fb876683c7 0x221a0f9c1e50aa9 0x8fc3b341f783ca))))) (q (q (q (q (w 0x8fe0f2825883f7 0x1d9a124c1e513b9 0x79405f424b8d92 0x9360f287a2817f) (w 0x1d9a031c1e500c5 0x79409e425793da 0x32e0f280ca827b 0x1d9a025c1e50095)) (q (w 0x42c3b3425986d2 0x4ee0f2813a8217 0x192095c1e50255 0x24b43b3406583ca) (w 0x25417f822883cb 0x9e11c8026812b 0x4cc18c892f1285 0x296052891e8453))) (q (q (w 0x512011c2790045 0x19fa027c04f138a 0x39c035426b89d6 0xbdc0a380da80d7) (w 0x39c0b080da81cf 0x39e4a687d881b7 0x51e3fc815902cd 0x30a0b0c18d0931)) (q (w 0x42423640918122 0x59e15983248213 0x1f3a14cc21f0291 0x44442142b18bee) (w 0x1f0a088c0a710a2 0xb4e0e6846500ee 0x472022c0450e4d 0xa3c240411d8742)))) (q (q (q (w 0xeec0a3812085b3 0xeec23581e4828f 0x616279818483cb 0x190420d80d503a9) (w 0x144435a845d0d0a 0x1c64185820902ca 0x12e402b817f03da 0x14ac1c789010192)) (q (w 0x19a4146800309de 0x19f4354870b0d1a 0x1b435686530d56 0x356117827b0c06) (w 0x612104c38102bd 0x1d7a0c2c22f0a5e 0x67c08142e78796 0x5160a2804c8207))) (q (q (w 0x32e12c80cb0ce9 0xd020cfc2c70f09 0xc7c1a742c7958a 0xeec12d8a0685d3) (w 0xa5c08042ff8b02 0x1192080c25b0f0a 0x10f43af430d8746 0x1e0427987708627)) (q (w 0x1dc4278877c8633 0x1df2193c35f064b 0x2a1a1a0c4e506be 0x8a2131c78504c6) (w 0x8a621585f304f2 0x8a41a4c0870eb5 0x1dac03c80890ebe 0x184c4ab407995be))))))))) (q (q (q (q (q (q (q (q (w 0x98c03c87830113 0xd7c3be84ef0f02 0xc9c3c284df0682 0x1dba03cc2dd0ede) (w 0x16aa114c2dd0112 0x73422388f50746 0x8a43c084ef0efa 0x1e1203cc079064e)) (q (w 0x1e603c8229950e 0x98e3c084ef0ef9 0x48203cc34100f1 0xc9e1dd8675089e) (w 0x1dbc1a0ca0f150d 0x1e14274878105ba 0x1dbc1a08784869f 0x2b7c547434185ba))) (q (q (w 0xd6e3e1834f039a 0xcd214ec29d0011 0x5e40d343358512 0x289c171821d035a) (w 0x73419784b30eea 0x7fc44c876c843b 0x1e142e883930b8a 0x144c28c822906cb)) (q (w 0xd9e3ad876b0af6 0x8a41b2878f1579 0x1dac3c283670432 0x1a7415542198eb6) (w 0xbb41e4876d0dd6 0x2af2114c1eb063a 0x25fa155c78504fe 0x854176c1eb063a)))) (q (q (q (w 0xf7c13c81ad0556 0x8a2155c76b012e 0x124155821b042e 0x25c1ef82790f0a) (w 0xbb210bc75b0ed6 0x6b40038217034e 0x1dac04b83df04f2 0x8643b987c30eb6)) (q (w 0x1dac3ad8279043a 0xbc1a087ed0ede 0x137c1a7835b0ed6 0xc6210bc07905ba) (w 0x174a10bc2170682 0x184c32a86130f1a 0x108c3af82198f06 0x184c065421d884a))) (q (q (w 0xa1a065c7830432 0x1d5c3af8133014a 0xdcc10e85f3034a 0x1dcc19380cb0566) (w 0x26c004421d8ede 0x10242ea8a868453 0xc24141843703e2 0x240c0807300ea)) (q (w 0xad40d383830b52 0x1dd44618229056e 0x1dac05c81470176 0xbc3b7875f0f0a) (w 0x54410e876b04f2 0x1df427284ef0f02 0xb7403c8217064a 0x5460d684df0f0a))))) (q (q (q (q (w 0x1e040a885b90431 0x1dbc10b877d09de 0x2140a8c78505ba 0x11bc448843a810b) (w 0xcbc3ba84930512 0x117c212894e8303 0x9f410d81ea83e3 0x164c19581ea8433)) (q (w 0xbd210eca5f05f6 0x174210cc2470432 0x7c418e8219043a 0x5cc2e98181152a) (w 0x1dcc26f87830196 0x5443ad85b90ebe 0x1df427284ef0f02 0x85c19282dd0ede))) (q (q (w 0x21403c81ad0f0a 0x2162df878280f3 0x13bc3c080ff00f1 0xb7410b876f0efa) (w 0x1fb413140798f0a 0x1b340b480688197 0x29a403c80cb09be 0xe2402980f480d3)) (q (w 0x1b6c33686ff091e 0x1ae436983b70dc2 0x16f406e85bb001a 0x4e430082930846) (w 0xd5a006c4230ffa 0x13940344053829e 0x180c077806c80f3 0xe7c2cc40cb8456)))) (q (q (q (w 0x3ac354896a81df 0xeec12a40f58456 0x53e1ea878481ff 0x299a0a8c3cd0f09) (w 0x9ba0c0c51d0a66 0x1e120aac26d02aa 0xf4c1ab41f187ee 0x1ee03d80b6842f)) (q (w 0x1dba05bc53f1519 0x1f9423e401b8036 0x6460cb81908453 0x432123c5ff1439) (w 0x13bc0bf410d87fa 0x38e29f80e282ff 0x125a12ac2910919 0x17fc013428789c2))) (q (q (w 0x13e129804e804f 0x1e12129c3f10f81 0x16bc3c242ab8b62 0x88e1118784856b) (w 0x1e1216ec6090f09 0x18343c242ed8c0a 0xb2616487848633 0x1e12192c5e50f09)) (q (w 0x76c3c2432b8bc2 0xd062b6878483b7 0x1e121a7c5730f09 0xafc3c2435b8bc6) (w 0xae615c8784857f 0x1e1212ec25d0f09 0x11e43c2436588f6 0xb46168878486cf)))))) (q (q (q (q (q (w 0x1e12167c2cf0f09 0xb0c3c242c18582 0xb3616687848587 0x1e12165c2cb0f09) (w 0xe943c242418482 0xdb61fc878486d3 0x1e121c1c5ed0f09 0x17ac3c243858bd2)) (q (w 0xe3e2f387848713 0x7621c8c5ef0f09 0x175c21b41d98bae 0xb5e2eb82d6873f) (w 0x1d7a06fc0df0ebd 0x5343af40e181c2 0x3de07b875e829b 0x1d7a0a1c1430ebd))) (q (q (w 0xf1c3af43a38832 0x39607480e4874b 0x56a045c0e90115 0x3a421d415b81d2) (w 0x3a6074815c8757 0x5a085c1630215 0x25643964017848a 0xe3c0d9838882bb)) (q (w 0x16ac03e828082c7 0x91608f839e8367 0x220a1dac2c90721 0xb241c243c587ca) (w 0xc7c1f28338878f 0x9960fe82648673 0xad40a78253079d 0x2822129c3a107de)))) (q (q (q (w 0x184c32a83570c26 0x9640c088528793 0x10940b986130efa 0x2721e5c1730ee6) (w 0x184c19b83cb0c26 0xb5a04ec7710792 0xbd40898229027a 0x174412882fb005a)) (q (w 0x1d9400582590ba6 0x3ba016c09d0c26 0x150c0cb82db0462 0x4da020c1730082) (w 0xb200ec01d045a 0x91419f402d8112 0x223c0aa409d823a 0x17c16b82f881df))) (q (q (w 0xc6c1a2802b008e 0x714141859306a2 0x6641aa86cd04fa 0xb1c2e9840d03ce) (w 0x7f42e881eb0b22 0xb430987a90112 0xc541ff402b8792 0x10240b9802b0666)) (q (w 0xb1c0f386cd0ba6 0x7f42e881eb0b22 0xb430987a90112 0xc6c0a2402b8792) (w 0xffc18480b3015a 0xb1c01581a306f6 0x7ac13e85930b22 0xb43d481fd02e6))))) (q (q (q (q (w 0x102c2e883510112 0xf2430985d30812 0x94430982f48057 0x17c08982fa80bf) (w 0x13202fc2510c26 0x1ea40d0805f009e 0xac3098089005a 0x17e36685aa809f)) (q (w 0x184c0fe8219034d 0xe6c07740ad805a 0xccc3d483ff058e 0xbd2059c1730c26) (w 0xc240588269105a 0x13c02f80ad0166 0x174c20584090056 0x22401681fd0c26))) (q (q (w 0x1fec026402b8792 0x872027c39b0b2e 0xffc52f82fb04a2 0x174410c804f058e) (w 0x5cc015821315be 0xb430987a903fa 0x2a544a7402b8112 0x1dcc3ba804f88be)) (q (w 0xa2418e808902e6 0x174c20b802d0056 0x934045402b8c26 0x17e08f8116805b) (w 0x22e2a383950b3d 0x174c2e884091341 0xb04416804d0116 0x76c1c2838f0586)))) (q (q (q (w 0xae309802b0446 0xbea045c0c505f5 0x11c41b406780ce 0x1dd41ef875a808f) (w 0x2c60b98a86815b 0x2ce1cb81fd0695 0x9e43b783270ed5 0x3be3ad876504f6)) (q (w 0x3ea08bc3330ed5 0x5cc3c182ff01b6 0x47e0438454823b 0x47a08ec11d01dd) (w 0x28c004411f86ea 0x102c031819f147a 0x29e2004c2ab02e6 0x2a7c5528009023e))) (q (q (w 0x5cc17f811d04b6 0xaac1c7406381de 0x18c0d6800a8147 0x28e0a880a281df) (w 0x4760a8819f06ad 0x18a00dc01b0eb5 0xb04026411f94fa 0xc0c03141378586)) (q (w 0xeec128808b08aa 0x5cc1aa811f0036 0x6e077806306ea 0x22e0be81f3136d) (w 0x5cc1ba80630036 0x144c0b9808a8037 0x22e235818a80c7 0x87c1a7812104b5))))))) (q (q (q (q (q (q (w 0x1d6c001876e81df 0xd5c2038773023f 0x144c1ba80ef0116 0x2408f408b954a) (w 0x6b4203877304b6 0x163c19380098016 0x22c1ba851306ae 0x1e0c0a380fa8117)) (q (w 0xdac38b40ef82e6 0x1d944c1818d099e 0xfd43ba831f00c6 0x434217877107b2) (w 0x47c1a781db0292 0x22c3b580ef04b6 0x102420383a30ee6 0x163c2ab878306ae))) (q (q (w 0x144c0b983750b22 0x22e0b9812880c7 0x1dc40be89330ec9 0x4342808aba8243) (w 0xad43ba8121072e 0xe0c1c7876b052e 0x1dbc20480630012 0x67c2038773023e)) (q (w 0xdd40f980ef04b6 0x2617f835502e6 0x240778aa5023d 0x27fa004c4070ee6) (w 0x5cc3c180fb0572 0x2c4004837506ae 0xc6c1de80ec80c7 0xf0c0eb80610166)))) (q (q (q (w 0x16841c781e9041e 0x3b61cb81fd0446 0x3b2090c2ab078d 0xdb400b87651296) (w 0x1a9400d851d071e 0x1dbc4fc877d0a2a 0x22c090876b00c6 0x241ab85130162)) (q (w 0x3b61cb82ff06ea 0xb3413a80170ec9 0x5c0b08764828b 0x88c0a2838306da) (w 0x6c28e839701da 0x1df435281730f06 0x1dac031876f13f2 0x144c058808b0242))) (q (q (w 0xbfc1ba800906ae 0x24418284b4802f 0x26940c986570e12 0x1d6c1f280919302) (w 0x138c21780870246 0x1d6c098809081db 0xb9c07683d90772 0xf744a4409189c6)) (q (w 0xe7404887730602 0xb34165835b009a 0x138c3ba827f052e 0x147420b8223056a) (w 0x1df428b850f0036 0x1e0c031876f13f2 0x22c090876b02e6 0x241ab85130162))))) (q (q (q (q (w 0x5c3b882ff06ea 0x3b653c811e8123 0x282091c77308aa 0x21c3ad813107ca) (w 0x53c3ba812305ce 0x1dc4048838f08b2 0x22c090876b002e 0x144c05880630ede)) (q (w 0x5cc17f800906ae 0x11a2004c01b06ea 0xe3a00bc14f056a 0x18e0a7801b856a) (w 0x22e15582cf0709 0x9fa048c0df0501 0xc641c240a18362 0x18c19440b183b6))) (q (q (w 0x76c1c2412383ba 0x1df42768770828b 0x255c3c041478f02 0x62e0a7838882c3) (w 0x2c20c9c2a90515 0x9620ccc223026e 0xb2c050419f85da 0x2fe05f826c8143)) (q (w 0xeaa0d0c3810829 0x5644a941a380ca 0xafc15581548363 0xe1415a811a838b) (w 0x5c411141d78706 0x5c61c1827f0712 0x1a0c3198909077d 0x36641680d883bb)))) (q (q (q (w 0x17420f3c61304b1 0xe2209ec5d3027a 0xae41c241eb8572 0x7ee1b681fa841f) (w 0xbda10cc2b904fd 0x3141b4821d8572 0x9940048440818b 0x132004c39703fa)) (q (w 0x9b2114c21f059a 0x2374221422d8592 0x916001875a8463 0xd32134c2cf0705) (w 0x211208fca79023e 0xe2213ac76f154a 0x53c03184210532 0x42c029427d91ba))) (q (q (w 0x42e1a0806280a7 0x17c210844502b5 0x11240858357080e 0x53c12983a107de) (w 0x7e4082837680bf 0x16c029834106ae 0xe5c08a815b03e2 0xc044a4405b88ea)) (q (w 0xd3c13441058a66 0x2fc142410b821a 0x2fe15581210592 0x6e4064874f10d5) (w 0x19ec39686730e1a 0x4d4093874b0e8a 0x17fc013808101d6 0x8ac218829109de)))))) (q (q (q (q (q (w 0xf74082410d8a66 0x9941b881f2820b 0x76c0fe80b305be 0xaac11640b38446) (w 0x6342df876b0eda 0x4143b883fd0166 0x6e40df81830026 0x10c42e480eb0cf6)) (q (w 0x1df208ac77d154a 0x14cc1ae407980f2 0x1daa093c431154a 0x1dc408880b3031a) (w 0xfd40c18013024e 0x19ec3ba81b9037e 0x1e0403c80eb022a 0x1df4552822b021a))) (q (q (w 0x1dcc3b7811f0b92 0x5241bc842e8167 0xe242ab821f0b0e 0xad40a783f500c6) (w 0x1c3439780590eea 0x286a02cc52b0e9e 0x1c640fa862b006a 0x8ac358867305ca)) (q (w 0x1c4c5154115851a 0x15c0df8189022a 0x456295822b0006 0x45433d870b1455) (w 0x88c2958385052e 0xe340f14115926a 0x5241e885cf083a 0x24d408a825d0482)))) (q (q (q (w 0x1e0402c877107fa 0x4563be822b02e6 0x16ac53481bd0d99 0x1341d6839900d6) (w 0x22c0f88149004a 0x93415583fd071e 0xf44244406b954a 0x9741208149009a)) (q (w 0x9dc163408b87fa 0x1c40de81cb0e1a 0x29c03585570116 0x5cc3c0852b0456) (w 0x1ae1fe8aa50efa 0x1dc403581150ed5 0x8ac0b9878100b2 0x902045c77d154a))) (q (q (w 0x18c3b583d1126a 0x22c15a811104fa 0x98c02c877107fa 0x8ac0b98781047e) (w 0x1dbc08f8aa50f06 0x22e059877d0ee6 0x1e04552810d0f05 0x47c04588dd02a2)) (q (w 0x22e3be87730ede 0x8141c386930ad1 0x324291874f00e2 0x19cc386871903da) (w 0xc5c16c874b0e8a 0x3ac2ff815f0e5a 0x13bc146822b0862 0x44403540b38a56))))) (q (q (q (q (w 0x1e0c46e80590ee2 0x1604277823f0166 0x8ac54e87730efa 0x1dbc08f808b154a) (w 0x2a7409080fa80d7 0xd0a059c1730f06 0x940e5845106de 0xd3c0ed83570292)) (q (w 0x42c0f880b30682 0x4143b883fd072e 0x10c45528a9d0eea 0x2a2012c1730f06) (w 0xfd408888a30336 0x281c03c8025029e 0x2a74053806b0f02 0x1dbc08f877d0116))) (q (q (w 0x1dcc001875b0ee6 0x1ae04380258ede 0x91a03cc2a50f05 0x13bc293875b11ce) (w 0x29e11e80248117 0x17c080886f0ee9 0x8ac299883d0f02 0x1d6c0988291014e)) (q (w 0x1ac3be80250116 0x2702053c11f0ede 0x17c059c1db053e 0x1ac0128a070f02) (w 0xdb42174101823e 0x9cc04188cd0076 0x1dc40c1838b072e 0x1e04503826b0996)))) (q (q (q (w 0x2ba01dc7750556 0x20e00f83e511b2 0x16e0f8821700b5 0x1a0c04187710712) (w 0xd0401d871d0c66 0x1d6c09883850aae 0x1e0402f87750556 0x7c40514083940e)) (q (w 0xb44026839d00a6 0x116c20f4053859e 0x1dc41c580a38892 0x155c1a0832504d6) (w 0x1a9c1ce87ad00a6 0xb4416782e5009a 0x1d6c0988083052e 0x281c3c0805f0eea))) (q (q (w 0xaac02983848107 0x31c04a833a80a7 0x7c1f2831f0672 0xe5c02d80a2812b) (w 0x19bc04a405b8716 0x8dc38e871b0c66 0x1dc4041826b044e 0x155c1a0805b09ca)) (q (w 0x17c3ba810100a6 0x943be876b0f02 0x1dbc035875b0262 0x1daa029ca07023e) (w 0x29c3c0805f0166 0x1df4035808b140e 0x16e012811f0ede 0xa5c1c285570075)))))))) (q (q (q (q (q (q (w 0x1c4c3d686b105ca 0x16c2728a810e12 0x1e0402f876b0556 0x281c05380530456) (w 0x1ac045875b0262 0x1dbc14880250efa 0x1dbc0358845023e 0x9411887828077)) (q (w 0xe22012c7650076 0x53c15a80630452 0x14e12287728077 0x1d6a02dca7d0049) (w 0x940d680338066 0x40a012c05b0ede 0x76c004405b80c2 0x9e41ac40098f02))) (q (q (w 0x1ae15c80fa80bf 0x943c180c501f5 0x55c10e80fa8107 0x22e01283690eb6) (w 0x79417c81fb02e1 0xda415c80a108d6 0x2563c1802501f6 0x23943ba86e50fb1)) (q (w 0x5c42778459029e 0xbc25b40a18f02 0x1b7434b879b04ce 0x2b44d3809712b2) (w 0x28407f803b0eea 0x9e42df876d0572 0x1dcc05c843106d2 0x6d407d402f8a66)))) (q (q (q (w 0xbc01dc76b0556 0x1d943c1808b012a 0x20c01283690efa 0x94c06b8420805f) (w 0x9040314083829e 0x20c1e9840706ae 0x94c3ba408387de 0xba045c08d012e)) (q (w 0x197c1e240a18692 0x28e00f82790d02 0x29e0ed820f01f5 0x28c4fb822f0f02) (w 0x9e43be8771003e 0x97c04187750446 0x1c3a051c02506d2 0x3ac34b40ad852e))) (q (q (w 0x112a056c279015a 0x11ac02683570732 0x974120836d03e2 0x88c1b483850712) (w 0x1dd427780ad0716 0x241b4825f0106 0xda43be80a30716 0x2d43844009804a)) (q (w 0x22c0048a81031a 0xec3be876504f2 0xbc3c180950142 0x6c2004c02506d2) (w 0x9409b800906d2 0x90c1b482f5005f 0x26004802506da 0x20a201dc1b1026d))))) (q (q (q (q (w 0x13617b82f50296 0xda4004802f0706 0xad40c54009804a 0x174450481e2805f) (w 0x39400381f68107 0x282428981e2800f 0x100c2e9408b8ba2 0xda417b804d0706)) (q (w 0x2494068875a809b 0xe3c03d84590786 0x18c2e989350446 0x164531407b86d2) (w 0x1ec13c875b00b6 0x1e043b5877504c6 0xafc14b877d0eca 0x88422187730586))) (q (q (w 0x28240f1851500c2 0x70c04580630ba2 0x13409b815905f6 0x941b4800902e6) (w 0x6c409b804c80b3 0x94004805906d2 0x81c0d781f48013 0xdf402b81bf0ce6)) (q (w 0x57c33d874b025a 0x3d416c802704aa 0x13bc147842301d6 0x8e430188cb0a56) (w 0x1d943b787730f06 0x25aa012c77d0012 0x76c3588385052e 0xb6441e874b0446)))) (q (q (q (w 0x1dac465822b0a66 0x1e043b984230c02 0x1dbc01287650f06 0x1dbc281877d0012) (w 0x72413f876c804b 0x19cc4b581ed052e 0xa3c2df874b0d62 0x232c115853305b2)) (q (w 0x1dcc00487830846 0x1dbc2f887650efa 0x963b78503004a 0xecc0db8307035d) (w 0x214413687750306 0x7d40f682970406 0x19cc34186db12d6 0x1d2c3a2812d0d62))) (q (q (w 0xb643ad82551422 0x108c3008533051e 0x1df43c188cb0456 0x1dbc15587730012) (w 0x9e012800b004a 0x155c0ed817f0f01 0xa14428811a809b 0x3ec15582c9076a)) (q (w 0x1d2c33981ed0392 0x23bc026828f0456 0x194c29987450e1a 0x180421182d90e8e) (w 0x1dcc3ad877d0012 0x9c012876f04ea 0x21c012800b0f06 0x8f43b940258eb6)))))) (q (q (q (q (q (w 0x3c18540278006 0x5bc0fa80510d6e 0x1aa4213868d0e16 0xa3c067803f0faa) (w 0x1df4013822b0a66 0x180413d813f0006 0x1e0c012876f0012 0xd4c0e9400f8eca)) (q (w 0x961d683ab0b56 0xd5420581d30b55 0xbb43c04025804a 0x76c0fe8a36807f) (w 0x1461118144809b 0x1a1c35c85c703a9 0xd40b280210c6e 0x15c2c282050a22))) (q (q (w 0x1c640f681f50192 0x1a34385867d0ca6 0x1e7c35486ab0d5a 0x4e411582ef0196) (w 0x14ac2778603051a 0x17440d185d28043 0x102c1d640359412 0x5a40b688430b56)) (q (w 0x128c232405994d2 0x1942ea405b875a 0x1642c080a900b6 0x2a2c3ba40598556) (w 0xa5c1c8885108b2 0x155c358870305d6 0x1c414387130e22 0x1dcc54f82ab00b2)))) (q (q (q (w 0x180c14681390456 0x2b5c010875b049a 0x1dbc3be80091196 0x863ad8087001e) (w 0x76c02880ab071d 0x8ac0c0883c80b3 0x88c02c85d280b7 0xd9c170835680c3)) (q (w 0x234c3b8804d00c2 0xe3c14b82e50d52 0x16c11181db00a2 0x162026c22b0ed6) (w 0x961558009004a 0x139405440518ba6 0xb94355867d0372 0x214442182970306))) (q (q (w 0x1094026824d00a2 0x1df411587730f02 0x2b5c14680090272 0xfc3ad876f1196) (w 0xfc0b0800f0042 0x29a2026c00f0042 0xeda028c1db053e 0x23bc02cc7110c62)) (q (w 0x942e7851d00a2 0x10943be877507b6 0x114c05440258012 0x944288843059e) (w 0x2b5c3b98781153e 0x3c026824d007e 0x21c010875b1196 0x9c3b740218eb6))))) (q (q (q (q (w 0xc1a640258042 0x1df401280d50ede 0x96010876f0012 0x1dcc012803f02c1) (w 0x84007876f0006 0xa241eb400f8eca 0x8611183a706ce 0x3a012c2b50ee9)) (q (w 0x3c0d6803314fa 0x1b743cd8494801f 0x3c3b7402790b2 0xb0c06c8136801f) (w 0x1ebc20485570706 0x17442e9851d1346 0xc6453e87650efa 0x16fc3c18117001e))) (q (q (w 0x1e0418c80db0eda 0x21c01a4033801e 0x160400482dd14f2 0x29e201fc00f0066) (w 0x26ec386874501ba 0xcc004803f0f06 0xc4c4d140338efa 0x1dc201fc5d10ba6)) (q (w 0xb040d58885004e 0x9443b982f5026e 0x714004877d0112 0x3c16e8a1902ea) (w 0x9c1388034804f 0xb7400487651432 0x9e449a4027801e 0xd601f87810ed6)))) (q (q (w 0x2ec2ab801b0ee9 0x102413c818d0f5e 0x14742e989a30ed6 0x1d6c01380350ba2) (w 0x3c16e81c50066 0x20f200dc77d0012 0x1e04117876b04f2 0x1df43ad80270036)) (w 0x7142e8851d0066 0xdc00f05ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,973114564916977526790189948932),(3,72241361272592638654390301),(4,15301853280),(5,1499176),(6,309514329519480526010256302109),(7,15302393982),(8,1040449),(10,84628054252205136379322373),(11,968391031161602144),(12,544757697216916351233681227817),(13,1139536058506862637),(14,129660873150806793201623057),(16,8080642288715654217830),(17,309514329482587028515377618969),(18,16576921686),(21,139104395731046),(22,8412670153101735731229),(23,1153039714858549344),(24,327708),(25,1026904836136558637),(27,792320315380849827262214037549),(29,9445602265482075816032),(30,9445818464106740031689),(31,140754468872220),(32,9445872508951535878246),(33,118210252169363),(34,38085258972482821205245968),(35,14832328849),(37,1080961228623568941),(39,64077754349469815714521158),(41,14228324417),(42,12544240887017079742541),(43,89464680070537568997154854),(44,196269000294485),(46,453135323713980694441245728841),(47,2292179710789637620600347480629273),(50,1080994217999425581),(51,1153036416525402257),(52,84119686791209),(53,106115690905725),(54,792320314347832159134009368605),(55,1067482317256614032),(60,8322416736),(62,117661972979867),(64,114852675792884723244965917),(65,9445872508402115837997),(66,2064443),(68,139104395894977),(69,9445872508402451382317),(72,104466155200540),(73,1072180900297924403201027858457),(76,14056981990751726837801),(77,12752216211),(78,65894390228326215200850017),(79,15237582592826782638121),(82,316951037030912844150304145433),(83,77380329338894153805701222),(88,9076883557890919481446),(91,1139541563380900010),(93,29319661111355401201491993),(94,913630881525942582308560486425),(95,9445575239485258448941),(102,139102919336032),(109,1153054008711536793),(110,14020088508101597437981),(111,102814740275228),(112,120409073868828),(113,76473302905780354835333222),(114,981871590588432413),(115,12581102844469347541017),(116,5940563244048148340765),(118,12885598236),(119,16174817376),(121,9076779986645838782627),(123,10805796892),(124,102815008776220),(125,1523837),(126,1022576860013924956295171547177),(131,309516143387694676285791215654),(132,12913288357382577635351),(135,1153054008711536823),(140,14430150758),(142,8892384597999451160672),(145,5192905996973802609869859230367840),(146,84628054252212832893640729),(148,2064570),(149,77380587588826834343346221),(151,84628054252205136177995793),(155,106115691053182),(157,1067459227109507117),(158,9445872482560706568237),(160,38690312209626245336768553),(161,106113677910044),(163,131956697792617),(166,106113677795356),(167,122609975935072),(168,141303418437728),(169,103367843486943064868970521),(170,1153056757490630839),(171,106113677860960),(174,202866070061141),(177,77380329334413100609159271),(179,869297544701960294),(184,9445813951708402245758),(187,1335340),(189,18777313062001057206856291759597944864),(191,111225898279995991528939561),(194,111225787599524400567001129),(195,108203546837467972772372515),(199,1927609367575437353),(200,9445818462457472614502),(201,47189459988046328076905912989814857744),(202,4612194980717128228937),(203,132506789388390),(204,1085473622733078630),(205,13423403111),(206,9076870068531105128550),(207,139104395182124),(208,21269940112270350741168082602632224793),(210,100616522457190),(212,783718705347706983),(217,9076816015442857935035),(221,89464311009555305910837273),(224,106115154206847),(226,140750441865342),(227,13208440776058034790470),(230,15369789542),(231,15237474508084322050083),(232,15772442726),(235,9445804926914612150369),(236,1080995313886421095),(237,132507191197798),(238,71946574860351725299702227024182771737),(239,129205569806511),(240,129205167022108),(241,8855504637150434525229),(243,139104395730988),(244,9076870068534930358374),(245,9445840973306367795326),(255,38386973832962032150175769),(256,128108474212454),(260,21270183513564994954152550458213113897),(262,128106594902118),(263,9445840982102460817534),(265,16577650790),(266,100067035119783),(268,106115422830718),(273,16576921702),(285,174243349399718713272202334999125107589137),(286,1744940),(288,131407411134566),(289,106114751733918),(292,1053948428227395629),(293,104466155331628),(294,125355601059885),(298,316950432973853912358889848861),(299,140754468823084),(300,140754468872236),(301,1572991),(304,135255098630363),(312,1744936),(324,118210990497894),(330,316946805938140662435688980505),(333,1031442525658071142),(334,1071984266945118310),(337,1139536613565079654),(339,140754468642860),(341,16577388670),(344,314470925859569901885890863145),(346,16577650814),(348,106115691405438),(349,532372554610990411323010080871),(351,106115691372670),(352,106115691307134),(353,106115691176062),(354,688168),(361,15369429094),(362,1744924),(363,7047494005754975993983),(366,141304224292990),(369,8781695138458540515430),(372,15237474524030059487254),(374,141304224686206),(388,8191322758109136601190),(390,1017933926604660838),(391,94019519832167),(396,141303418986622),(405,141303284752510),(406,963870936511217766),(410,609136625364841449492237844582),(414,15369691238),(419,70126110225840184923570312),(431,1876181),(432,130307900006554),(433,135255299866726),(434,122609976205438),(435,122610245099646),(436,141300197212256),(437,1878069769996509213),(441,869297544701984870),(447,103366736668787292517097497),(450,1153056760510529662),(452,1153056759436787838),(454,114912724066400),(455,1153056760510791806),(457,141304224292960),(459,132505178546272),(463,1004422574275289185),(466,139103052759068),(469,8154442781860312129565),(472,139102516682848),(479,5679292583396372769274654231887897),(488,139103926198368),(496,106390158108042179981795401),(510,119310501748832),(514,1196076),(519,139103053766752),(520,442408),(532,871548477452536439868466921501),(538,1004422578033639521),(550,83569393999945),(563,911162558709718157058575278097),(569,1153027620230996064),(571,1153027620231143593),(581,1139516821348753504),(584,1004424227301081185),(589,132504104607788),(591,15234908262),(593,15234965606),(607,128462867983860224796344405),(655,1603343596932366437),(788,224853215133712),(790,2892119),(791,3481897),(792,3514709),(793,3547417),(799,3350797),(803,220455168622608),(809,3481969),(820,3416349),(822,3547421),(825,3547437),(833,3547433),(856,3547457),(862,3252551),(869,217710416576588),(871,224307486343244),(877,3449173),(879,38690238400123704950882333),(883,316941969976562750889574768665),(887,360488),(902,3449189),(925,2596428233035879711148225352409113),(926,16624242828369326241873924),(929,61147063951932887628704169165414842398),(934,3383679),(969,1384594),(970,3911115109376611991556),(971,1876008),(972,3416405),(982,3383655),(987,871548477895258300936769216537),(993,1876114),(1005,3911115109377417396240),(1008,8818030112624548962345),(1010,132506788896870),(1012,1327132),(1014,1876121),(1040,13134568225872584286281),(1047,855784545655677080),(1055,11437445230550160171049),(1062,250093207523047756379608817689),(1066,1531279404549447753),(1067,1603343596731015213),(1069,360476),(1072,118209782268051),(1080,1531292599292985429),(1109,118210252169378),(1112,84628386437721898168295441),(1115,3763460089245669244944),(1118,100067236446375),(1123,1531277205324406809),(1124,38690312209628994250514480),(1125,360472),(1134,141304223744096),(1135,139103993372892),(1146,139104127590618),(1156,89464347826481709439066147),(1157,983013855540413912530955739154),(1159,1531279404348022809),(1165,135255098613907),(1175,2892057),(1176,10920936402533539455001),(1185,84628386433218299480481817),(1192,26598434314576969217523720),(1196,229254349127765),(1198,911162558709727160407928733737),(1201,7748194939520871458821082179813392),(1202,1067482317055287450),(1203,16510632098),(1218,1878069770600488985),(1222,1878051628054650948),(1230,871548477969045275582340005917),(1235,12544348967910376710169),(1244,1603343596999467109),(1245,1603350194404778085),(1247,693320777689975230534252699656),(1248,1745058),(1258,327704),(1260,4685981958111478079561),(1263,140754468823269),(1268,3800421132487614603289),(1284,17181941965),(1285,138554573095021),(1287,139104396026049),(1301,1603343596999450665),(1313,135255098581139),(1318,131950053400641),(1326,139103926198300),(1332,1327257),(1340,1253404),(1342,1384601),(1344,13134644787066249257001),(1347,2064511),(1354,116554742833239),(1356,792320315380849830560816013353),(1359,105565331456057),(1369,1876012),(1374,1523839),(1375,1196072),(1384,8389140541),(1390,792320314938127971692275015697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbd417d814d026d 0xd600d8084804f 0xd43b682b908ed 0xd600783190eca) (w 0xa043b587e103ad 0x16fc3b682b9021e 0xc643c18533006a 0x6c00780090efa)) (q (w 0x4dc0a182f6806b 0x9e013824f0486 0x3e412180f705e5 0x16fc3b682b90502) (w 0x26ea026c7650f06 0x1e0c06e87450e1a 0x1e0a026c781009a 0x6343ad8279020e))) (q (q (w 0x1e0411781c50ed6 0xcc00d8035009a 0x1463be8009001e 0x1daa02dc09901b9) (w 0xe4000890b105e 0x724187863f03de 0x9fc36786cb0502 0x1db42ac837d0572)) (q (w 0x16f40bf84670b1a 0x19cc341872f0b7e 0x16c11787130e1a 0x1e0c50587811502) (w 0x139402885f10eb6 0x1df401a804d035a 0x6c019800f0012 0x1dd414483468003)))) (q (q (q (w 0xf6400483af07b6 0x290c55f401b8052 0xe14161838f0922 0x88c00485d30116) (w 0x3c16e802b0256 0x19c0cc40298002 0x76c3f282510b42 0x3c3b280010632)) (q (w 0xd604887928067 0x3ea01cc19d0fd1 0x9c3c1832b006a 0x1dc410680390eca) (w 0x1e0c1388773032a 0x411180090efa 0x1e0400787650052 0x6c43840278066))) (q (q (w 0x1df40ca8771041a 0x3743a286db0002 0xa43c182c50012 0x9c01987810eca) (w 0xd62fe87828037 0xa4c16283e90dbd 0xd429587830eb6 0xcc3c080270036)) (q (w 0x6e01480090efa 0x3c3c1802b0f01 0xc6405340278002 0x9c0008223001e) (w 0x22f407140278f02 0xe3c16182c1086a 0x22c03281e3070a 0x88c00485d11412))))) (q (q (q (q (w 0x9c2c081ad0002 0x1e0c00781c50036 0xa616e87828003 0xeda000c00f0002) (w 0x18c453c875b07d2 0x6c3b98423031e 0x9c00480010efa 0x1dc413c81a08067)) (q (w 0xb5401940358eb6 0x1d143868a2a8067 0x24000803301ba 0x6c013877d0a56) (w 0x95c52e85d28003 0x9e20481628037 0x88c0e8824103d1 0xe600086ee8067))) (q (q (w 0x6340b180bb0049 0x234010402584f2 0x4cc4a180c30eea 0x1e64463402187d2) (w 0x1dc401280210cb2 0x1dcc2048279109a 0xd5c465801b0ed6 0x67c004877d054e)) (q (w 0x28242e98257038a 0xe400782dd0002 0x4465401b8f06 0xad41b383888043) (w 0x6c03582f4809b 0x43c083190936 0x442d4051801e 0x63c31888c680b7)))) (q (q (q (w 0x2704035824a80c3 0x1843b985bf0eda 0x8401c805100b6 0x1df4004800f0036) (w 0x262e280018002 0x1dbc30980db0eda 0x454380010022 0x124074400f8f02)) (q (w 0xbd409e811305ae 0x1d94005825105f6 0x443b78613007e 0x6b4016400b8f06) (w 0x224309803f0016 0x4008876f0f06 0x1e0400085b9001e 0x16e4000400b80f2))) (q (q (w 0xc2005c00b001f 0x215c3be401b89de 0x1cbc3a140218016 0x84389870d0126) (w 0x8bc295809f0b86 0x4005877d04f2 0x843848a2a8043 0x86005877d0a56)) (q (w 0x1fa40d283731579 0x29e43ad80210ed6 0x6c2fb80310282 0x2c00080110ede) (w 0xe942e9401b8efa 0x1dbc00d87830726 0x6e00780010022 0x1d34318805512c5)))))) (q (q (q (q (q (w 0x8d43848711052e 0x23244dc809b044a 0x14ac004876d0f26 0x2c2fb87650efa) (w 0x1d412440218002 0x5d44b3879303a2 0x1dd40108213157a 0x109409983e9014a)) (q (w 0x443b7800b0bee 0x2af2010c0010eca 0x841c98473027a 0x443b7877313aa) (w 0x43b287830036 0x392018c2710043 0xe9c13f8283056e 0x1fc53485ab02d6))) (q (q (w 0x15a01cc2130946 0x22c406180150e7a 0x9e44ac86590cf6 0xfe212813307d2) (w 0x1b7435d85c3097d 0x2a5402783b70646 0xfc3ad80390eea 0x443b784ef065e)) (q (w 0x23243b9801b084a 0x14ac000822f0bee 0x1db43be80310016 0x59c53440398012) (w 0x1db401c876b005a 0x14ac2fb88c90012 0x8bc3be81ad0036 0x443b7800b0062)))) (q (q (q (w 0x84416b402d8002 0x55c24582fb0096 0x160404540398726 0x11c1b0403f8016) (w 0x174c2e8808300de 0xb41c980090eda 0x1dbc3c1800b0b02 0x1df2004c0010022)) (q (w 0xec42fb80310282 0x443b787830012 0xdfa016c0010016 0xabc45b81dd0dd6) (w 0x4cc0ff823b055a 0x117c1f1809704f2 0x46404387750eb6 0x8bc00d832f0a56))) (q (q (w 0x17dc3be803109de 0x1dbc3c180090762 0xb4000800b0022 0xcb4186809c8037) (w 0x21c12689c1093e 0xec4016801b0ed6 0x1e0c01881ad0012 0x16e400080110ede)) (q (w 0x243c4ea40098002 0x1dcc41087110c62 0x2c29580090ee2 0xcc442a401b8efa) (w 0x71c00d822f0b0e 0x1c343d686310e5e 0x157441087090e22 0x16040a380010a56))))) (q (q (q (q (w 0x243b887730016 0x4f4245401b8efa 0x1d6a016c3930072 0x160412f802d00be) (w 0x6b4008876f0a56 0x243b880010562 0xb6005822f0efa 0x1dac126803f0539)) (q (w 0xac42868393005a 0x1e0c00d8021035a 0x1dbc00585810efa 0x243b880010022) (w 0x6e00085b90ee6 0x21c01a402184e2 0x14ac11785f70036 0x2c2c081470042))) (q (q (w 0xb6000877d0012 0x4cc3ba85b7137d 0x113402e8169003e 0x21c16a89c10eb6) (w 0x1cd4319802d0ed6 0x14ac2fb83810b1a 0x16040a380010efa 0x8bc00d80090ee2)) (q (w 0x1e0c1d8800b0042 0x6c00080110ede 0x1bbc004c0010b72 0x6e004823c8017) (w 0x4bc04f81250fb5 0xacc17880188043 0x95c1e885d28033 0x216a016c7830726)))) (q (q (q (w 0x3c01640318012 0x4008876f0012 0xd600488ca805b 0x17c42fb82590f01) (w 0xfe2e180008073 0x82023c3e900b1 0x1b5c37085290c66 0xfa400083b71456)) (q (w 0x147c13c802d084a 0xb2010c77d09de 0xfc0104047808e 0xd40188425008e) (w 0x863b5802d0016 0x8401fc1e70f01 0x4008876f0012 0x174a010c00f0f06))) (q (q (w 0xc241cf84090032 0x10c10d81a9057a 0x5dc03b807310c2 0x6b414a8771080a) (w 0x1dbc00787830016 0x2e400483af0022 0x43be80a50eea 0xb40188133084a)) (q (w 0x2401f8021006a 0x1e0c00080110ede 0x243c18039001e 0x6016800f0002) (w 0x6000801b0ee5 0xd7c00040098f2e 0x3e55980008017 0x2008c17d0001))))))) (q (q (q (q (q (q (w 0x131400040198622 0x862a680008037 0x2016c1790001 0x237c000403191ea) (w 0xe63e18000806b 0x201fc33d0001 0x65c000403d807a 0x12614d8000808f)) (q (w 0x2025c2010001 0xa8c000404f839a 0x1560c8800080a3 0x202bca0f0001) (w 0xd8c000405993be 0x1763f6800080b7 0x202fc2d30001 0x1040004061816e))) (q (q (w 0x841ab400185da 0xcd2010c5d5006a 0xd6109804f0096 0x122020c02d0fd1) (w 0xae410c81b3042a 0x3ec111800b009e 0x1260088a870f06 0x2c43c0815d0309)) (q (w 0xf9c11184230572 0x16fc3b6800b0ee6 0x2a1c00780490ee2 0x1263c180110eca) (w 0xd43ba83db0019 0x1d6c008878314f2 0x1243b780031196 0x36197800b0ee6)))) (q (q (q (w 0x137c02382090f01 0x18e00587730846 0x14744c682fd0035 0x29e403682550d52) (w 0x343b883e700c6 0x443b28a9f0456 0x1804568875b1196 0x108c024876f0006)) (q (w 0x2c3b9804f0f06 0xa0406f8038801b 0x7fc373876d052e 0xd43ba845f0b8a) (w 0x1e042fb800b0ee6 0x1743ad82790056 0x3400887650ed6 0x18b40a9401b84b6))) (q (q (w 0x105c01f877507c2 0xfa401587810baa 0x1dcc12d805d0eb6 0x4ea01ac7710016) (w 0x3c01a803101c2 0x1dc439d8abd04b6 0x1d6c3b282790036 0x1e042fb805d0022)) (q (w 0x2c3b9825b0056 0x297200dc00d0ed6 0xae16e85d300b2 0x34005877301da) (w 0x98401840358036 0x13c16e85d10ba6 0x102c1d5403f8446 0x18e48d80388093))))) (q (q (q (q (w 0x16c024804f0042 0x34028801b0446 0x1e02010c00b006a 0x1dc400083e702f6) (w 0x4e4146822b0042 0xfc3b78a9f001e 0xd421280110eca 0x2c3b9800d0036)) (q (w 0x76c0a881228003 0x472006c223009e 0x341cb803d00aa 0x360ed804702a2) (w 0x13c15c802f0365 0x6e1b482230016 0x17442e9840f0061 0xbe07082488043))) (q (q (w 0xd606680310ba1 0x96c543803d8726 0x6c094403f8002 0x18a00dc001007e) (w 0x11e01f8223009e 0x53c3ba80e7134d 0x6c076404988b2 0x1db2028c00b0ee6)) (q (w 0x16fc28d821b12ca 0x1f40088215034e 0xb8c01980f30b56 0x1e0c111804f0096) (w 0x11c1ab82410016 0xa840224033807e 0x2a6401b8add0b0a 0x2b443b28a9f09e6)))) (q (q (q (w 0x1d2c35882330a5e 0x232c04087470ca6 0x10c43c080030ed6 0x2934005877300a2) (w 0xfc006801b0ede 0xd5c28787830002 0x29f40198771008e 0x6c3b780030eb6)) (q (w 0x6fa019c00b0ee6 0x2a7c1a580690026 0x4400c838d0eca 0x8cc3ad804b07fa) (w 0x232c040874b0d06 0x14421887810006 0x1dbc526800b0ee6 0x401f800d0036))) (q (q (w 0x15a2009c0330f06 0xa8431487290b76 0x2a6401b8add0b0a 0x443b28a9f09e6) (w 0x1ac4119852f15a2 0x2043a386530e96 0x1e04001876b1196 0x2c3b980510862)) (q (w 0x3400d876f149a 0x1dc43c18001007e 0x237401040038026 0x17c000803f0006) (w 0xe1aa802e8003 0x191c190820b09a1 0x1bc437a86bd000a 0x4943db81090de6)))))) (q (q (q (q (q (w 0x1bf445880150186 0x16f434b87170cb2 0xf0419785b906d6 0xfa40c682790266) (w 0x1600080410ee6 0xa040268365000d 0xae40f5820f04fe 0x3c07d8007856a)) (q (w 0x1d9400285f10be6 0x2c008875b0ed6 0x10c01c40058082 0x1e0c00285b9057e) (w 0xc6405f80fa800b 0x374078878101a6 0x1dac00782930b72 0x1b6c33687450046))) (q (q (w 0x1dd409989a70dc2 0x2c3ad87730eca 0x14020842b0022 0x1e02002c05d0f06) (w 0x1daa006c00501de 0xae40e281710092 0x342c080fb06d2 0x2c54387730eb6)) (q (w 0x1e0c02e80050082 0x123c49783be800b 0x1eb407e809f030e 0x427481330bee) (w 0x7640f08060801b 0xc42ea8a5d03be 0x17143b6885b0006 0x1e52001c00100ae)))) (q (q (q (w 0x10a42c2808f0a42 0x540618909133a 0x195c33c86fb0e56 0x13a413c800d045e) (w 0x109400780110eca 0xfa43b580030266 0x17dc2ae800b0ee6 0x400280570f02)) (q (w 0x415d88aa8007 0xc0e08038801b 0x102401287648007 0x164018876b0022) (w 0xb742e885d3038a 0x15c3ad80030056 0x1401e8001000a 0x41aa80268007))) (q (q (w 0xe02e8002800b 0x1dc2009c9d90ee9 0x19ec49840158006 0x15c3c040198002) (w 0x1e0a00dc5b90f06 0x2f44ae4021807a 0x1d6c13c800f045e 0x42fb818d0aba)) (q (w 0x16e40048021002a 0x6e02e876b0036 0x434c862f0375 0xda401d84728043) (w 0x8bc05e81848047 0x1dc43c08279001e 0x6c00183190eb6 0x960008009031a))))) (q (q (q (q (w 0x73c334801d0325 0x24c433c867b0d02 0x84003876d107e 0x9400d8775001e) (w 0x2413c89e90856 0x1d6c09980030ee2 0x62003c00105aa 0x1dcc004875b130a)) (q (w 0x12003c015000e 0x174c3ba8031056a 0x1dc44f480570ba2 0xa4001875b0f06) (w 0x400887650036 0x6c0118005800e 0xf5c1d48038800f 0x1dcc1f58951011a))) (q (q (w 0x1dd400b814f056a 0x63413c801f13d2 0x1d6c3b880070eca 0x6c00280030336) (w 0x1602e876b0002 0x6b4016800d0071 0x1e002825f0822 0x1e0c02b87810026)) (q (w 0x400187710b72 0xba432b80c08013 0x4cc00f80070eea 0x10443ad877107da) (w 0x23412f80030082 0x2415582bf04de 0x602e8001000a 0xafc155836902a9)))) (q (w 0xe00080050b72 0x400183930f05 0x1e0c0008034800b 0x63b78003000a) (w 0x174000800b00a5 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h61 h89 h90 h92 h94 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1141 7),(R Z2273 u124 124),Z3280⟩,⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2435,Z3514⟩,⟨(R u7 Z710 7),Z1726,Z2685,Z3761⟩,⟨(R u82 (R Z913 u66 66) 82),Z2028,Z2859,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R Z163 u3 3),Z1182,Z2340,Z3319⟩,⟨(R Z519 u3 3),Z1559,Z2486,Z3610⟩,⟨(R u71 Z751 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2757,Z3818⟩,⟨Z950,(R u121 Z2093 121),Z2910,Z950⟩⟩,⟨⟨(R u7 Z304 7),Z1212,Z2367,Z3382⟩,⟨(R Z568 u10 10),Z1588,Z2573,Z3653⟩,⟨Z778,Z1865,Z2788,Z3874⟩,⟨(R u82 Z997 82),Z2170,(R u61 (R u57 Z3116 57) 61),(R u82 Z997 82)⟩⟩,⟨⟨(R u71 Z366 71),Z1358,Z2389,Z3439⟩,⟨Z635,Z1614,Z2648,Z3715⟩,⟨Z810,(R u37 Z1909 37),Z2815,Z3992⟩,⟨Z1067,Z2228,Z3246,Z1067⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u7 Z1148 7),(R u101 Z2304 101),Z3294⟩,⟨(R u90 (R u74 Z485 74) 90),Z1503,Z2457,Z3524⟩,⟨(R u7 Z723 7),Z1732,(R Z2695 u124 124),Z3775⟩,⟨Z922,(R Z2034 u39 39),Z2883,Z922⟩⟩,⟨⟨Z187,Z1191,Z2344,Z3328⟩,⟨Z529,Z1564,(R u121 Z2523 121),Z3615⟩,⟨Z764,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2765,Z3825⟩,⟨(R Z966 u67 67),(R u121 Z2106 121),(R u121 Z2942 121),(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z321 71),Z1222,Z2371,Z3388⟩,⟨(R Z572 u10 10),Z1592,(R (R Z2615 u49 49) u59 59),Z3663⟩,⟨Z791,Z1869,Z2794,Z3878⟩,⟨Z1023,(R (R Z2194 u41 41) u59 59),Z3158,Z1023⟩⟩,⟨⟨(R u71 Z370 71),Z1384,(R Z2404 u39 39),Z3452⟩,⟨Z652,Z1629,Z2654,Z3722⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1932 101),(R Z2832 u39 39),Z4042⟩,⟨Z1092,Z2236,(R Z3259 u125 125),Z1092⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R u71 Z1163 71),(R u101 Z2317 101),Z3304⟩,⟨Z497,Z1516,Z2462,Z3534⟩,⟨(R u71 Z736 71),Z1750,(R u37 Z2716 37),Z3782⟩,⟨Z930,Z2051,Z2888,Z930⟩⟩,⟨⟨Z258,Z1196,Z2348,Z3337⟩,⟨Z538,Z1579,(R Z2537 u97 97),Z3619⟩,⟨Z770,Z1823,Z2769,Z3829⟩,⟨Z977,Z2128,(R u121 Z3038 121),Z977⟩⟩,⟨⟨(R u7 Z335 7),Z1226,Z2377,Z3405⟩,⟨(R Z597 u92 92),Z1598,(R (R Z2620 u49 49) u59 59),Z3689⟩,⟨Z800,(R u101 Z1891 101),Z2799,Z3882⟩,⟨Z1032,Z2219,(R (R (R Z3206 u94 94) u122 122) u125 125),Z1032⟩⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),(R (R Z1391 u89 89) u92 92),Z2411,Z3467⟩,⟨(R Z675 u10 10),Z1642,Z2663,Z3752⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),Z2839,(R (R Z4111 u60 60) u124 124)⟩,⟨Z1100,Z2251,Z3264,Z1100⟩⟩⟩,⟨⟨⟨Z157,(R u71 Z1171 71),Z2330,(R Z3315 u124 124)⟩,⟨Z505,Z1554,Z2482,Z3577⟩,⟨(R u71 Z745 71),(R (R Z1761 u66 66) u97 97),(R u101 Z2742 101),Z3789⟩,⟨(R Z943 u3 3),Z2055,Z2906,(R Z943 u3 3)⟩⟩,⟨⟨(R Z269 u5 5),Z1200,Z2359,Z3353⟩,⟨Z546,Z1583,(R (R Z2564 u18 18) u49 49),Z3642⟩,⟨Z774,Z1842,Z2780,Z3861⟩,⟨(R Z992 u18 18),(R (R (R Z2141 u10 10) u41 41) u58 58),(R u61 (R u57 Z3106 57) 61),(R Z992 u18 18)⟩⟩,⟨⟨Z360,Z1230,Z2382,Z3433⟩,⟨Z609,Z1606,Z2644,Z3708⟩,⟨Z804,Z1905,Z2807,Z3944⟩,⟨Z1054,Z2223,(R u61 Z3225 61),Z1054⟩⟩,⟨⟨(R u65 Z424 65),Z1402,Z2420,Z3508⟩,⟨(R u74 Z683 74),(R Z1656 u94 94),Z2676,Z3757⟩,⟨(R u90 (R u82 Z899 82) 90),Z2011,(R Z2855 u103 103),(R (R Z4150 u60 60) u124 124)⟩,⟨Z1129,Z2260,Z3273,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1143 7),Z2276,Z3284⟩,⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2437,Z3515⟩,⟨(R u7 Z716 7),Z1727,Z2686,Z3762⟩,⟨Z917,Z2029,Z2880,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R Z164 u3 3),Z1184,Z2341,Z3321⟩,⟨Z522,Z1560,Z2487,Z3612⟩,⟨Z758,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2760,Z3820⟩,⟨Z952,(R u121 Z2096 121),Z2911,Z952⟩⟩,⟨⟨(R u7 Z305 7),Z1213,Z2368,Z3384⟩,⟨(R Z569 u10 10),Z1589,(R u82 Z2574 82),Z3656⟩,⟨Z787,Z1866,Z2790,Z3875⟩,⟨(R u82 Z999 82),Z2188,(R u61 (R u57 Z3117 57) 61),(R u82 Z999 82)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1363 u25 25) u59 59),Z2392,Z3445⟩,⟨Z644,Z1616,Z2650,Z3716⟩,⟨Z811,(R u37 Z1910 37),Z2817,Z3995⟩,⟨(R Z1072 u69 69),Z2230,Z3256,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1149 7),(R u101 Z2307 101),Z3298⟩,⟨(R u74 (R Z488 u66 66) 74),Z1508,Z2458,Z3527⟩,⟨(R u7 Z725 7),(R Z1734 u33 33),(R Z2697 u124 124),Z3776⟩,⟨Z924,(R Z2035 u39 39),Z2884,Z924⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1193,Z2345,Z3330⟩,⟨Z531,Z1566,(R u121 Z2525 121),Z3616⟩,⟨Z765,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2766,Z3826⟩,⟨(R Z969 u67 67),(R u121 Z2109 121),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z330 71),Z1223,Z2372,Z3390⟩,⟨(R u74 Z573 74),Z1594,(R (R Z2616 u49 49) u59 59),Z3665⟩,⟨Z794,Z1870,Z2795,Z3879⟩,⟨Z1024,(R Z2195 u59 59),(R u61 Z3161 61),Z1024⟩⟩,⟨⟨Z386,(R (R Z1388 u89 89) u92 92),(R Z2406 u39 39),Z3454⟩,⟨Z668,Z1630,Z2657,Z3724⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1933 101),Z2833,(R (R Z4047 u60 60) u124 124)⟩,⟨(R Z1097 u18 18),Z2238,(R Z3260 u125 125),(R Z1097 u18 18)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1165 71),(R u101 Z2320 101),Z3305⟩,⟨Z499,Z1520,Z2464,Z3540⟩,⟨(R u71 Z739 71),Z1752,(R u101 Z2729 101),Z3783⟩,⟨Z932,Z2052,Z2889,Z932⟩⟩,⟨⟨Z261,Z1197,Z2353,Z3339⟩,⟨(R Z540 u67 67),Z1580,Z2541,Z3620⟩,⟨Z771,Z1825,Z2771,Z3830⟩,⟨Z979,(R (R Z2138 u41 41) u58 58),(R u121 Z3039 121),Z979⟩⟩,⟨⟨(R u7 Z338 7),Z1227,Z2378,Z3410⟩,⟨Z599,Z1600,Z2641,Z3690⟩,⟨Z801,(R u101 Z1892 101),Z2802,Z3884⟩,⟨Z1036,Z2220,(R (R (R Z3207 u94 94) u122 122) u125 125),Z1036⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z1393 u89 89),Z2414,Z3477⟩,⟨(R Z677 u10 10),(R (R Z1653 u92 92) u94 94),Z2666,Z3753⟩,⟨(R u65 Z856 65),(R u101 Z1938 101),Z2841,(R (R Z4137 u60 60) u124 124)⟩,⟨(R Z1101 u18 18),Z2254,Z3267,(R Z1101 u18 18)⟩⟩⟩,⟨⟨⟨Z158,(R u71 Z1172 71),Z2333,(R Z3316 u124 124)⟩,⟨Z506,Z1555,Z2483,Z3578⟩,⟨(R u71 Z746 71),(R (R Z1763 u66 66) u97 97),(R Z2748 u125 125),Z3791⟩,⟨Z945,Z2056,Z2907,Z945⟩⟩,⟨⟨(R Z270 u5 5),Z1201,Z2361,Z3359⟩,⟨Z551,Z1584,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3644⟩,⟨Z775,Z1843,Z2781,Z3866⟩,⟨(R Z994 u18 18),(R (R (R Z2142 u10 10) u41 41) u58 58),(R u61 (R u57 Z3110 57) 61),(R Z994 u18 18)⟩⟩,⟨⟨(R u71 Z362 71),Z1231,Z2383,Z3434⟩,⟨(R Z625 u5 5),Z1610,Z2645,Z3710⟩,⟨Z805,(R u37 Z1906 37),Z2808,(R (R Z3957 u60 60) u124 124)⟩,⟨Z1058,Z2224,Z3231,Z1058⟩⟩,⟨⟨(R u65 Z428 65),Z1411,Z2427,Z3509⟩,⟨(R u74 Z685 74),(R (R Z1658 u92 92) u94 94),Z2679,Z3758⟩,⟨(R u90 (R u82 Z901 82) 90),Z2022,(R Z2856 u103 103),Z4154⟩,⟨(R u7 Z1135 7),Z2262,Z3274,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1145 7),(R u37 Z2278 37),Z3292⟩,⟨(R u90 (R u74 Z478 74) 90),(R (R Z1499 u89 89) u125 125),Z2444,Z3517⟩,⟨(R u7 Z719 7),Z1728,Z2689,Z3763⟩,⟨Z919,Z2031,Z2881,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z185,Z1186,Z2342,Z3322⟩,⟨Z523,Z1562,(R u121 Z2516 121),Z3613⟩,⟨Z759,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2762,Z3823⟩,⟨Z958,(R u121 Z2100 121),(R u121 Z2936 121),Z958⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1215,Z2369,Z3385⟩,⟨(R Z570 u10 10),Z1590,(R Z2588 u122 122),Z3658⟩,⟨Z788,Z1867,Z2791,Z3876⟩,⟨(R u82 Z1000 82),(R (R Z2191 u41 41) u59 59),(R u61 (R u57 Z3118 57) 61),(R u82 Z1000 82)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1364 u25 25) u59 59),Z2394,Z3446⟩,⟨(R Z647 u69 69),Z1627,Z2651,Z3718⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),(R Z2829 u39 39),(R (R Z3996 u60 60) u124 124)⟩,⟨Z1076,Z2232,Z3257,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1151,(R u101 Z2311 101),Z3299⟩,⟨Z493,Z1514,Z2460,Z3528⟩,⟨Z728,(R Z1735 u33 33),(R Z2699 u124 124),Z3778⟩,⟨Z926,Z2048,Z2885,Z926⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1194,Z2346,Z3333⟩,⟨Z532,Z1571,(R u121 Z2529 121),Z3617⟩,⟨Z768,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2767,Z3827⟩,⟨Z970,(R Z2112 u97 97),(R u121 Z3036 121),Z970⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1224,Z2374,Z3397⟩,⟨(R u74 Z583 74),Z1595,(R (R Z2618 u49 49) u59 59),Z3666⟩,⟨Z798,(R u37 Z1876 37),Z2796,Z3880⟩,⟨Z1025,Z2217,(R Z3184 u58 58),Z1025⟩⟩,⟨⟨Z387,(R (R Z1389 u89 89) u92 92),(R Z2408 u39 39),Z3458⟩,⟨(R Z673 u10 10),Z1631,Z2659,Z3743⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1934 101),Z2834,(R (R Z4062 u60 60) u124 124)⟩,⟨(R Z1098 u18 18),Z2241,(R Z3261 u125 125),(R Z1098 u18 18)⟩⟩⟩,⟨⟨⟨Z155,(R u71 Z1167 71),(R Z2325 u125 125),Z3306⟩,⟨Z500,(R Z1525 u26 26),Z2465,Z3572⟩,⟨(R u71 Z740 71),Z1755,(R u101 Z2732 101),Z3784⟩,⟨Z935,Z2053,Z2890,Z935⟩⟩,⟨⟨Z264,Z1198,Z2356,Z3351⟩,⟨(R Z541 u67 67),Z1581,(R (R Z2562 u49 49) u58 58),Z3632⟩,⟨Z772,Z1830,Z2772,Z3832⟩,⟨Z980,(R (R Z2139 u10 10) u41 41),(R u121 Z3040 121),Z980⟩⟩,⟨⟨(R u7 Z341 7),Z1228,Z2380,Z3427⟩,⟨Z602,Z1604,Z2642,Z3696⟩,⟨Z802,(R u101 Z1901 101),Z2804,Z3886⟩,⟨(R Z1049 u5 5),Z2221,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z1049 u5 5)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1399,Z2415,Z3501⟩,⟨(R Z678 u10 10),(R (R Z1654 u92 92) u94 94),(R Z2672 u60 60),Z3754⟩,⟨(R u90 (R u82 Z892 82) 90),(R u101 Z1939 101),Z2843,(R (R Z4144 u60 60) u124 124)⟩,⟨(R Z1102 u18 18),Z2256,Z3268,(R Z1102 u18 18)⟩⟩⟩,⟨⟨⟨Z160,(R u71 Z1174 71),Z2335,Z3317⟩,⟨Z509,Z1557,Z2484,Z3579⟩,⟨(R u71 Z748 71),Z1765,Z2753,Z3792⟩,⟨Z947,Z2057,Z2908,Z947⟩⟩,⟨⟨Z288,Z1202,Z2365,Z3372⟩,⟨Z555,Z1585,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3645⟩,⟨Z776,Z1849,Z2783,Z3868⟩,⟨Z995,Z2148,(R u61 (R u57 Z3111 57) 61),Z995⟩⟩,⟨⟨(R u71 Z364 71),Z1234,Z2385,Z3436⟩,⟨Z628,Z1612,Z2646,Z3712⟩,⟨Z806,(R u37 Z1907 37),Z2811,Z3973⟩,⟨Z1060,Z2225,(R Z3236 u59 59),Z1060⟩⟩,⟨⟨(R u65 Z431 65),Z1447,(R Z2430 u103 103),Z3510⟩,⟨(R Z702 u94 94),Z1712,Z2680,Z3759⟩,⟨(R u90 (R u82 Z905 82) 90),Z2025,(R Z2857 u103 103),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u7 Z1137 7),Z2267,Z3278,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1146 7),(R u37 Z2291 37),Z3293⟩,⟨(R u90 (R u74 Z482 74) 90),Z1502,Z2456,Z3519⟩,⟨(R u7 Z722 7),Z1729,Z2692,Z3764⟩,⟨Z921,(R Z2033 u39 39),Z2882,Z921⟩⟩,⟨⟨Z186,Z1187,Z2343,Z3324⟩,⟨Z525,Z1563,(R u121 Z2519 121),Z3614⟩,⟨Z761,Z1799,Z2764,Z3824⟩,⟨(R Z964 u67 67),(R u121 Z2102 121),(R u121 Z2937 121),(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),Z1217,Z2370,Z3386⟩,⟨Z571,Z1591,Z2594,Z3661⟩,⟨Z790,Z1868,Z2793,Z3877⟩,⟨(R Z1021 u92 92),(R (R Z2193 u41 41) u59 59),(R u61 (R u57 Z3124 57) 61),(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1365 u25 25) u59 59),Z2401,Z3449⟩,⟨(R Z651 u69 69),Z1628,Z2653,Z3719⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),(R u37 Z1912 37),(R Z2830 u39 39),(R (R Z4014 u60 60) u124 124)⟩,⟨Z1079,Z2234,(R Z3258 u125 125),Z1079⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1161 71),(R u101 Z2313 101),Z3300⟩,⟨Z496,Z1515,Z2461,Z3530⟩,⟨(R u71 Z733 71),Z1749,Z2700,Z3780⟩,⟨Z928,Z2049,Z2887,Z928⟩⟩,⟨⟨Z247,Z1195,Z2347,Z3335⟩,⟨Z535,Z1572,(R u121 Z2532 121),Z3618⟩,⟨Z769,Z1818,Z2768,Z3828⟩,⟨Z976,Z2117,(R u121 Z3037 121),Z976⟩⟩,⟨⟨Z334,Z1225,Z2375,Z3401⟩,⟨(R u74 Z587 74),Z1597,(R Z2619 u59 59),Z3670⟩,⟨Z799,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2797,Z3881⟩,⟨Z1028,Z2218,(R (R Z3205 u122 122) u125 125),Z1028⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1390 u89 89) u92 92),Z2409,Z3460⟩,⟨(R Z674 u10 10),Z1632,Z2660,Z3746⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),Z2837,(R (R Z4076 u60 60) u124 124)⟩,⟨(R Z1099 u18 18),Z2250,(R Z3263 u125 125),(R Z1099 u18 18)⟩⟩⟩,⟨⟨⟨Z156,(R u71 Z1169 71),Z2329,Z3310⟩,⟨Z503,Z1553,Z2473,Z3574⟩,⟨(R u71 Z742 71),(R (R Z1760 u66 66) u97 97),(R u101 Z2736 101),Z3786⟩,⟨(R Z938 u3 3),Z2054,Z2901,(R Z938 u3 3)⟩⟩,⟨⟨Z267,Z1199,Z2358,Z3352⟩,⟨(R Z545 u67 67),Z1582,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3635⟩,⟨Z773,Z1831,Z2773,Z3854⟩,⟨(R Z991 u18 18),(R (R (R Z2140 u10 10) u41 41) u58 58),(R u121 Z3041 121),(R Z991 u18 18)⟩⟩,⟨⟨(R u7 Z344 7),Z1229,Z2381,Z3432⟩,⟨Z605,Z1605,Z2643,Z3707⟩,⟨Z803,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2806,Z3940⟩,⟨Z1051,Z2222,Z3211,Z1051⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1400,Z2418,Z3506⟩,⟨(R u74 Z679 74),(R (R Z1655 u92 92) u94 94),Z2674,Z3756⟩,⟨(R u90 (R u82 Z895 82) 90),Z1957,Z2850,Z4147⟩,⟨(R u82 Z1109 82),Z2258,Z3272,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1175 71),Z2336,Z3318⟩,⟨Z512,Z1558,Z2485,Z3604⟩,⟨(R u71 Z749 71),Z1773,Z2754,Z3794⟩,⟨Z948,(R Z2059 u103 103),Z2909,Z948⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1210,Z2366,Z3380⟩,⟨(R Z567 u10 10),Z1586,(R (R Z2567 u18 18) u58 58),Z3651⟩,⟨Z777,Z1852,Z2784,Z3873⟩,⟨(R Z996 u18 18),(R Z2164 u122 122),(R u61 (R u57 Z3112 57) 61),(R Z996 u18 18)⟩⟩,⟨⟨(R u71 Z365 71),Z1341,Z2388,Z3437⟩,⟨Z631,Z1613,Z2647,Z3713⟩,⟨Z807,(R u37 Z1908 37),Z2813,(R (R Z3977 u60 60) u124 124)⟩,⟨Z1064,Z2227,Z3245,Z1064⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2432 u103 103),Z3512⟩,⟨Z705,Z1724,Z2683,Z3760⟩,⟨(R u90 (R u82 Z908 82) 90),Z2027,(R Z2858 u103 103),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u7 Z1139 7),(R Z2272 u124 124),Z3279,(R u7 Z1139 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
