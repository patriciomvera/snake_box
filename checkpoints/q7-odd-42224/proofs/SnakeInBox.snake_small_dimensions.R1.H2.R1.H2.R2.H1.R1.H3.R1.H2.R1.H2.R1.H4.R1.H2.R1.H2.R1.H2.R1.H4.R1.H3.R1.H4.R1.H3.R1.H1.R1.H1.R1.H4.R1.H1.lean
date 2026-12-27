import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2218846 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228243495) (lf 131407143297191) (lf 286739)) (node (lf 14027202705) (lf 1548349) (lf 140203773452463) (lf 14027202705)) (node (lf 981886983952621714) (lf 15436677319) (lf 3547567) (lf 981886983952621714)) (node (lf 94569275629730) (lf 123709622509769) (lf 3359079) (lf 94569275629730))) (node (node (lf 13221798021) (lf 97318524526761) (lf 7584161833) (lf 13221798021)) (node (lf 83572884127876) (lf 34638576148511) (lf 974947) (lf 83572884127876)) (node (lf 8117414157133615890572) (lf 1679437) (lf 3522851) (lf 8117414157133615890572)) (node (lf 127005875298467) (lf 6510321693) (lf 3375481) (lf 127005875298467))) (node (node (lf 110512261243017) (lf 3959873587) (lf 109412288176133265261609002) (lf 110512261243017)) (node (lf 118209782210711) (lf 140200551866543) (lf 25233899624) (lf 118209782210711)) (node (lf 35736342732825) (lf 12396716473473078755344) (lf 3408201) (lf 35736342732825)) (node (lf 128105521160357) (lf 123710025162911) (lf 105564391079976) (lf 128105521160357))) (node (node (lf 1302673) (lf 104465886920854) (lf 16175177901) (lf 1302673)) (node (lf 7969822190145161576596) (lf 869299194305118384) (lf 1040481) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 186923151409220) (lf 3408215) (lf 123708011454609)) (node (lf 1053937981860438178) (lf 1013431976714698912) (lf 139652339056726) (lf 1053937981860438178)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 130857387475110) (lf 1335443)) (node (lf 10403111059) (lf 35738221912093) (lf 62129856946257) (lf 10403111059)) (node (lf 85837127537679366701088780) (lf 12101532530700077023300) (lf 3162383) (lf 85837127537679366701088780)) (node (lf 25841275035683) (lf 123159866687688) (lf 3359083) (lf 25841275035683))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 7584161865) (lf 22541666164741)) (node (lf 30238247673875) (lf 69823216672815) (lf 811091) (lf 30238247673875)) (node (lf 10805829783) (lf 100344827939109294114897932) (lf 3522861) (lf 10805829783)) (node (lf 1035927981531652258) (lf 14832853149) (lf 3506553) (lf 1035927981531652258))) (node (node (lf 24740957921293) (lf 3959840787) (lf 130857723322538) (lf 24740957921293)) (node (lf 963870386419851410) (lf 7084410014100092207262) (lf 1941725) (lf 963870386419851410)) (node (lf 106113677910169) (lf 132505178579089) (lf 3244363) (lf 106113677910169)) (node (lf 8560118009301034123400) (lf 1008928926708973726) (lf 1523770) (lf 8560118009301034123400))) (node (node (lf 1187857) (lf 106115288604825) (lf 1957999) (lf 1187857)) (node (lf 1269787) (lf 869298094524989600) (lf 794689) (lf 1269787)) (node (lf 11476967587) (lf 186923151294484) (lf 3359067) (lf 11476967587)) (node (lf 59926403964965) (lf 876643) (lf 59926403964965) (lf 59926403964965)))) (node (node (node (lf 78582687194285503361908741) (lf 16040452267) (lf 7047274569) (lf 78582687194285503361908741)) (node (lf 1946329107) (lf 12685107357) (lf 132507057856721) (lf 1946329107)) (node (lf 121506572230805) (lf 128107668971721) (lf 3326223) (lf 121506572230805)) (node (lf 56628003282983) (lf 104576584825608357357961242) (lf 3342703) (lf 56628003282983))) (node (node (lf 9740061028098951421956) (lf 106114751766673) (lf 132506789159081) (lf 9740061028098951421956)) (node (lf 47832447000599) (lf 140200686117051) (lf 974951) (lf 47832447000599)) (node (lf 12819095707) (lf 13758931085) (lf 3359035) (lf 12819095707)) (node (lf 10920940888539839889416) (lf 1008927827197264028) (lf 3416479) (lf 10920940888539839889416))) (node (node (lf 95118293082253) (lf 11437512784544503480342) (lf 7584194637) (lf 95118293082253)) (node (lf 1261025489527685140) (lf 11806208975238779502624) (lf 2089087) (lf 1261025489527685140)) (node (lf 106113677893785) (lf 132506252353681) (lf 3342673) (lf 106113677893785)) (node (lf 32438613270563) (lf 123710025212121) (lf 1835104) (lf 32438613270563))) (node (node (lf 9731940489) (lf 105565532782744) (lf 132507192090855) (lf 9731940489)) (node (lf 120407194837147) (lf 630853) (lf 3252619) (lf 120407194837147)) (node (lf 2751766563) (lf 12618104419007622332438) (lf 3490145) (lf 2751766563)) (node (lf 90673421238057828838834188) (lf 1603340847951921220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)))) (node (node (node (lf 11074117765) (lf 8781505959783715651750) (lf 7047274537) (lf 11074117765)) (node (lf 1946329093) (lf 12684992669) (lf 1085498367919587504) (lf 1946329093)) (node (lf 121508719730837) (lf 1794253) (lf 3522841) (lf 121508719730837)) (node (lf 100616656707747) (lf 122060556427418) (lf 3391859) (lf 100616656707747))) (node (node (lf 92919001325701) (lf 132504104607913) (lf 1925227) (lf 92919001325701)) (node (lf 100615985504407) (lf 140200686117039) (lf 8523800631) (lf 100615985504407)) (node (lf 14966841503) (lf 1712209) (lf 3522881) (lf 14966841503)) (node (lf 128104447402149) (lf 123710025195735) (lf 3211649) (lf 128104447402149))) (node (node (lf 918828892453732493) (lf 104465954168998) (lf 16175177963) (lf 918828892453732493)) (node (lf 119307817394327) (lf 106115691389105) (lf 17114710206) (lf 119307817394327)) (node (lf 123708011454621) (lf 745555) (lf 3473749) (lf 123708011454621)) (node (lf 129204227498147) (lf 123709890896033) (lf 117659958689846) (lf 129204227498147))) (node (node (lf 11879456905) (lf 105016045559979) (lf 132507192058031) (lf 11879456905)) (node (lf 120409073868947) (lf 1630279) (lf 3482023) (lf 120409073868947)) (node (lf 2751766533) (lf 122060287959238) (lf 3424613) (lf 2751766533)) (node (lf 8707709976289488486540) (lf 1892455) (lf 8707709976289488486540) (lf 8707709976289488486540))))) (node (node (node (node (lf 141839281831940) (lf 7449468967) (lf 130857454854342) (lf 141839281831940)) (node (lf 7674638256168252833928) (lf 35738222026797) (lf 1144046262788374758) (lf 7674638256168252833928)) (node (lf 1286173) (lf 15436792007) (lf 3178761) (lf 1286173)) (node (lf 94569074278532) (lf 123709622509721) (lf 3408231) (lf 94569074278532))) (node (node (lf 7231862348606289805445) (lf 106114751783085) (lf 860233) (lf 7231862348606289805445)) (node (lf 85771907383428) (lf 69823216705591) (lf 974931) (lf 85771907383428)) (node (lf 1302559) (lf 6241755205) (lf 3408169) (lf 1302559)) (node (lf 127005875364007) (lf 6241755165) (lf 3408249) (lf 127005875364007))) (node (node (lf 900803498022609028) (lf 3691405347) (lf 16040960235) (lf 900803498022609028)) (node (lf 819742003801809042) (lf 140200551866527) (lf 8523833403) (lf 819742003801809042)) (node (lf 53328528777241) (lf 132505178579145) (lf 3457353) (lf 53328528777241)) (node (lf 6789194545579406164104) (lf 140202833862815) (lf 109962437656616) (lf 6789194545579406164104))) (node (node (lf 1433745) (lf 106115288719529) (lf 132507057627309) (lf 1433745)) (node (lf 7969822186296669536392) (lf 869299194305118368) (lf 1040449) (lf 7969822186296669536392)) (node (lf 2617548835) (lf 186923151409172) (lf 3473751) (lf 2617548835)) (node (lf 1053944578930204834) (lf 1013431976446263456) (lf 139654083887216) (lf 1053944578930204834)))) (node (node (node (lf 10872832132) (lf 16040468655) (lf 1908841) (lf 10872832132)) (node (lf 84672462880915) (lf 106115557187741) (lf 7584211025) (lf 84672462880915)) (node (lf 85837127663781805736280084) (lf 12101532526851584983048) (lf 3211535) (lf 85837127663781805736280084)) (node (lf 30239321546787) (lf 119311374549144) (lf 3309933) (lf 30239321546787))) (node (node (lf 40133852209157) (lf 132504104607919) (lf 132506789404873) (lf 40133852209157)) (node (lf 47830433718291) (lf 106115691405495) (lf 679987) (lf 47830433718291)) (node (lf 12819112095) (lf 14832771277) (lf 3359031) (lf 12819112095)) (node (lf 1384489) (lf 15101305037) (lf 3539321) (lf 1384489))) (node (node (lf 24740957888517) (lf 11437260579116744491030) (lf 1941613) (lf 24740957888517)) (node (lf 1253401) (lf 9371806279240076607646) (lf 1941693) (lf 1253401)) (node (lf 123705863954585) (lf 132506252353737) (lf 3293515) (lf 123705863954585)) (node (lf 8560118009301034107016) (lf 1144036915530088606) (lf 1572928) (lf 8560118009301034107016))) (node (node (lf 3288473609) (lf 105565532897448) (lf 62129856897071) (lf 3288473609)) (node (lf 32437673631771) (lf 1613893) (lf 1729451533659799616) (lf 32437673631771)) (node (lf 11476983971) (lf 1761367) (lf 3473755) (lf 11476983971)) (node (lf 59926403915789) (lf 811043) (lf 59926403915789) (lf 59926403915789)))) (node (node (node (lf 9463472261) (lf 12819226791) (lf 7047274537) (lf 9463472261)) (node (lf 15944596496389) (lf 106115557073053) (lf 132507057660081) (lf 15944596496389)) (node (lf 121506572230797) (lf 7969930299079227113608) (lf 3375385) (lf 121506572230797)) (node (lf 56628540153895) (lf 14967087323) (lf 3457393) (lf 56628540153895))) (node (node (lf 9740205143287027277828) (lf 132504104607917) (lf 131957033582792) (lf 9740205143287027277828)) (node (lf 47832446984211) (lf 106115691372719) (lf 974935) (lf 47832446984211)) (node (lf 14966579355) (lf 15906611405) (lf 3440955) (lf 14966579355)) (node (lf 10920940892388331929608) (lf 1826911) (lf 3359103) (lf 10920940892388331929608))) (node (node (lf 112710479126669) (lf 105015777091735) (lf 7584194605) (lf 112710479126669)) (node (lf 1261021641035644936) (lf 106115691421881) (lf 115457101795695841518534718) (lf 1261021641035644936)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 3375445) (lf 123705863938201)) (node (lf 58827831877675) (lf 123710025212065) (lf 1884262) (lf 58827831877675))) (node (node (lf 11879456909) (lf 94905178124558541550665770) (lf 140203907735787) (lf 11879456909)) (node (lf 120407060603027) (lf 565253) (lf 3326211) (lf 120407060603027)) (node (lf 3020202019) (lf 122610110881991) (lf 3514795) (lf 3020202019)) (node (lf 90673421238059478307602444) (lf 1603340847951921188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)))) (node (node (node (lf 13221601413) (lf 1450033) (lf 57731273269289) (lf 13221601413)) (node (lf 86321931657363) (lf 864795044787617948) (lf 1085498367919390896) (lf 86321931657363)) (node (lf 8117288054694580748428) (lf 1925325) (lf 3522845) (lf 8117288054694580748428)) (node (lf 100617059377319) (lf 1810525) (lf 3424627) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 132503030800529) (lf 7449976939) (lf 92919001391241)) (node (lf 118208171548823) (lf 140200686117023) (lf 7986798679) (lf 118208171548823)) (node (lf 1318945) (lf 53331750395977) (lf 3547567) (lf 1318945)) (node (lf 101716705222823) (lf 140202833862875) (lf 1245208) (lf 101716705222823))) (node (node (lf 918828892453707908) (lf 104465954168982) (lf 132507057873069) (lf 918828892453707908)) (node (lf 119309428007061) (lf 106115691389089) (lf 17114579134) (lf 119309428007061)) (node (lf 106113677861009) (lf 679955) (lf 3490133) (lf 106113677861009)) (node (lf 129205167038635) (lf 123709622460577) (lf 131954818023496) (lf 129205167038635))) (node (node (lf 14026940553) (lf 104466222637226) (lf 140203907735727) (lf 14026940553)) (node (lf 837756402579759250) (lf 56630687899719) (lf 3490053) (lf 837756402579759250)) (node (lf 3020201989) (lf 122060287959190) (lf 3457381) (lf 3020201989)) (node (lf 8707709976289488437388) (lf 108203214782563847118798918) (lf 8707709976289488437388) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 130857454854310) (lf 1204357)) (node (lf 10134659219) (lf 35738222026781) (lf 1144045712696983726) (lf 10134659219)) (node (lf 15944730714125) (lf 1646665) (lf 3211529) (lf 15944730714125)) (node (lf 94569275629700) (lf 119311441666201) (lf 3424615) (lf 94569275629700))) (node (node (lf 1122313) (lf 132503030849709) (lf 860201) (lf 1122313)) (node (lf 85772108734596) (lf 69823216705583) (lf 974899) (lf 85772108734596)) (node (lf 6375596055) (lf 7315497029) (lf 3457321) (lf 6375596055)) (node (lf 819750800968704162) (lf 15101305051) (lf 3449251) (lf 819750800968704162))) (node (node (lf 900812294115631236) (lf 3691405331) (lf 15906726059) (lf 900812294115631236)) (node (lf 963857191877664914) (lf 140200551833775) (lf 8255266875) (lf 963857191877664914)) (node (lf 88521357631641) (lf 132506252353741) (lf 3490121) (lf 88521357631641)) (node (lf 8560118009301034123428) (lf 140202699612375) (lf 1409068) (lf 8560118009301034123428))) (node (node (lf 1433759) (lf 106115288719513) (lf 15906480301) (lf 1433759)) (node (lf 7969822190145161576584) (lf 869299194305052832) (lf 925793) (lf 7969822190145161576584)) (node (lf 87650737709102135901454371) (lf 186922480205844) (lf 3490135) (lf 87650737709102135901454371)) (node (lf 1053944579064422562) (lf 1013430876934635680) (lf 1053944579064422562) (lf 1053944579064422562)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 7584161895) (lf 4630585349)) (node (lf 1220629) (lf 12953559227) (lf 111225344864161882050265136) (lf 1220629)) (node (lf 85837127663780156267462668) (lf 12101532530700077006856) (lf 3244303) (lf 85837127663780156267462668)) (node (lf 56627600613411) (lf 1794139) (lf 3211631) (lf 56627600613411))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 132506789404841) (lf 22541666230281)) (node (lf 30238650343447) (lf 106115691405487) (lf 13651140118577370775602) (lf 30238650343447)) (node (lf 14966595743) (lf 15906513101) (lf 3506487) (lf 14966595743)) (node (lf 22542605918217) (lf 15101304989) (lf 3187075) (lf 22542605918217))) (node (node (lf 42334217805837) (lf 11437512784544503578662) (lf 7584194667) (lf 42334217805837)) (node (lf 18143619768341) (lf 1581121) (lf 1810621) (lf 18143619768341)) (node (lf 123708011454623) (lf 123709085524113) (lf 3342667) (lf 123708011454623)) (node (lf 1400875) (lf 1843297) (lf 1638472) (lf 1400875))) (node (node (lf 5435957257) (lf 105565532897432) (lf 13503584177088541573166) (lf 5435957257)) (node (lf 32437539397651) (lf 598085) (lf 3195139) (lf 32437539397651)) (node (lf 93469629776035) (lf 12618104422856248672326) (lf 3211615) (lf 93469629776035)) (node (lf 59927477723149) (lf 7181492323) (lf 59927477723149) (lf 59927477723149)))) (node (node (node (lf 10000343173) (lf 16040452263) (lf 62129454243913) (lf 10000343173)) (node (lf 1946361877) (lf 12953559213) (lf 132506789224625) (lf 1946361877)) (node (lf 121506840682637) (lf 8560226109437932765320) (lf 3408153) (lf 121506840682637)) (node (lf 56628540137507) (lf 14832853147) (lf 3482023) (lf 56628540137507))) (node (node (lf 9740205152083120300036) (lf 132503030833297) (lf 128108541313192) (lf 9740205152083120300036)) (node (lf 100615582834835) (lf 106115691372703) (lf 974903) (lf 100615582834835)) (node (lf 12819095703) (lf 14832738445) (lf 3522875) (lf 12819095703)) (node (lf 10920940892388331913224) (lf 12913288357932669026334) (lf 3383707) (lf 10920940892388331913224))) (node (node (lf 95118293049477) (lf 105015642742935) (lf 7315497005) (lf 95118293049477)) (node (lf 1261025489527668744) (lf 106115691421873) (lf 140203773386943) (lf 1261025489527668744)) (node (lf 106113677893777) (lf 1080987069898653840) (lf 3391829) (lf 106113677893777)) (node (lf 102816082665643) (lf 123710025179345) (lf 1966192) (lf 102816082665643))) (node (node (lf 14026940557) (lf 94905178124558541550665754) (lf 132507192090799) (lf 14026940557)) (node (lf 120409073885339) (lf 13691846853) (lf 3350935) (lf 120409073885339)) (node (lf 24741763391493) (lf 122610110881943) (lf 3375461) (lf 24741763391493)) (node (lf 6936768500368374268044) (lf 1603338648525766692) (lf 6936768500368374268044) (lf 6936768500368374268044)))) (node (node (node (lf 11074183301) (lf 26941055115281) (lf 925801) (lf 11074183301)) (node (lf 86321931657349) (lf 1564735) (lf 1085498367650955440) (lf 86321931657349)) (node (lf 8117414157133615939732) (lf 1925339) (lf 3359011) (lf 8117414157133615939732)) (node (lf 127005338443943) (lf 6510321755) (lf 3506547) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 132504104607889) (lf 7449960547) (lf 110511187435657)) (node (lf 118209782161559) (lf 105015911309487) (lf 7986798647) (lf 118209782161559)) (node (lf 18144022470681) (lf 44535388905489) (lf 3342663) (lf 18144022470681)) (node (lf 97318121824393) (lf 123710025195679) (lf 1277980) (lf 97318121824393))) (node (node (lf 385041) (lf 101167352037526) (lf 15906726061) (lf 385041)) (node (lf 6789122479188201341064) (lf 106115557171377) (lf 140203706269886) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 5839151123) (lf 3539285) (lf 123705863905425)) (node (lf 102816082649251) (lf 1013431976714764496) (lf 126458199326806) (lf 102816082649251))) (node (node (lf 11879587985) (lf 104466222637210) (lf 140203773485287) (lf 11879587985)) (node (lf 981871590655615122) (lf 179227241021511) (lf 3514795) (lf 981871590655615122)) (node (lf 95119098552483) (lf 118761685827734) (lf 3506533) (lf 95119098552483)) (node (lf 3288719399) (lf 108203214782563847118798886) (lf 3288719399) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 11879702699) (lf 127558852591782) (lf 1335429)) (node (lf 10403094675) (lf 33539064438813) (lf 1974385) (lf 10403094675)) (node (lf 51129237020685) (lf 40136939708425) (lf 3326217) (lf 51129237020685)) (node (lf 1368103) (lf 123709622395033) (lf 3457383) (lf 1368103))) (node (node (lf 40133315338245) (lf 106114751783081) (lf 7047028777) (lf 40133315338245)) (node (lf 1237015) (lf 69823216705567) (lf 1007699) (lf 1237015)) (node (lf 10805829787) (lf 7315628109) (lf 3522857) (lf 10805829787)) (node (lf 1035923583082487970) (lf 123709890977949) (lf 3473785) (lf 1035923583082487970))) (node (node (lf 900812294652559497) (lf 3959840803) (lf 16040943787) (lf 900812294652559497)) (node (lf 963870386419859607) (lf 140200551833759) (lf 8255135803) (lf 963870386419859607)) (node (lf 123705863954589) (lf 123709085556881) (lf 3195211) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 140202699579551) (lf 1490998) (lf 8560081976655523119240))) (node (node (lf 11678236816) (lf 101717107875993) (lf 1080994218401956012) (lf 11678236816)) (node (lf 7969822190145161560200) (lf 869299194036617376) (lf 925761) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 1531274456344330260) (lf 3539287) (lf 11208532131)) (node (lf 1417261) (lf 843875) (lf 1417261) (lf 1417261)))) (node (node (node (lf 2483200005) (lf 12819226795) (lf 860263) (lf 2483200005)) (node (lf 1677893651) (lf 12685107373) (lf 132507192107217) (lf 1677893651)) (node (lf 86322065875085) (lf 128107668906183) (lf 3293455) (lf 86322065875085)) (node (lf 30239724216359) (lf 6376104027) (lf 3309935) (lf 30239724216359))) (node (node (lf 40134926082057) (lf 97318390276241) (lf 128108608430249) (lf 40134926082057)) (node (lf 47830836387863) (lf 106115691405471) (lf 1040503) (lf 47830836387863)) (node (lf 10671579287) (lf 14832738501) (lf 3522871) (lf 10671579287)) (node (lf 10920940892388331929636) (lf 14832738461) (lf 3219847) (lf 10920940892388331929636))) (node (node (lf 95117487743109) (lf 11437512784544503578646) (lf 7315742765) (lf 95117487743109)) (node (lf 18143619768329) (lf 4362477601) (lf 15839494332) (lf 18143619768329)) (node (lf 88521223381137) (lf 132505178546321) (lf 3440973) (lf 88521223381137)) (node (lf 32438747504683) (lf 12986944728738600452128) (lf 1753174) (lf 32438747504683))) (node (node (lf 5436219409) (lf 101717040758936) (lf 13503584176538450182190) (lf 5436219409)) (node (lf 50031738724379) (lf 4899512325) (lf 3227907) (lf 50031738724379)) (node (lf 1351717) (lf 12618104422856248672278) (lf 3318163) (lf 1351717)) (node (lf 90673421238059478307651596) (lf 6913024035) (lf 90673421238059478307651596) (lf 90673421238059478307651596)))) (node (node (node (lf 10000375941) (lf 16040583343) (lf 7047274569) (lf 10000375941)) (node (lf 1677893637) (lf 12953559197) (lf 1085498367919587536) (lf 1677893637)) (node (lf 121506572181645) (lf 181426532859980) (lf 3490073) (lf 121506572181645)) (node (lf 56628540203047) (lf 14967070875) (lf 3359091) (lf 56628540203047))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 131957033337000) (lf 92918464454789)) (node (lf 118207768879251) (lf 140200686117047) (lf 8523800663) (lf 118207768879251)) (node (lf 14966579351) (lf 15906480269) (lf 3350935) (lf 14966579351)) (node (lf 97318121824421) (lf 12913288357382577635358) (lf 3441023) (lf 97318121824421))) (node (node (lf 918828891648401540) (lf 855785096552431766) (lf 13429734148749316948012) (lf 918828891648401540)) (node (lf 88520954929289) (lf 106115691421857) (lf 17114710238) (lf 88520954929289)) (node (lf 123705863938193) (lf 712787) (lf 3424597) (lf 123705863938193)) (node (lf 129204361732267) (lf 123709890961617) (lf 2080894) (lf 129204361732267))) (node (node (lf 10805715081) (lf 94905178115550791936065562) (lf 140203907735783) (lf 10805715081)) (node (lf 120409073901723) (lf 13691822212) (lf 3416479) (lf 120409073901723)) (node (lf 3020234789) (lf 122609976533143) (lf 3391845) (lf 3020234789)) (node (lf 8707709976289488486564) (lf 1603340847951675428) (lf 8707709976289488486564) (lf 8707709976289488486564)))) (node (node (node (lf 13221666949) (lf 62125695672361) (lf 7584161865) (lf 13221666949)) (node (lf 85772108734610) (lf 35738356244535) (lf 1085497268139327664) (lf 85772108734610)) (node (lf 8117414157133615939724) (lf 15705260236) (lf 3457315) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 6241869853) (lf 3252619) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 8855234388183685070992) (lf 7449960491) (lf 110512261177481)) (node (lf 118209782145171) (lf 140200551866551) (lf 7986667575) (lf 118209782145171)) (node (lf 18143888220177) (lf 53331750363153) (lf 3375433) (lf 18143888220177)) (node (lf 128105521160359) (lf 140202833862871) (lf 1376296) (lf 128105521160359))) (node (node (lf 148437157003280) (lf 855785096552431766) (lf 16175177933) (lf 148437157003280)) (node (lf 7969714099905612644488) (lf 106115557171361) (lf 1040497) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 5570600981) (lf 3359063) (lf 123708011454617)) (node (lf 837765199746654370) (lf 1013431976714764448) (lf 131955757547606) (lf 837765199746654370))) (node (node (lf 14027071633) (lf 103366643761306) (lf 140203773485231) (lf 14027071633)) (node (lf 981886983952629915) (lf 14362935495) (lf 3522821) (lf 981886983952629915)) (node (lf 95119098552453) (lf 122060220711062) (lf 3539301) (lf 95119098552453)) (node (lf 7449485359) (lf 108203214755541699262988326) (lf 7449485359) (lf 7449485359))))))
set_option maxRecDepth 524288 in
private def p2218846 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x106e05780ab09e109160bb821f08a6106a121c243048a13b235bc47f09b1153e23483fa8a5b153c29646b587d216ba359c4750935147612383eb0a391ac6124835b0a391abe1f483f08d27090405686928d5b11cc26b45498a920fac27746ab8856068420246a98c0617a417981790c891a5e1f5869682eb00a40ba418b849a062c12746a7805205e40da46a5894e131426383230a451a8e0da816303651a4e150824e889b113434984510a75087610e81b48d4300b409f80d48d3f12cc30d469d86960f8234dc5c508ca117418f4699896a171a34bc17107e50c8e1b1832306c9143e1ac80ef073e143c1c7c359071e0d8a34ac24702e20fac1af85088d2711341fb82f10a75188e14a86228d1f021c050444d889a0fa41f9465d86b20e741b1464181da09da311c2e905c60ad428c4515830e029c13044a3812a0e8428a84a28b6b180c2a045b18afe0fd228ac5150bd219022d7c17707e516962af85128b3b02541d083628b3712f40c984130b330f9c1ff4595884e0bb43224593852a143623084ce87df07441f7850c8b13117c18f441f86b60d8a0c7c453083d062e0c7818a8b0f073c278418b8316193a2b9c177083515be0bb81b4897312e4126412f825e0224064456b86a20f92117c351093d0886117822100cd076e0ed831e8ad300f41a780828acb0e1413e4037806e020a2a3c3e90a110e1607c800a80270e140094537897e1a3a001c5370005141e29b8506862f15bc18b405f8ade017a29dc5af0a8d13b62d784ec82cb14ec0b240118a760042293c53b0a4d14a629d85288a3f169428f451d8b621472279c57309e5153e2b985648a8b15cc2a244ff8b2a13fa2a5c5950b25150e2ca85868a4316542a144418b6a1102287c5b50a1d14362da850c895b1674256451f8b3612b228ec599095911062c48440872315ac1c8450f8ad20e42194c54f06510c5e2a5831682cb14840b2450d8a3a059227fc51f02c9017e287805e89f7143402f401189fe0042279c4fb0021000e27980028c23099c30840138026188a235c4bd08d510f6218865c872b103c21e419d885a0672088c11107291a461f383fc8d1f0d5c058836e89db13b4001468d83b207da345c46907f91a2617683088c13169c2f583f68a6b14ec29a45318b6a14c203ec07d0c111a1e1dd84da8a1316d42844225846a0894033468583b205b2341c0c104b50cce199833503f11a0605180dc8cff11ec24d41db83b609ea33ec32b0666126a33dc423098119e623484988cef018c03082ca8ceb12cc25a85d88ce710ac23b849c8ce309a4174466f826a022a1afc4a906be0fd2336c0b706f519ae1ab83628c23096c12c80b90c2119a60cd82588ccf00740514665856a0acc0334605846e1812163c2c5058e019a331c55f0b41198601d80828cbf0d5c1b8419d833a11e4202465d8476196e01f81c88cb301040e44657814e0dc2054c0a901a5195623b84028c0f098c303454d845a0b82291c54d062d106e1f384130836148c1f9465386ae0bb41b2857b07e10fb61f683ef0b3d194625383628c9f02b405484f08c9b061c12e464985da1922325c0b1097e093a31fc2fb07fd1466118822300cd140628085188a17142c02f452587ce0fea080c133020113e627c85248be717b426045778b4213022aac19f04b113de2598357098217cc1b144a3812a18fa250c55509ee168c26084a109460fd42bd83648a93152418b45558aaa15dc32245238c06148a324c3e707e1107e176841f07ed191e1d086408c8b0fd425483648c870bb42f8464185da0da231fc143005e035231ec26704b5105e25884170981035e06b81c28c7710c424f4639833209620bac1750369145e2b985168c6f02f412e4635897a064c126441b8826064c0d741b18326106c0d8455f8b6a157a0c2c2ab04f906060c0800703090e56043839501f918ce0ad823704d20b9a318c12d0c5f01f4033462d81760dea315c4730c53116424b46278172019a114c22900cd189600480a28c47005c00d80df06ee0c4a310c23d0456019a30fc2b709b5187603e820b00cd10f61f383f2887710ec21e83f08c370d5c1b74619861601b41844557898609ca15ec5a50aad07560ea82bc8c2f084c0e445478a8e0c5a15ec2bd04f50b0e16082c300cd182e1df84da855b0ab4305461588f61362309c2b90576019a0b3c1c902ce072a308c19b00cd13e627c85a68c1f0f9c20783f48c1b0adc26c460b855e019a2bdc57b0b2a1562303c19b0c0d1826104812b00cd181e15982568a37140428d415782ae15da302c22700cd180e2d885768bff17fc2fb4601839607240b381828bff17cc26045fd89ce17522fdc3e707ea17e62bb84f70b4613022fbc3a106d117d61b285f38bd2168a2f8c35706c915e62d285788b6f04cc07e45b380be0c5c28585af0a8d15c62b985708a5f140429745ad8b6a16ca2c2c5850b4a16da2cbc5810b41156e0978089018514460c983fc8a13165c256450380be00d428485ad0a0513d602f84f50a2113f627e855a82d307ec0fc816903c917be1a883e08bdb14ac2d045818b6a1602295c5b50a5513c6001805f09da16bc28544ef800613c427745eb8b2a15ea29cc5010a7117a62d885548b3f000c18b84ef0b3e15222f3c351047612720abc5b10b45051e0ab814700cd1796216819f039111ae0cb846b07f9) (ReplayFast.packedGroup 6 0xb4405781fd09ea106c352851c852304d42e7426d8c1604d42fe824b8b9e0d5c33a8053059a032c13685c701620a4412585d308ee135c1d9836f0a5a157c12085a10b92130416183678816179c128424b8162103c26085a10a56157c325824b0d921b1412081870b7e17342e4843d05850a4602984db05220ecc2e482410a5906ce26d84d9076611a42af858106de14541fe41918d4606cc0c8841a826b17f430583bf0daa1b3426d836708f604d405380670ba612c420784c10b5614042cc85bd028e0eb42f744638b2e130221fc34f0c750dee163867c86cf0d9c1bf430f86fe0c3c180436786ce0dea095c12b05910fb61f683fd087e13fa14fc4310bcd09c634e838b07bd0986239831e80a7014c117c4e30bad06fe12d8261037e09c20a0c095074213da029c60b08c612cc14f85c706ae0a7416680cb0d0e136c26c83b300a616f40a080950b4a029c27385d50cfa11cc18f845f04b6098413881bf037608ba029c4db076612cc166805304e2094412d84c1014e1c42029c5fd075a1364343847300a60c7a14fc463053e172414e860b052302c426d83b30a6e159c280859909ce0a42361c35906c51aee0bb81ae82170e840854463853a118c305c4e90ba1118e30585ce846b0d2411a84628c93190c35d865680a70d1426c847b09b60f0c305867d028e014c2b58649071519f626d84d907861b0a324c2290c9116de1cb85b68c9f091c0e885568c9300fc04142998baa16f414c85c48c1310c424e42918baa16f41d682910dee1bcc286c58f0b110a162e282850a19065e126824f032e06543274445888a09fa231c463093d0086010800a8533118414c445188be19221b3c3810601024e178845106cd004604980108bf3108c30444138962104a196c32b065a133a008c2ef0021104e20985f886cb12ec1b24657897619f219fc4bb067d122e0ad848a841b083437c42438486093a2ccc141012a03422a1c3a70a85154e1ab86430aa60bec2af86570b3116c61d58465099d0a661d68299099d00ae24e849f08b21212008c04b02f600ac00885b0838b10c411486db0336071236dc43104521b8c03343678db60d9a326c03b01cd16662c0864d0b311c4e22583948dfb0e8c17883608cfb0d5c37e436588220d922a8c3e7082616ba05fc0bf06f50cce19983350cfa08461088168840308041fe45078a0e1542292c40f0a4912b627e84ac8a7b154c1b044b9832612e20bcc1790e250bf629e82fc8e270bcc1fa4157882e0bb40ab428f85da183a142c28f0b8905b60e6816c82d70a142e4414f851e05aa0a2c039013a053c06e814500cd053e01d814f01b9029617680a48e2316842af869e82d71c44130816b04f51c46130827b041a069a141c5c905061712383c09b013a002a25bc4b70bad0c2e15b86330e0d00c61858619006119ce1a786728db3067c36c470f847a127a386c15b0292019a05dc0e101ce02ec01d80668e17125c384c08109311c1e16386108bbb12c425985dc8e0b107421185da8e0711dc21584968cab10ac32a46c388f6019a306c6c30c19101623b84048bb312f425d85d8884304e409a837a87e710841f9453d800614f2380c28d04f91bfe13182588dfb0bec1b646fb8482093237cc16b03491bde1d68291099d1b260c9824a8973090425c460985da182426044a589621b22128c4250b7d092e12884a5049512de25b85ce82af055c30744b9854612e2354c0970d51107e047841e8deb0bb436e458f88b2133a02fc05f0b1d07060e084988de703d413e464988b20c7a2fcc3e70bf216ba2b7c26504b5109e213856e8a8703d41cc448b84d200ec06e4415882a122a071c4bb01c506b625f81ac8a1f131c28743ef848e0fba1ffc4110c910dc61c983ca86cb0f9c1ab82fb05da0ffc2a1836481c70bec1ab83e708220bb41fa85750afa157c2a284fd06e20c2c1b280a7004a023407146b581621ad22b2c06100760324072431d8a0203420f0c37706ea0c4a07cc0f90012001418e856503c209fa187c37f061e0dea378c4530dd91a0e332868300cd1bbe14b83af099d1bb614a85c48a9b0a542a646eb812a191a2ccc4110b3111060e984408c7f02fc1bf433f88220f9c31f430d867e0c322dac2bf09b1122e17683e70c9215d42da858109160fea0f0c20f03c11ba615582e08c2b0ae430a46e788861212372c04103951b8e01f81ca8dc311c420446df808a039200ac0e1002a0392317c31d088e09fc04480fc824f049c317468d850e09d222dc45b0d191b761b286db89520fc22a4c3e90a911b661348237044e1994033825f8172097a36bc1af09f213020ffc267017203920fec1ff03fa0ff236ac4770d991b4e23884048da30be429046cf82a219c2361c2b705c60b84361861c8d9b0efc26b46cb88ee135c09c84d88d9317e41ca46c782760b9a1dac56d07691b1625e80b105f6197a2dac3f10b6a0c222a1c5430ab1153e1d9854e8d8704a412d46c1865e0bda2b1c0e7010a0322290c35706d906b6058864b09560dba052c41107ce15842b186030a42150c1fa830b035a0ffa04fc09f000a029235fc23705d11af61b186bb8bd2158235cc3f10af60d822d2c36f0b4a034235ac14301a1153e2a784d68427084c10a84d88a5b192c2968536845308ec11440298052024c06a41a384ca199412c825b0346189a278c44f0d69)) (q (ReplayFast.packedGroup 6 0x846131823904220b82101c46f091901c603a80710629054e1a58153070e0f92092c6650cd21a0a02fc2fb07ce0bb42d085a30b52157c2c086030a8a195c32f833f07f60ffc30c8309024a080c21d848900bd174e1ad859e8ba3115422785d087d7108c17683f10dea0fdc35784a907d6003c048836100060e7c1d1852286bf17a4301836106d20d641ad809906be17460b9859e8a930fc404c80910a9116c61c085b08b6f05341e083e28b630d2c1df859107f2165c1f145a5847605d21fac2090d6d065e034819686570f7c19583e285df05ec17783f4842319940b0824a81db03b4077859e83f308440fc459b87020f72112c225093516660a6816100cd154e1a883e287b70d441ed8482874f05641d383e08a6b10c42a941c7877e136a01fc03f038d12f60308534897305840a684bc890b076422e81f689030a7415185c704ca0962222c34507c90cde25785f30971043e242848081f3043c00b8337014203e4222831e82c713040b185aa8b2f05340334591869a05841f1458787be01fc1ee457b877e1ab22aac3ab099d154e1a5849e8a730efc26b44bd80ce1884201849c87db0e1c0af83e4800300041f64197897a065a27fc4bb0aa5035e13480d6852309a4148448584ca13fa183c431060d11e61348554879b056c23c424b84c6092a1c4c3cd07110ec61e683b086a70f341a94355879a0d521e4c3cd07910f8e1f185d087c30f842e843df87be17421eec3dd0ba10f961f285d082bb05742e8416182c217420a5c14b0ba105360a685d087730ee42e843a7874e17421d2c3a50ba1057e0af85d087070e0c2e84381870217421c3c3870ba10f561ea85d087b30f642e843d787ae17421edc3db0ba10d1e1a385d086a30d442e8434d869a17421a5c34b0ba10f4e1e985d087830f042e843c3878617421dec3bd0ba10eee1dd85d0877f0efc2e84345868a17421d5c3ab0ba1054e0a985d0875b0eb42e843d187a217420acc1590ba110fe1b6862884db0a3411c826c860f08e429c41b183620c1c2cd40d78e1a066c06b860685231214148442f887e1c4c21741cd8a6214ac120824d04e6061c0e682188ad710c4372455582b61932236c30305fd10f60cf8263087a199423645438c2a019a29cc2690cb114d605c81da831f05dc0c744ff89fe0524310452d8bea130228ac2cf09ad049e13181268a1b0db4224450b86ce08e422c836d0931142638680e485570b3c1b3820684f7102c103c4d909ae126438581390586082416382c8830b0ab413e4127851a0aac13d818504961ba4103812689ff120417082b30e1913d6146826c890b11b401d866489071994173448184ca0b8c174823d0cc911f6133846c88f308dc33041fd850e07f223bc1770bf111c61d984d287f311ec15c84dc84eb0fe413a417587f205d2202c4050ba50c3e1fc830e80570fe4015446d8aaa174a0a7c3f9029d10d636c85d288670fe42ee442f8ce6174a216c7030ba510ae37085d288371b4c2e944098d96174a0d1c1a30ba5101e35585d2833b06742e944018802174a0d0c1a10ba5100e23c85d286fb12042e9437b88fa174a1b6c4710ba5067e0cf85d286cf10b42e94331885e174a18ec3f908690c0e21585d2834f0fe40d341a987f206a2180c4090ba50bf620385d285ef100c2e942d187f2120a167c4770ba50b161fc8302857f0fe4242429f87f210ca14cc3f906010a462f285d2851314242d0428585ca0b8c116826e8507021c080423584d20a3411a82e3046e0ab213ac217090909c6155827a81b31c3406c860684db09a411a4261852e1b3a0bac34f00c610c424e86e7087d04f610f8174815b02b409e80d0826704cc0c7424b85d20b8c15a860481570dbc1b680ab05f904061cb81008037006c19882f6816f02dc1be423585d20b840ad82ac83fb130c13a855701d603b42c341db802a1b7a0eac5ab01620c720dfc4b30b9d06ce26c8191841e11220b6c425098105ae1a7849c82c7090429a852f049a09cc0c3816c828f025435a413584f2083c0ef41338af6190a067c6630981031600280170192122a057c1770b81022609480c480bf017c236405389c6175c0298089015e05ac2de40af89ce0224029860b0506079c08182988113033c0298281059a032c05781350bfa075415f827d09b60e5c09985b700ce076c04481bf0469033e30584e700a60a0405781350b62033c2ea824b050a1b341d28260826b1714067c2890b7902be02984e909ce17542e88281075a1bdc057850c819b13042f6864a815f0eec2a1405389c6175c2fe84e90ba20a44259826d026a032c02985d308ee135c26c83b3058a02bc04a85bd06f60eb40a383670ad613041c585a10caa157c36840af88ee135c1d984b306f60d9c26085a10b46157c2f485210c860be432a85cc80a7121c14884b306ae09b409a805309c6032c20783e7098216842d585a30abe16040d98539058a0afc0678095012e17242de837b075a051c03482710766186c06680af03fa0b42057c60307ce103c2598357015e106c27a850b0a3a164426284c70a7611b417883fd02c6183a067c26d052212cc1ab840f07ce13042d081b3057e04d42af85a30bd216ac29385010a721604065866b0be2190c1cd82f30b9a17241bd806909fe04ec16782710766135430d829f019e06442df44ff8bd20f9c1ab805301a2) (q (ReplayFast.packedGroup 6 0xd8c25485ae805b00b410e408f811e02a2177c38307bd0a5604a84f6838f071c27a41f583ea1712042c0e5010a039a025c3a50776012a0cfc3e7033d08ce232829504660ccc2c9427b8b0a060a13cc3b907bd09861a6838a817f0ee405f839907be053407d42358852130203ec3e700f905161a583030971038e0a280e2807f0c7c1dd803e80fb0ffc148857480bf0e94185403f8a2a103c01f807d0b9500fe28a84db0c3e00fc2e684170b9a171c20784b109a2017c11a85ce807f136c15885c90c3e171c1208613047a145420783e709620a7426b84690982067c2d085a30b7e14ac3018431085e09340b78187007d08d625885cd0532105c1bf85a1014e14ac13c422f89621492095c34b05dd01f627484b109a2014c2dd812b0b4617a403e839b074a0eac228831f0af6173c162835706c20bac198847304c20d2c189849b007a0fd4033814b060d04ae09584e309d2139c2eb85d5098212c4109412b845e103c27482130bf901f6109840f0962134416680530b7601f41a585cd00be173c1df812a80fb014c2dd82130962134419b814b08f6135c26c83bb00fa114424d4213859a145420482cf077e0eec0df8451046a09ec2df84c10b56149c05a81870426019c1a8849b044a086c35d85c4866f103c2eb83e107ca0efc13085cf0663017c2e6432386960fb2188c4b9093e0f841de862082cf059c0d4430b87560c7a183c3c307c509861c3826085df052c1f142d18846173215ac2410546155a14fc6230b890a4625d82fb0abe16042a7865684f30a74158824f04821722133c6fb0b91098602985ba84bf08cc2e241db80c2052409b81da8413082426c425b84c618342eb40318682141c0184257889e115429d425588460bba102c39d06c10806102820084971154227842305da0d7a103c409059e12643108206846b102416783670556181424c422788320cda10cc28709861a3432780ec83d70d641cf8360821b0bb41b4855d0ab2146c2f5828f07fe05ec0b9845503d603b408641ff8e120d4a01bc1a1080e00da0fec4130b7d078e1d983e082c70a8c0b141cb8cba167a0e3c227046907162cc83df07ca0f0c24641b988e6112413c84d8836f103c2fd419f896a106423184b5083214420ccc46908e20f82071c19f0662038a0c2c3f90b320f820c1c1870d22067a025c34b07b90126025804902eb09040fe41458b4a1992094c0890b2e0b9a044c16105cd010e131825705ce02240b08129000a00240c181c3038a010a07ec3bd07c1038e13182b50cca181432d40d987760e941f040b5880a0b3c181803785fe0c02010c323071e14ec1da401981de03ac2d94017886a099c01b8637002e00640a280b502ea008400e800a8043006413380d9006e0a4400b816f00420c1c18580e28043006423c826701ce054423e8017028a02d40ba802101b20a441628037037a18140e4829f06260d5418c831b001603f40bf819905660b4410c81e3051a06120bac03704ce06f430281c902ea10c40db80d882eb099c00b82910616036400c816f01c7038c27085e081c7038c2e640d9803200dc13381bd0c0a0724148815f01b20a7c185811982ea0cfc1e583930cca0d441f240d984ce005c00c815f01ce051405a866704ce057c07381ff0496199408c846e8033006406c803704ce06f43028017000e05f40dc830706160e2419f83db0cca19842f6826100b506e601b8267037a18140e48291053e0e1c0dbc639056e177200cc0d9006e099c0de860503920a4400b81b709060064188838906a20a7a0dbc0d904ce005c311818281af13942ea403784aa035a00cc019006d035e133819b0e1a188c06b801704ce00740db81b90c0106f615a825e828b099c0a24199856e099c26d82e70792057a0bac15f067e154c33241458c0e142206bc2670c0e1c3406e401782ea005c0a280d709be177a06bc17501ae179413381bd01ca13841c14175802e051406b85e504ce06f4072830b0bc2178c2728382802f0c2c2eb84e104ce0c2c06b824b038e06642f281bd01ca037411c82e70cca0e0c1ed87070cc2005c12d41458396099c06b85e502ea179c0a283650bb5096e2f6829500b5051612d80d704ce071c2f281bd01ba06640cd81450136002a1b2c1c7030e0a4406b85e504ce06f406e808d06c9096e0de826701ae092c18585e501ba03940ba825b05aa19941b583db0cc2005c311805b0bdb0cd41ae41fd8c9e07f20e5c26701ae17940ba85e7037a092c148825b05aa072c243829e837b071c06b8267007606f424145e780820e1c07241758522035c125830b04ce179c0ba82e7047217720bac66505aa05d42ee45e786d6179406b82670bce199401d838901c9179e31e85e5838e09560cd8254838f035c1258267038e181416a825e84ab02e412a863300cd035e11380d683ff099c17381ff0c0911f6386826708f2189c070443580761994308429188fa0adc21a82910baa137c2eb45dd89ca13842f141c784ce070c06b803b0905052e0ae814b00cd04ae1c181c709ae161c09583de8537079c14d448d869a019a163c58707be0b0e26b84db02570b1c1618217025512260ae834d07c511be1a683e486df0f841ef834b07150d7618c834507c204e41e540b386ba02cc1b74227844e1c3221dc11d002e047a1fdc5c904db16ec2df85cb04da175219fc15f05cd) (ReplayFast.packedGroup 6 0x2d408081230b76043c09480d9059604e409582ff026a04c42e3413588b21434106842a8263067c18e867882530f5c1c3849b093e0c741b64123801e175c25784c10b4617a42e780950cd504060548459099e028417482e5053a014c1cd804b0b7a003c2eb81010b7609bc332825306a2126c24f846906da0c3c1d984af012a13042d085a30b5a17a432884d28203116426780a105ca02d4025800f020102a60888459099e0e6c00785d7095e012c2de84390436188412f80a90b76043c2e3817702460e0c08d41238dae061c0c9842b08da106a08dc3c10c5902a6310812304be086c04a84c10b56168c28085270bd21aa40bb80a90d4206bc1b486c306c60c942d981890b3d044602985be8203043c1c180d908420b2a06cc0a105ca0ab415783510936127c1b684470c5e0c7413f803d0222037a029c23908b2133c00785d700a616ec016839b095e012c2de80950982168c2f4836905da173205ac475032102862cc83d90d65014e0af867080970eb414b858e807f0d2c181843e805b08e429a401f801e175c2578451003e012c029830b099e0a3414b82dd05be0c7c2de85c906420d1401f817709860f8424d85bb076611a426085a10b56168c2d685270bd2180c269802d09e20a9415385b300c70254287405386160d4a025c01f08a20c7c19083ab068a1554377828d0b7a00fc00785d70b760a341408353095e172426184c10b4216b4025829d05aa0b5c0cc849a803309cc34681cf0031012e00785d7095e13042d585270a0205dc025803104b2061c0d7821b09360854094404b8d4e00a410d86c6807f0eac1a983450642003c2eb84af02be0c8c22283e107060f2c1ae81370ade173c2e485cd0b8e11dc176835704820a8c227852d0982026410e85a0803f114400785d7063e0c841d583450aaa1bbc1a98281051a16f42e485bf047214d424f849b0b9a0d9c13a82bf042a0f9c00f85bb00221bfc018c4af0b8e130415182410b4214c415a81d30431007e14f833e801f007c007845f007d003e031800f0062057c00f80d90616003c0298031030a0c8c1e1862100ce126c24f82cf09aa18cc18e4031801e00c403180530b3202840c2804b0786188429a85be8143018c00780530b32036400f830a80c7018c0074031801e00c4031c3510c26136c1e18542806300c4007801f00a6166406c830b009706141f283bf071500c61a5800f00a6166406c842d0b6210cc2dd82cd09a2121c0188063047a127c205804b07a20d4c267828d052e16f427585b9012a13042d085a30bd2180c2e485510a1e095a025c00f003e012a031c00f0b32036400f80670786012e18581848063003c1a580530062012a029c22b0cfd012e0338599060d00c6007834b003e018c0b081c501b20c2a007c00f0096014c1d58345088a02840a58030814311ec104849a80a7007c18f800f0141012e02984b1081e117c225800f0982168c301804b07fe1732025c01f00960c7a057c40f094902861dd83a5058d014e22f801f0a2a0eec18f400f803e02841dd8589001e00c62dd80530b95003e05083d507860efc00782ab040e02d4167840b030e126c112821b0062170405781bf0dad00c6109800f81420efc2e780a1077e10cc1c380cb0766121c2e6864905f6195c2b080a50c0600c4007828e8143007c050834506a20f5c26d84d708f6019c0988399063d02862e580a1003e014c2dd815d00be0f82050c01f00be0b0c1f0401f88e6135c22c847308920f0c23984590366126c11483f5044a15ec00f80b5041a06842da81de803f02841d685bd07a20e6c23984590366126c1e183f500ce01e431882290c4218ac20582250af60b1418e8313003e1b0400381df0b6a09ac07385bb052a0c9a050c47308b206cc24d83c307ea019c039863104521884112862b0af6163c22484d9037204d4164829b0012001c01b8101063a046c0a980a083670f0c22c83510366019a193c5390b9d07d6110817f03e9092e12583ea810b00ec0428564862f08b437682e886130f941b883e285270a4c2de4279874a09e2159c28307c10a7e13485be85230d541724247886205aa0ddc38f03760daa0bcc4550b3d05c6262854680030f9c2d1860302f217a42d085810b4e147434a8697048e06340b883590c8a0c941f7800108ae0c5c2c5422384ca1bb414f870d0566088c1704217842e052a0c5c241031508ce1f283e107720e2a0edc299033907261ed849e8233057c310849503b60f8a03ec15f097a188408c403188220bb41f382fb04660a4403e83270a7e1864018830882cf059c0e441d983b2112200fc01f0d81033625a80cc86c70d6c0488362812f0bcc04b864484670d5c1f382ed052214f20f3c2330b89010e0f38042844b08942e241f983f217121c7c4850b89088611085c481f3079c07c4285850a171209ac1e702690dae34285c4829f053c2e2436588b617121afc54d0b890d5628c85c486a7164c2e2405180a21712027c04f0b89075e0eb85c48447088c2e2405b83ce016a0ecc1d90b890d0622e85c4866f079c233405580aa1712116c22d0b8901660f3805880af079c02b423f83ce08fa0efc1e703bd05a60b485c4866711942e2418183ce06020fbc1f70b8907ee0fd85c4866311842e2417f82fe17120bec17d0b8908c611885c485270a4c2e2421d8a620862054c5e90c06)))) (q (q (ReplayFast.packedGroup 6 0x10a015c0010096008c1c58031001e01841a881610611000e011800f0bae000400883a50062006c2de84af06a60e3400140238002003c2eb84af009600441d283b9073200ac19c80230ab60dfc17c80648047006c0088319074a00c41a9802b06a201641dc839900020bd4025809f008a0a3407b8271024e019c0ee8181008e008c1c24045805600c40228493089600441d2800f0bae012c2dd8001003616f425780bf07b6098c128804880af094402b40458002012c00d801107720e941cc8031099e0a3402282f900560ce400785d7095e01961688057898216a42a286890b9901161bf80450ab500ae00883a507720e64000804b006208cc0a6859902c2188403280570896133c015819d05be04942ad830e80af015c000804b003616f400785d7095e01242dd406580ae00c40008011074a012c119814d0c42003c2eb85bb003616f4257849f0896012202bc00100220e9402582330062102c20784b880930254021c4c10b4617a4301802d8dea1732015c49f09360c74201400180220e941a580010772166a000c011074a00c400785d7009616ec00d85bd095e0d4c243802b005a133c14680430b7e17240bb84c30001010e1a5803100220e9418183108057012402b834b009600441d2803106a6003c11c8431087a038c015819b0085015e00785d7095e015c28985170abe16a426085c7069600441d28031009616ec2e7840f0a6e05140f1405780ae06ac1a5830500220e9400785d7009616ec00d85bd012a173c2e384af016202b4068813b027e0f841d985370ace158429785e90be2003401a85030a0a0aa41214057809616ec00d85bd012a034c2e780b10b8d0126225804b00220e94018835300ae01241b74057801e175c02585bb00220e94018835308960c1400d85bd095e0ecc1288095098216842d1855f0bd2180c36e85cf0b7e07f4179835700a71a5c055404983fa051200dc00f0bae12bc0258011074a00c41a98319052e0564267844b00a60d2c1f283e107020ecc1de83970c42012408e811f05ca006c07c86770422015c17c807103fa0c0a02bc5cf04a2033c290405380220e94018829702b2015c267804b06a60c64007823306a2124c02482e5072e03d407880f30cca0dbc16580c304de076c1bf404b80220e940188353001e057c191804b070612dc17f8053052e133c02b844b04d2036c08e8397074e124424782f7081e13042d1860308260ffc2e1405380a616f202bc03100220e9426782e90c42124c07e405380220e94018800f00960e0c25b832301960d4c166838d0bae121c2e68003051a09b42678177089617e2025c011074a00c4191815f06a60e3418c800f0bae09e41f283df096e0d441de83970c4201242de804b05ca0ab4001404b80220e94018835302be0c8c13c83df06320f941a88397009216f400784b7071a175c14680038b92173c2e684c306ae0bb421184c10a5a168c04c80910bd2180c28e80030dfa0fac227852280930a5c08f843b00ad01161bf863f018203ea01fc35705da0fdc2bf857d0a5213f42f886fd06c20264048810703e200de0e881d30b3d00460088031801e175c27185ca803f17a4301824a8003103c26084a50b42168c22785e900c6000200cc17b0ba1004e0a583830175004600982510021004e009850b0b12004c28582390022102c24f8345063d004e2078011803e10e422c804b0b7a014c140828d0dda004c2dd8019006e00b411c800f0bae12bc2e485cd012a130c1f3810d00220e6c1d1803104c613fc2e7812506a20584044849b07c20f9414e846907660dd4269827b04b900de00785d70b76006402986ed051a12bc02585bd0872121c2df85c90982130c2d085a30bd2018c0bb80018982168c30185e907ce104c04b80010d6205e2013c17702ad006602986ed001e175c257804b0b7a142c01f84c10b4617a430185bf0b9a02540bb85948027007c029828d0502003c2eb84af08b2004c286850b06da00641a880270706068c106841b092a046c033820f0b8e172424084c3006d009e00c8351007e0bfc0134037839a15da013c50b034604d200cc50b00a61bb422c803f03020db4286828d0502003c2eb843f09360b74115811903be0e0c01b85c7095e172426181628027057c00f804b00a61bb4146828108b20c6c00785d7008a0e0c00c834b0b6e0f8c310849b08ea019c2b4801300b500662de829900ca171c06582cd0b9a028421c848707f6090415182ed00fa15d42bf857d0af214c429482b50092029400c817b02ea086419e80268033090415182b50092029417684c303e600640ba821900de009e1d1832880330bb404c84f3021a009c1d18018814b0bb426181e908aa086400c8099004e13ca03ec2ed07ce090426184af051e09541ff817303d2115415a8533057a147c0f585d280cb099405e80b701c200540514045803e02a405a80170b7e003c2eb84af0b9e173417d8045014e029432f4045803e116402580a9002e099405a800f00fa057c0228621063a0722022c265002e019403081bd034e002400380450d0102d6132801702be012c007834b070e0c2403280b9037a038400a8625034d02a606585c7001e175c029828d015212bc166848707f6173c261824106ae0f9c14484c08153171c050c2270b91014e02585bd08b2003c267839b00a6044405480a105ca) (q (ReplayFast.packedGroup 6 0x30c16d800b099e161c1f0844b06820e0403a870501ea013c04a86990085013e08e868f0055002e02f809d003a031405d829d0dda08b4134826302220e941d585c9013e03fc264804f024a1a6426085c70b420904295824f014e002c18f405f8dda09a4131808b050a166402f84cf06660d040788061063d017e376815501b6034402f408b8dda09a413180bb018a007416d80c70296027c054809704d21bb405d801d05b6052c04f8263018a031c1d280ff00be0d04027800b8116028400540a9803a031405d86ed00c202a407f81510d36133a0a8c6ed0992022c027805f03b2002a0a5c1110296025e2c3826107c10196000812900ca02dc1328015013a16ec1d98097005f16fc2ea802f0b9d025e09480b701be049c00a86ed02a205542cc84cf01a20ccc18f406580ca027404b826e82ab03641e98290812f019407885c702520194071809701f2036434c800102a6057c0a88159027e02f402f8067027213042e785cd00961bc409b85a2812f04a4032800102be0544172820b047e056409f805f0272133c22585cd012e16fa0a8c1290dda0b941aa811b81b203c2032c26f02520b6c08d815100ca000c1c180390656171c0ac80d3063d01962e38129003a054403282ff000210dc08d815301760a740ac82f708d205542e4415d865a0cda0a8c1290002054c05d815082b3012c122829e823704a4000815305a60b6416d801d01760a742e4815100ca10dc2e38159070600e409583e300ea13241bc81f90532100408d415981e611a40aac2ff0d32130412085a10a5609340c385bf033e0bf20a8c29d0766011c05481510b8d054e20e85d482a3172412086990b9e13042d0852b0abe0934290818705f216fc31a8300829b05841e683e101120cd402d4125883a04942ea414b80a20474141802a810b0b8c170814d0c39014e1348084805f12cc21284c10b46180c2d585270b42157c0bb821f08a604f401783f30952014a092c40b081e04920a2c3810b2102e605c856e827f034c0714139869a0fb203fc01d00fd04de17683570bd2180c32181eb0dfa152209ac041070e158c2f3413185f6105202ec2350b4617a430183ea8067114c0bb8425096613042fc84130b56168c2d385270bd2180c2a581b509e20fdc34b800d00661134276839f01221b0a019c5050b1a00cc02e806d040504ae023803907be085c07840538966109405780528253172c273804a819f033c08a410d816e098c334859881eb001c0f281f480070e940af800280ab097c1b281f703f6075c087810d01ea014402a806705ca19bc005412780c20052055c469033e02aa092c0ab093a0d4403d411f820e019a076c1610d7d039e11b801c808b0e0c02240e1869e126a06fc0b701c5037605b80b301c501ee00e807a819b167c07684c70d19032606c8604813b011c078402f805e19ec27c8426813708f4173407f80f6038c17380bd047d01ee05580e280af02dc173402386ae0e1c011806507ca02341d9839b0d7a1a7a022c04707c500e602380f280630904066401d818a030c0334005800a00e40e1801d01ce03741c180c8805b15e415e82d10059005605b80f08013011405580e3018a18840618067023e02dc05d829d01e6002406082ff05ee0c0420581870d32171c26085a10a56099a004c0450156038c06286210186019c00a831f0002011405580e3018a03cc1e480b70c42030c03380150012047c28584590b1e04d4018849b02060dcc1bb840b00f601fc174826f01be023404e809b001607642e685bf05da05dc2504009808a02ac07180c50c42030c03380b7024a0d9c0048015023e0c7c22c813509360be419c869900ad005622f8349093500260928367008a02ac07182d705a603e406286210186019c08f80f3076602dc14e80c105fe005400481a506010056205800101920e242e781bf0b8e13042d0852b0abe06b42dd80e1002a028a092c0450156038c062862109961262007c0f9001e133a091c26902020ba207bc0f901ee133a090c39b074203e4267411f860605aa08ec0510225046e06980f30602011c17f4119876603c208bc2290c11045605a80e28207040c1d840a38206028a02dc10300b503fe08180fe81f7040c07d409f8206027a089c11f0b7904461d685bc80a301442de410f822a16f2086c1170b79015602a85bc813b02742de410782aa16f2080c1510b7903f614585bc81f30a5c2de409b813616f207bc3af0b7903d608985bc81e7135c2eb40f189b6175a071c4d90bad036e26e85d681b30f0c2eb40d386f6175a068c47f0bad033e16085d6818b0aec2eb40c38572175a060c3c50bad02fe1e385d6817b0df42eb40bb8562175a05bc2b70bad02d623d85d6816711cc2eb40ab859e175a054c4d50bad0296143810c814305f40dd4097896a11da044c0170189006e262801a80fb0d6410240718476091a037c31b03cd01ae25f80b280cb0e1c24440618776175a027c0610442013c0bf81fa80b301ac186404b80021752023c3bf0bad01162708000807b13ec2d984ef03a60924320403183fe125a011c387004500ae09085bc804700f40ae80e68037113c2204011869e1c3a007c3a90b79000e1dc82ee8003003c2eb804b0b7600441d28031095e006c2de80950002008c1c582ff0056000c14682ad099e112c13e839707ba124424782f7081e) (ReplayFast.packedGroup 6 0x126400f80e28037000c00385bf003309a418b835f02b6007200bc29d032e0072008c3310021003e01080170356000c003800109ca0a4c2ea833104be03dc007801904de037418f40178002008400180070b7e0a4c12d84e5045a0a4c2ea833106a6004c00b801b02d20144087801d0509006e149822d00360062010c0030002002400080d7000600ac080800705260cc412f80f7001e0b9418f801d01661c2c00fc02d0639006e02a80b303810046181801100f5001e00380030002002600480d680330b8417481070039001e258840f000e0f9c0018001003206ac0bb85bb09ca05b42ea81fd036e16842d585a30896115422785810a02149c2f4801b028600a400f85c701be11a41fe818d074202541b181ca803f05dc0d8802f0b99006e07b800f063e02cc0718027005a173200cc0030b7e12c420784c10b42160400c80b704c6037c234818304b1006600084b1000e000c00c85bb081e13042d5851b0286171c00d844b003e172405d828d0e02133c0748095073604240f6810a803f12c420784c10b5215c42d185e90b5614042d0852b0d26050c1d086eb028e02542fb806301aa0bcc12b800a8037000400180070032171c25885bb081e13042d485710b46180c2f485ab0a02050c1ca817302f602541d086eb028e0d8c32e80d5015a13b400540198b7616fc06b82390032005c00d85c8803308e4258840f0982168c2f4844b0242007c20f84310b9a055c176807d0031006e07c82390962103c26085a30c06096c2e383e7072a0fc41ff817302f60bac17885cd0862007c228838d0036038c038801c803712c420784c10b5614042d0858107ce11a4247822f00360be42cf8315004a023a00fc0f7001e1264059831e802f02ec07e80cf05ca03c4096811e8027030c08a4007800213940038013004e1732009c003000e032c1668001004617342df83fb002e171c12082870962103c1f383a105da007c01085830a82004c22a844f014a024404c80190b3e00dc147819502ca15fa011c02b0b7d001e00084e50006001c01880230ba900c600185d50b8e00be0558177015e112c071802d818a007431080e0800f001c2df4023804602d406f402384ca02dc386809b0172019a003c00101ae0004001802b008209a400b82390862008c2b5800702ce04ec0a4816f016a045c24c80db0672112c1d983950afa15c41d083ce8057040413480f905c6039c0914023847210c400382e680430d640f584c70959004e17683a107ce0ffc35c85750afe15f42bc84a706b20d6c298852909fa191c04c8021006e09dc1398013020a03ac100817303de016401e4021809a0cec194401383e2041413b400b8a0a15b401a83b700da0f3a003c61702cd001627280008007172c27480018252000400580210baa008c07c8003000a04ec2cc810d05ae0274022840d0bb202542e385cf03aa1302002c1290016008400380050005001e00a80c900ad001600280010baa008c3768453051a03e414e801d05aa1a64027804700ba05142e64003825200842dd800b02be000c002c04305cd000e094800b004216ec0af8017004603e406280c305aa00ac0018047070619b400980390656028c18f8007000a06a4069402b8252002c010800102a6008c16a801d018a0a742dd80170d32071c07c85c90baa057c18b8453026a173c2e68131005600b40a680f3068e034c18f839901f604bc043848a805b114c2e681370ac2005c0af80530b8e090401d83b307aa01ac34f8083014e0224245805b011a0c8401681330ca614cc0b9817b07d20332015c01702be014c1eb83d10299008e076801d00610086000812900421bb4019809d005600541d98023005e16ea011c00b005604a40af8057002a036406f820b00ce01e4040800102a60ecc0938033013a008414680f90b921bb414085bf0baa1bc42e7817706ae008c09c85cd031e00fc2f5839f098e03bc1c84023813a173c00085d5037e0eac1e8831f01ca04fc053813100461732022c0bd01c500ae015812900420004019809d0dda0464017402b8252002c01985bb02be0b9c10d8021000203e4376802b0b8e01fc2df85d50de215ca019c12900420a342e486ed00020a7405b801d00d2054c34c8033098216842d5852b0a4e16fc2e385d5027a062a019c5bb00660e0c266812a806716fc07c86ed0002173c2ea821f006500860058129004200c604280e2804304a405d801d02c2002c174808100e6008411885c9016e0a7400081530d3200ac018804707c60e0402484530ba900ae040812902c216ec0228001025208c410d85cf0b7e00cc2ea4021822200ac1598112801704a400582d3013a0a3403280f90b920b7413485bb04c6000404a804f02a61a6426085a10b46171c2e7855f0bd2090415080b106ae1a7c0b880208087046c302400b8252002c04e806504d216ec131800102a61a6426085a10abe171c2e781190a6d002e0948065001609a42dd826300020a7405d82db05b2010c267804f008e00e41f0844302b9013e09280310b91010e094801d00d20b6405d829d00ca09a42dd8263000217541cd8111074a0eac2e48095008600e409286990982171c2d085a3063e14ac2c085e90c0610e406980630d26024c1f3846b0b65010e09280318b8e00c42e7400b8252019413485bb04c60004376805f008e027405d80c5003a))) (q (ReplayFast.packedGroup 2 0x171a005c00700061bb4005825b0b7d002e000800300121a641d083e7081e13042d085ab0b4616a429585810a0217a42b883630b76171c04a8143052a0354375859d015a17fc32e800d0956002c00b84ed01c606543454019800e000c00082230032006c2e38009000b001c001819f000a11a42ea833104be) (q (ReplayFast.packedGroup 1 0x1405b85bb002a128c0a085cd0b9e139406080bf0baa0044310835300260b94081806700ee01bc1a1832f03c2053a002c0010016000c00481ab000a) (ReplayFast.packedGroup 0 0x109be012c2708001801e006400584250356000400380030dda)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2218846 : (runProg 5 (evenMask 217) (s2218846,get4 s2218846 0) p2218846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h44 h60 h64 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have good : Claims4 f s2218846 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1146 7),Z2639,(R u1 Z15 1)⟩,⟨(R u71 Z370 71),Z1500,Z2850,(R u71 Z370 71)⟩,⟨(R Z651 u69 69),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3339,(R Z651 u69 69)⟩,⟨(R (R Z912 u90 90) u114 114),Z2254,Z3784,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1209,(R u50 Z2660 50),(R u65 Z71 65)⟩,⟨(R (R Z490 u90 90) u106 106),Z1565,(R u57 Z2920 57),(R (R Z490 u90 90) u106 106)⟩,⟨Z704,Z1905,Z3486,Z704⟩,⟨Z958,(R u42 Z2342 42),Z3858,Z958⟩⟩,⟨⟨Z187,(R u57 Z1248 57),Z2722,Z187⟩,⟨Z538,Z1594,(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),Z538⟩,⟨Z770,(R Z2035 u39 39),Z3653,Z770⟩,⟨Z1011,Z2415,Z3984,Z1011⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1393 u89 89) u123 123),(R u126 Z2794 126),(R u71 Z320 71)⟩,⟨Z595,(R Z1654 u128 128),(R u64 (R u60 Z3270 60) 64),Z595⟩,⟨Z804,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3718,Z804⟩,⟨(R Z1072 u69 69),(R Z2485 u128 128),Z4146,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),(R (R Z2646 u113 113) u123 123),(R u65 Z31 65)⟩,⟨(R u65 Z424 65),Z1514,Z2862,(R u65 Z424 65)⟩,⟨Z674,(R Z1839 u44 44),Z3382,Z674⟩,⟨Z918,(R (R Z2270 u106 106) u124 124),Z3801,Z918⟩⟩,⟨⟨Z155,Z1215,(R u60 Z2664 60),Z155⟩,⟨Z496,Z1571,(R u57 Z2926 57),Z496⟩,⟨(R u71 Z736 71),Z1931,Z3534,(R u71 Z736 71)⟩,⟨(R Z969 u67 67),(R u126 Z2365 126),Z3863,(R Z969 u67 67)⟩⟩,⟨⟨Z261,(R u57 Z1254 57),(R (R Z2748 u113 113) u125 125),Z261⟩,⟨(R Z545 u67 67),Z1600,(R u126 (R u122 Z3201 122) 126),(R Z545 u67 67)⟩,⟨Z790,Z2053,Z3665,Z790⟩,⟨Z1021,(R Z2430 u103 103),(R (R Z4018 u26 26) u90 90),Z1021⟩⟩,⟨⟨Z334,Z1437,Z2806,Z334⟩,⟨Z599,(R Z1658 u128 128),(R u64 (R u60 Z3283 60) 64),Z599⟩,⟨(R u65 Z843 65),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3733,(R u65 Z843 65)⟩,⟨Z1083,(R u57 (R u50 Z2493 50) 57),Z1083,Z1083⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1171 71),(R u50 Z2650 50),Z61⟩,⟨(R u42 Z447 42),(R u126 Z1536 126),Z2897,(R u42 Z447 42)⟩,⟨Z685,Z1861,Z3390,Z685⟩,⟨Z924,Z2299,Z3825,Z924⟩⟩,⟨⟨(R Z162 u3 3),Z1222,Z2692,(R Z162 u3 3)⟩,⟨Z503,Z1583,(R u60 (R u57 Z3001 57) 60),Z503⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),Z3589,(R u71 Z745 71)⟩,⟨(R Z994 u28 28),(R Z2377 u106 106),Z3875,(R Z994 u28 28)⟩⟩,⟨⟨Z287,(R Z1366 u28 28),(R u50 Z2765 50),Z287⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1627 u28 28),Z3211,(R (R Z569 u28 28) u44 44)⟩,⟨Z796,Z2057,Z3696,Z796⟩,⟨Z1028,Z2462,(R (R Z4027 u26 26) u90 90),Z1028⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1446 u90 90) u124 124),Z2833,(R u71 Z361 71)⟩,⟨Z629,(R u50 (R u42 Z1729 42) 50),Z3322,Z629⟩,⟨(R u50 Z868 50),(R Z2194 u44 44),Z3762,(R u50 Z868 50)⟩,⟨Z1101,(R (R u50 Z2562 50) u58 58),Z1101,Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1177,(R u60 Z2656 60),(R u65 Z67 65)⟩,⟨(R u42 Z458 42),(R u126 Z1546 126),(R Z2907 u128 128),(R u42 Z458 42)⟩,⟨Z697,(R u101 Z1891 101),Z3439,Z697⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3835,Z945⟩⟩,⟨⟨Z181,Z1226,Z2700,Z181⟩,⟨Z525,Z1588,(R u57 Z3012 57),Z525⟩,⟨(R u71 Z751 71),Z2011,Z3619,(R u71 Z751 71)⟩,⟨Z1000,Z2409,Z3888,Z1000⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1389 u89 89) u123 123),(R u126 Z2781 126),(R Z297 u69 69)⟩,⟨Z579,Z1637,(R (R (R Z3259 u123 123) u125 125) u128 128),Z579⟩,⟨Z800,(R u57 (R u42 Z2070 42) 57),Z3712,Z800⟩,⟨Z1056,Z2476,Z4042,Z1056⟩⟩,⟨⟨(R u71 Z366 71),Z1475,Z2839,(R u71 Z366 71)⟩,⟨Z644,Z1765,Z3335,Z644⟩,⟨(R u50 Z880 50),(R (R Z2217 u105 105) u123 123),Z3778,(R u50 Z880 50)⟩,⟨Z1126,Z2594,Z1126,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1148 7),(R (R Z2641 u113 113) u123 123),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z386,Z1502,(R Z2853 u103 103),Z386⟩,⟨Z652,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3351,Z652⟩,⟨(R (R Z915 u90 90) u114 114),Z2256,Z3786,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z87,Z1210,(R u60 (R u50 Z2661 50) 60),Z87⟩,⟨(R (R Z491 u90 90) u106 106),Z1566,(R u57 Z2921 57),(R (R Z491 u90 90) u106 106)⟩,⟨Z705,(R u37 Z1910 37),Z3509,Z705⟩,⟨Z961,(R u42 Z2347 42),Z3859,Z961⟩⟩,⟨⟨(R Z189 u67 67),(R u57 Z1250 57),(R u101 Z2729 101),(R Z189 u67 67)⟩,⟨(R Z540 u67 67),Z1595,(R u57 Z3118 57),(R Z540 u67 67)⟩,⟨Z771,Z2049,Z3656,Z771⟩,⟨Z1017,Z2418,Z3987,Z1017⟩⟩,⟨⟨(R u71 Z321 71),Z1425,Z2795,(R u71 Z321 71)⟩,⟨Z596,(R Z1655 u128 128),(R u64 (R u60 Z3271 60) 64),Z596⟩,⟨(R u1 Z814 1),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3721,(R u1 Z814 1)⟩,⟨(R Z1074 u69 69),(R Z2486 u128 128),Z4164,(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1165 71),Z2647,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z436 u89 89) u105 105),Z1529,(R u64 Z2867 64),(R (R Z436 u89 89) u105 105)⟩,⟨Z675,(R Z1842 u44 44),Z3384,Z675⟩,⟨Z919,(R (R Z2273 u106 106) u124 124),Z3816,Z919⟩⟩,⟨⟨Z156,Z1217,Z2679,Z156⟩,⟨Z497,Z1580,(R u57 Z2928 57),Z497⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),Z3572,(R u71 Z739 71)⟩,⟨Z970,(R u126 Z2369 126),Z3864,Z970⟩⟩,⟨⟨Z264,(R Z1362 u28 28),Z2753,Z264⟩,⟨Z546,Z1605,(R u126 (R u122 Z3202 122) 126),Z546⟩,⟨Z791,Z2054,Z3668,Z791⟩,⟨Z1022,(R Z2434 u103 103),(R (R Z4019 u26 26) u90 90),Z1022⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1442 u90 90) u124 124),Z2813,(R u7 Z340 7)⟩,⟨Z602,Z1712,(R u64 (R Z3288 u62 62) 64),Z602⟩,⟨(R u65 Z849 65),Z2170,Z3738,(R u65 Z849 65)⟩,⟨Z1095,(R u57 (R u50 Z2497 50) 57),Z1095,Z1095⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1172 71),(R u50 Z2651 50),(R u65 Z62 65)⟩,⟨Z451,Z1540,Z2901,Z451⟩,⟨Z687,Z1866,Z3432,Z687⟩,⟨Z926,(R u101 Z2304 101),Z3829,Z926⟩⟩,⟨⟨(R Z163 u3 3),Z1223,(R (R Z2694 u114 114) u124 124),(R Z163 u3 3)⟩,⟨Z509,Z1584,(R u60 (R u57 Z3002 57) 60),Z509⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),Z3593,(R u71 Z746 71)⟩,⟨(R Z995 u28 28),Z2382,Z3880,(R Z995 u28 28)⟩⟩,⟨⟨Z288,Z1373,(R u50 Z2766 50),Z288⟩,⟨(R (R Z570 u28 28) u44 44),Z1633,Z3237,(R (R Z570 u28 28) u44 44)⟩,⟨Z797,(R Z2059 u103 103),Z3707,Z797⟩,⟨Z1032,Z2465,(R (R Z4029 u26 26) u90 90),Z1032⟩⟩,⟨⟨(R u71 Z363 71),Z1469,Z2834,(R u71 Z363 71)⟩,⟨Z632,(R u50 (R u42 Z1732 42) 50),Z3327,Z632⟩,⟨(R u50 Z871 50),Z2201,Z3763,(R u50 Z871 50)⟩,⟨Z1102,(R (R u50 Z2563 50) u58 58),Z1102,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1182,Z2657,(R u65 Z68 65)⟩,⟨Z467,(R Z1547 u90 90),(R Z2909 u128 128),Z467⟩,⟨Z700,(R u101 Z1892 101),Z3458,Z700⟩,⟨Z948,Z2329,Z3837,Z948⟩⟩,⟨⟨Z184,Z1227,(R u37 Z2703 37),Z184⟩,⟨Z526,Z1589,(R u57 Z3013 57),Z526⟩,⟨Z758,Z2022,Z3620,Z758⟩,⟨Z1001,Z2411,(R (R Z3942 u26 26) u90 90),Z1001⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1390 u89 89) u123 123),Z2783,(R Z298 u69 69)⟩,⟨Z588,Z1638,(R (R (R Z3260 u123 123) u125 125) u128 128),Z588⟩,⟨Z801,(R u57 (R u42 Z2074 42) 57),Z3713,Z801⟩,⟨Z1058,Z2479,Z4110,Z1058⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1495 u89 89) u125 125),Z2841,(R u71 Z367 71)⟩,⟨(R Z646 u69 69),Z1773,Z3336,(R Z646 u69 69)⟩,⟨(R u50 Z883 50),(R (R Z2219 u105 105) u123 123),Z3780,(R u50 Z883 50)⟩,⟨Z1128,Z2615,Z1128,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1149 7),(R (R Z2642 u113 113) u123 123),(R u65 Z21 65)⟩,⟨(R u65 Z415 65),Z1503,(R Z2858 u103 103),(R u65 Z415 65)⟩,⟨Z657,Z1818,Z3352,Z657⟩,⟨(R (R Z916 u90 90) u114 114),Z2258,Z3787,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z141,Z1212,(R u60 (R u50 Z2662 50) 60),Z141⟩,⟨(R (R Z492 u90 90) u106 106),Z1568,(R u57 Z2922 57),(R (R Z492 u90 90) u106 106)⟩,⟨(R u7 Z723 7),(R u37 Z1911 37),Z3512,(R u7 Z723 7)⟩,⟨(R Z964 u67 67),(R u126 Z2358 126),Z3861,(R Z964 u67 67)⟩⟩,⟨⟨(R Z190 u67 67),(R u57 Z1251 57),(R u101 Z2736 101),(R Z190 u67 67)⟩,⟨(R Z541 u67 67),Z1597,(R u57 Z3123 57),(R Z541 u67 67)⟩,⟨Z785,Z2051,Z3658,Z785⟩,⟨Z1018,Z2420,(R (R Z3999 u26 26) u90 90),Z1018⟩⟩,⟨⟨(R u71 Z330 71),Z1426,(R u126 Z2799 126),(R u71 Z330 71)⟩,⟨Z597,(R Z1656 u128 128),(R u64 (R u60 Z3281 60) 64),Z597⟩,⟨Z833,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3722,Z833⟩,⟨(R Z1075 u69 69),(R Z2487 u128 128),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),(R u50 Z2648 50),(R u1 Z39 1)⟩,⟨Z440,(R u126 Z1530 126),Z2882,Z440⟩,⟨Z677,(R Z1844 u44 44),Z3385,Z677⟩,⟨Z921,Z2276,Z3820,Z921⟩⟩,⟨⟨Z158,Z1219,Z2680,Z158⟩,⟨Z499,Z1581,(R (R u57 Z2929 57) u58 58),Z499⟩,⟨(R u71 Z740 71),(R u101 Z1934 101),Z3578,(R u71 Z740 71)⟩,⟨Z973,(R u126 Z2371 126),Z3866,Z973⟩⟩,⟨⟨Z267,(R Z1363 u28 28),(R u50 Z2754 50),Z267⟩,⟨Z547,Z1606,(R u126 (R u122 Z3203 122) 126),Z547⟩,⟨Z794,Z2055,Z3670,Z794⟩,⟨Z1023,Z2435,(R (R Z4022 u26 26) u90 90),Z1023⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1443 u90 90) u124 124),(R Z2830 u39 39),(R u7 Z341 7)⟩,⟨Z605,(R u50 (R u42 Z1726 42) 50),Z3319,Z605⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2191 u44 44),Z3752,(R (R Z859 u89 89) u113 113)⟩,⟨Z1096,(R u57 Z2499 57),Z1096,Z1096⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1174 71),Z2653,(R u65 Z63 65)⟩,⟨(R u42 Z453 42),(R u126 Z1541 126),Z2904,(R u42 Z453 42)⟩,⟨Z693,Z1867,Z3433,Z693⟩,⟨Z932,(R u101 Z2311 101),Z3830,Z932⟩⟩,⟨⟨(R Z164 u3 3),Z1224,(R (R Z2697 u114 114) u124 124),(R Z164 u3 3)⟩,⟨Z522,Z1585,(R u60 (R u57 Z3003 57) 60),Z522⟩,⟨(R u71 Z748 71),(R u101 Z1940 101),Z3596,(R u71 Z748 71)⟩,⟨(R Z996 u28 28),(R Z2406 u39 39),Z3881,(R Z996 u28 28)⟩⟩,⟨⟨Z290,Z1384,(R u50 Z2772 50),Z290⟩,⟨(R (R Z572 u28 28) u44 44),Z1634,Z3257,(R (R Z572 u28 28) u44 44)⟩,⟨Z798,(R Z2061 u103 103),Z3708,Z798⟩,⟨Z1051,Z2466,(R (R Z4030 u26 26) u90 90),Z1051⟩⟩,⟨⟨(R u71 Z364 71),Z1470,Z2836,(R u71 Z364 71)⟩,⟨Z635,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3328,Z635⟩,⟨Z876,Z2203,Z3775,Z876⟩,⟨Z1123,(R (R u50 Z2565 50) u58 58),Z1123,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1194,(R u60 (R u50 Z2658 50) 60),(R u65 Z69 65)⟩,⟨Z477,Z1553,(R Z2910 u128 128),Z477⟩,⟨Z701,(R u101 Z1901 101),Z3477,Z701⟩,⟨Z950,(R u42 Z2330 42),Z3840,Z950⟩⟩,⟨⟨Z185,Z1228,(R u37 Z2712 37),Z185⟩,⟨Z529,Z1590,(R u57 Z3014 57),Z529⟩,⟨Z759,Z2024,Z3651,Z759⟩,⟨Z1002,Z2412,(R (R Z3962 u26 26) u90 90),Z1002⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1391 u89 89) u123 123),(R u126 Z2788 126),(R u7 Z305 7)⟩,⟨Z593,Z1643,(R (R Z3262 u123 123) u128 128),Z593⟩,⟨Z802,(R u57 Z2080 57),Z3715,Z802⟩,⟨Z1060,(R Z2482 u128 128),Z4142,Z1060⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1496 u89 89) u125 125),Z2843,(R u71 Z368 71)⟩,⟨(R Z647 u69 69),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3337,(R Z647 u69 69)⟩,⟨Z891,(R (R Z2220 u105 105) u123 123),Z3782,Z891⟩,⟨(R u7 Z1135 7),Z2616,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1158 71),(R (R Z2644 u113 113) u123 123),(R u65 Z22 65)⟩,⟨(R u65 Z418 65),Z1508,Z2859,(R u65 Z418 65)⟩,⟨Z670,Z1822,Z3359,Z670⟩,⟨Z917,Z2267,Z3789,Z917⟩⟩,⟨⟨Z154,Z1213,(R u50 Z2663 50),Z154⟩,⟨Z493,Z1569,(R u57 Z2924 57),Z493⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),Z3515,(R u71 Z733 71)⟩,⟨(R Z966 u67 67),Z2359,Z3862,(R Z966 u67 67)⟩⟩,⟨⟨(R Z192 u67 67),(R u57 Z1253 57),(R u101 Z2742 101),(R Z192 u67 67)⟩,⟨(R Z544 u67 67),Z1598,(R u57 Z3124 57),(R Z544 u67 67)⟩,⟨Z788,Z2052,Z3663,Z788⟩,⟨Z1019,Z2427,(R (R Z4017 u26 26) u90 90),Z1019⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1428,(R Z2802 u114 114),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z598,(R Z1657 u128 128),(R u64 (R u60 Z3282 60) 64),Z598⟩,⟨(R u65 Z840 65),(R (R u42 Z2142 42) u58 58),Z3724,(R u65 Z840 65)⟩,⟨Z1076,(R u57 (R u50 Z2490 50) 57),Z1076,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1169 71),(R u60 (R u50 Z2649 50) 60),(R u1 Z43 1)⟩,⟨(R u42 Z444 42),(R u126 Z1535 126),Z2888,(R u42 Z444 42)⟩,⟨Z683,Z1852,Z3388,Z683⟩,⟨Z922,(R u37 Z2278 37),Z3824,Z922⟩⟩,⟨⟨Z161,Z1220,Z2683,Z161⟩,⟨Z500,Z1582,(R u60 (R u57 Z3000 57) 60),Z500⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),Z3579,(R u71 Z742 71)⟩,⟨(R Z992 u28 28),(R u126 Z2375 126),Z3868,(R Z992 u28 28)⟩⟩,⟨⟨Z285,(R Z1364 u28 28),(R u50 Z2760 50),Z285⟩,⟨Z551,(R u64 Z1626 64),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z551⟩,⟨Z795,Z2056,Z3674,Z795⟩,⟨Z1025,(R Z2457 u44 44),(R (R Z4026 u26 26) u90 90),Z1025⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1444 u90 90) u124 124),(R Z2832 u39 39),(R u7 Z344 7)⟩,⟨Z609,(R u50 Z1728 50),Z3321,Z609⟩,⟨Z864,(R Z2193 u44 44),Z3756,Z864⟩,⟨Z1100,(R u57 Z2503 57),Z1100,Z1100⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1175 71),(R u60 Z2655 60),(R u65 Z66 65)⟩,⟨(R u42 Z455 42),(R u126 Z1542 126),(R Z2906 u128 128),(R u42 Z455 42)⟩,⟨Z696,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3437,Z696⟩,⟨Z935,(R u101 Z2317 101),Z3833,Z935⟩⟩,⟨⟨Z179,Z1225,(R (R Z2699 u114 114) u124 124),Z179⟩,⟨Z523,Z1586,(R u57 Z3011 57),Z523⟩,⟨(R u71 Z749 71),(R u101 Z1941 101),Z3613,(R u71 Z749 71)⟩,⟨Z997,(R Z2408 u39 39),Z3883,Z997⟩⟩,⟨⟨(R Z296 u69 69),(R Z1388 u89 89),(R Z2777 u62 62),(R Z296 u69 69)⟩,⟨Z577,Z1635,(R (R (R Z3258 u123 123) u125 125) u128 128),Z577⟩,⟨Z799,(R u57 (R u42 Z2067 42) 57),Z3710,Z799⟩,⟨Z1053,Z2472,(R (R Z4033 u26 26) u90 90),Z1053⟩⟩,⟨⟨(R u71 Z365 71),Z1472,Z2837,(R u71 Z365 71)⟩,⟨Z641,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3331,Z641⟩,⟨(R u50 Z877 50),Z2214,Z3776,(R u50 Z877 50)⟩,⟨Z1124,(R (R u50 Z2567 50) u58 58),Z1124,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1195,(R u50 Z2659 50),(R u65 Z70 65)⟩,⟨(R (R Z489 u90 90) u106 106),Z1554,(R Z2911 u128 128),(R (R Z489 u90 90) u106 106)⟩,⟨Z702,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3483,Z702⟩,⟨Z952,(R u42 Z2336 42),Z3854,Z952⟩⟩,⟨⟨Z186,Z1231,(R u37 Z2716 37),Z186⟩,⟨Z535,Z1592,(R u57 Z3015 57),Z535⟩,⟨Z769,Z2029,Z3652,Z769⟩,⟨Z1005,Z2414,(R (R Z3981 u26 26) u90 90),Z1005⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1392 u123 123),(R u126 Z2793 126),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z594,Z1644,(R u64 (R u60 Z3269 60) 64),Z594⟩,⟨Z803,(R u42 Z2126 42),Z3716,Z803⟩,⟨(R Z1070 u69 69),(R Z2484 u128 128),Z4143,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1498 u89 89) u125 125),Z2847,(R u71 Z369 71)⟩,⟨(R Z649 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3338,(R Z649 u69 69)⟩,⟨Z902,(R (R Z2222 u105 105) u123 123),Z3783,Z902⟩,⟨(R u7 Z1139 7),Z2618,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2218846 ok2218846)
