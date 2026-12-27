import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 15637815461) (lf 15301640259) (lf 15637815461) (lf 15637815461)) (lf 745549) (lf 13208400242012188368934)) (node (node (lf 7674638256168252833928) (lf 3440993) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715651750) (lf 1744981) (lf 132507057627309)) (node (node (lf 32437673631771) (lf 12483354682) (lf 32437673631771) (lf 32437673631771)) (lf 532505) (lf 977398781112287384) (lf 679987)) (node (node (lf 35736342732817) (lf 123156845821996) (lf 35736342732817) (lf 35736342732817)) (lf 105015911309471) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 14362001487) (lf 129205167038635) (lf 129205167038635)) (lf 6241755205) (lf 7047258185)) (node (node (lf 46731190509573) (lf 3211631) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833297) (lf 120960776315028) (lf 69826438324327)) (node (node (lf 33537051025429) (lf 16107233392) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026797) (lf 1810525) (lf 8389615707)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 53332690051153) (lf 3326217))) (node (node (node (lf 9887797121270329483268) (lf 3440973) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 126458065109076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 909391) (lf 13355992209000642732074)) (node (node (lf 47832446984211) (lf 3424633) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 118761685827734) (lf 62129856946257)) (node (node (lf 103914654638229) (lf 117657945423896) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810925) (lf 68725718491165) (lf 140754468831452)) (node (node (lf 55528894275589) (lf 131953610063926) (lf 55528894275589) (lf 55528894275589)) (lf 125358554316997) (lf 123709890961617) (lf 3277079))) (node (node (node (lf 1695919) (lf 3408215) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 132505178579145) (lf 62129722662957)) (node (node (lf 88520954929301) (lf 3408255) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 48933972287513) (lf 141303419347177)) (node (node (lf 10805829787) (lf 116558702215196) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 121510330736797) (lf 140203773386943)) (node (node (lf 10846928735012479320070) (lf 548928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 57729796874309) (lf 1925283) (lf 3211559)))) (node (node (node (node (lf 1327238) (lf 3391803) (lf 1327238) (lf 1327238)) (node (lf 127554490237064) (lf 13422420040) (lf 127554490237064) (lf 127554490237064)) (lf 12175328519692063703106) (lf 15503777959)) (node (node (lf 5570207763) (lf 3391845) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 48933972254741) (lf 9298240007368016167084)) (node (node (lf 10404368998033204142098) (lf 13422878792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665770) (lf 6241869907) (lf 974935)) (node (node (lf 53330676293649) (lf 138550008840236) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833775) (lf 123710025195735) (lf 3293443))) (node (node (node (lf 40133852209157) (lf 3227975) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 15301640271) (lf 26941055131685) (lf 26941055131685)) (lf 14027432133) (lf 16175145191)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 1761367) (lf 140203907735787)) (node (node (lf 51129237020685) (lf 17046757502) (lf 51129237020685) (lf 51129237020685)) (lf 33539064504349) (lf 68725718605909) (lf 8523833403)) (node (node (lf 10699336765825203077155) (lf 139650057355316) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 55530505183301) (lf 53332287299617) (lf 3244303))) (node (node (node (lf 112160656195725) (lf 3244369) (lf 112160656195725) (lf 112160656195725)) (node (lf 130303739125901) (lf 123159664394326) (lf 130303739125901) (lf 130303739125901)) (lf 1958095) (lf 1958123)) (node (node (lf 118208171548823) (lf 3539321) (lf 118208171548823) (lf 118208171548823)) (lf 12617949348) (lf 48934106603593) (lf 62129722695761)) (node (node (lf 121508719730829) (lf 131951596797976) (lf 121508719730829) (lf 121508719730829)) (lf 103916399665309) (lf 139103322218715) (lf 139104060407996)) (node (node (lf 12148056227) (lf 12482797626) (lf 12148056227) (lf 12148056227)) (lf 98531217785703672605851654) (lf 141302345474209) (lf 3195163))) (node (node (node (lf 3288473609) (lf 3539287) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 132505178546321) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 3539327) (lf 119307817394327) (lf 119307817394327)) (lf 12282282134) (lf 5973286937) (lf 141303419314353)) (node (node (lf 10671579287) (lf 126454307012636) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 8265136760400524181660) (lf 1153061708313116862)) (node (node (lf 15503515811) (lf 14227767360) (lf 15503515811) (lf 15503515811)) (lf 99135754527527676485861384) (lf 59930162274341) (lf 3326251)))) (node (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 123158724870216) (lf 32438747504683) (lf 32438747504683)) (lf 1794255) (lf 62129454243941)) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 12544182333624451366932) (lf 9298240007367613317292)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124557991190806554) (lf 8255168603) (lf 8523800631)) (node (node (lf 123705863954585) (lf 12080119860) (lf 123705863954585) (lf 123705863954585)) (lf 4362592317) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 16107823216) (lf 26941055082509) (lf 26941055082509)) (lf 15906480325) (lf 15638241481)) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 103367511432038939215151126) (lf 140203907735727)) (node (node (lf 85837127663781805736280076) (lf 100065759117336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860061) (lf 68725987057749) (lf 1711436586065690716)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (lf 46734412128261) (lf 12986944728738332016672) (lf 3490065))) (node (node (node (lf 647199) (lf 3277139) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 138552827412566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53331750395921) (lf 62129722712165)) (node (node (lf 963870386419851398) (lf 3391869) (lf 963870386419851398) (lf 963870386419851398)) (lf 103366241058964) (lf 6510288983) (lf 13577312604388730732592)) (node (node (lf 8117414157133615890572) (lf 98966515908636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 139103053766813) (lf 69827243663423)) (node (node (lf 15369347237) (lf 116560715481146) (lf 15369347237) (lf 15369347237)) (lf 1035941177416278150) (lf 9445746397716005126304) (lf 3522845))) (node (node (node (lf 5436219409) (lf 3277149) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 139654889193596) (lf 12819243183) (lf 12819243183)) (lf 8855378520966094717072) (lf 139104396091627)) (node (node (lf 119307280490633) (lf 10470088732) (lf 119307280490633) (lf 119307280490633)) (lf 3691421721) (lf 123709622509769) (lf 9445818464107209818288)) (node (node (lf 14966579351) (lf 98967589650476) (lf 14966579351) (lf 14966579351)) (lf 69823350956063) (lf 1826911) (lf 141304358904033)) (node (node (lf 127005875298467) (lf 15435874368) (lf 127005875298467) (lf 127005875298467)) (lf 128107668971721) (lf 1603338648727093284) (lf 3309873)))) (node (node (node (node (lf 319495) (lf 3473729) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849709) (lf 121510599237781) (lf 62129856929839)) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 14967087323) (lf 860249)) (node (node (lf 123705863905425) (lf 13893009460) (lf 123705863905425) (lf 123705863905425)) (lf 4362575921) (lf 8265145767599913156766) (lf 3522821))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 17047347326) (lf 59927477723173) (lf 59927477723173)) (lf 15906480269) (lf 7449976939)) (node (node (lf 116560313417877) (lf 3424627) (lf 116560313417877) (lf 116560313417877)) (lf 3557187605) (lf 119311441649815) (lf 9372026984762365821102)) (node (node (lf 86322065875085) (lf 109961363914776) (lf 86322065875085) (lf 86322065875085)) (lf 35738221912093) (lf 68725987057693) (lf 1711436585126035516)) (node (node (lf 55528357404707) (lf 117659958689846) (lf 55528357404707) (lf 55528357404707)) (lf 117111747322053) (lf 141302345490653) (lf 3195157))) (node (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 131956428636256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 101553310987325458780586000) (lf 59930565189677)) (node (node (lf 2214797335) (lf 3506557) (lf 2214797335) (lf 2214797335)) (lf 4228309031) (lf 53332287332425) (lf 132507192107185)) (node (node (lf 6375596059) (lf 10469531676) (lf 6375596059) (lf 6375596059)) (lf 139100905906333) (lf 139103322218701) (lf 14093884496544902398014)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 48933166964805) (lf 1925349) (lf 3391779))) (node (node (node (lf 14026940553) (lf 3318163) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 6107619411) (lf 139104396091621)) (node (node (lf 972865490711134344) (lf 12080701492) (lf 972865490711134344) (lf 972865490711134344)) (lf 450585) (lf 123709622493337) (lf 974931)) (node (node (lf 35736342749213) (lf 109962706092076) (lf 35736342749213) (lf 35736342749213)) (lf 69823216672815) (lf 69825498701911) (lf 141304291786976)) (node (node (lf 15637733541) (lf 13422362691) (lf 15637733541) (lf 15637733541)) (lf 8560262138234951729288) (lf 1892455) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 15637717129) (lf 16107044931) (lf 15637717129) (lf 15637717129)) (lf 745551) (lf 13208400238713586106406)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 48933972369477) (lf 139104127590605)) (node (node (lf 32437539397651) (lf 524295) (lf 32437539397651) (lf 32437539397651)) (lf 1405158271735988248) (lf 1008925627771322520) (lf 1666398940255895602)) (node (node (lf 53328528777233) (lf 125355869110316) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866551) (lf 105784551419033653416149022) (lf 3227907))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 14362992726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167947789) (lf 7584161865)) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (lf 16174686353) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 51129237069845) (lf 16912449543) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 53332555817045) (lf 8389615675)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (lf 680003) (lf 53332689952801) (lf 3326221))) (node (node (node (lf 95118293082253) (lf 3457357) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 131955623329876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1712335) (lf 16040960235)) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464594523139899412) (lf 122060220711062) (lf 62129856946225)) (node (node (lf 121508719763613) (lf 123155503644696) (lf 121508719763613) (lf 121508719763613)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 140754468831420)) (node (node (lf 10773132750418740527108) (lf 138550679928886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1630279) (lf 141302345474265) (lf 3293463))) (node (node (node (lf 927837191354318982) (lf 3424599) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 3441023) (lf 84122774184073) (lf 84122774184073)) (lf 104465886920854) (lf 5973385241) (lf 132507057856721)) (node (node (lf 10805829783) (lf 117658213859356) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 139103053717661) (lf 140754603065566)) (node (node (lf 10847144907794593103878) (lf 13422362688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99135754527527676485877828) (lf 128658297356450) (lf 3227943)))) (node (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 127555161342088) (lf 13893173320) (lf 127555161342088) (lf 127555161342088)) (lf 1695949) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 51132995510293) (lf 8855504637150434525356)) (node (node (lf 10404369013426501148690) (lf 1105999) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178124558541550665754) (lf 8255152219) (lf 974903)) (node (node (lf 87045020344130017658339344) (lf 139649520484396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551833759) (lf 140202833862875) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 15302516836) (lf 33538124898341) (lf 33538124898341)) (lf 14832771277) (lf 15638257865)) (node (node (lf 83418980840614172431630340) (lf 3375473) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 3557187603) (lf 52232775721031) (lf 132507192090799)) (node (node (lf 51131384569877) (lf 85772107743256) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860085) (lf 51133398294557) (lf 8255266875)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 55531042054213) (lf 12986944728738600517712) (lf 3260687))) (node (node (node (lf 112161730035853) (lf 3342673) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915728511117) (lf 125358687682646) (lf 103915728511117) (lf 103915728511117)) (lf 1712209) (lf 16040943787)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (lf 12617949332) (lf 5973401685) (lf 13577312605488510992464)) (node (node (lf 8117288054694580748428) (lf 138548666662936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021045) (lf 123709890977949) (lf 1153060608667254972)) (node (node (lf 15369281699) (lf 109963645616186) (lf 15369281699) (lf 15369281699)) (lf 98531217821735768159698950) (lf 9445746397716005191888) (lf 3326235))) (node (node (node (lf 5435957257) (lf 3359067) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (lf 132506252353681) (lf 68726792429613)) (node (node (lf 119307280507017) (lf 10200743943) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 12819095707) (lf 131951865233436) (lf 12819095707) (lf 12819095707)) (lf 35738356211743) (lf 9298167940976811344028) (lf 140203706269886)) (node (node (lf 12282355879) (lf 14362001472) (lf 12282355879) (lf 12282355879)) (lf 128106595147913) (lf 1603340847951945796) (lf 3522861)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 32438613270563) (lf 125357748158536) (lf 32438613270563) (lf 32438613270563)) (lf 1925327) (lf 7047274597)) (node (node (lf 15944596496403) (lf 3359079) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 102265185861787) (lf 14362001415) (lf 102265185861787) (lf 102265185861787)) (lf 104466222637226) (lf 6376087579) (lf 7986798679)) (node (node (lf 88521223381137) (lf 12080144436) (lf 88521223381137) (lf 88521223381137)) (lf 35738356260897) (lf 140202833862815) (lf 3449251))) (node (node (node (lf 13490069641) (lf 3457353) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 16912449615) (lf 59926672416805) (lf 59926672416805)) (lf 13758931085) (lf 16175145161)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 103367511405016791359471638) (lf 140203773485231)) (node (node (lf 85837127663780156267462668) (lf 102264782405656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738221977645) (lf 53332555767837) (lf 1711436586065690684)) (node (node (lf 1368227) (lf 12214460470) (lf 1368227) (lf 1368227)) (lf 55531042021381) (lf 12986944727638820388896) (lf 3391763))) (node (node (node (lf 647215) (lf 3375445) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 62128917192777) (lf 68727060930667)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 53332287348761) (lf 132507192107241)) (node (node (lf 2214846487) (lf 100066027552796) (lf 2214846487) (lf 2214846487)) (lf 103915996946589) (lf 123709890928845) (lf 69826438225983)) (node (node (lf 15369412773) (lf 117660227125306) (lf 15369412773) (lf 15369412773)) (lf 1035945575865442438) (lf 9445746397715736690848) (lf 3178785))) (node (node (node (lf 82209907429036952849055752) (lf 3211615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 5839167571) (lf 132507057873069)) (node (node (lf 720660063086346376) (lf 11543085063) (lf 720660063086346376) (lf 720660063086346376)) (lf 450613) (lf 123709622509721) (lf 9445818464106941382832)) (node (node (lf 14966841503) (lf 100067101294636) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 53332690034775) (lf 141304224686305)) (node (node (lf 8486322024707295297670) (lf 16107044928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560262142083443769540) (lf 13134568226422339960868) (lf 3326257)))) (node (node (node (node (lf 581639) (lf 3506497) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 139651399532616) (lf 96218878664867) (lf 96218878664867)) (lf 6241787981) (lf 7047274569)) (node (node (lf 15944596496389) (lf 3506535) (lf 15944596496389) (lf 15944596496389)) (lf 16174686383) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 18143888236565) (lf 15301640199) (lf 18143888236565) (lf 18143888236565)) (lf 104466155389082) (lf 14832853147) (lf 206716105719896)) (node (node (lf 725166411895472272) (lf 116560312827956) (lf 725166411895472272) (lf 725166411895472272)) (lf 4362575905) (lf 9371954918371161129118) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 117661971955796) (lf 59926403915789) (lf 59926403915789)) (lf 663631) (lf 7315742763)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 4094074917) (lf 122060287959238) (lf 9372022478413690945710)) (node (node (lf 121506572230805) (lf 10201194520) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311917) (lf 68725718556749) (lf 141304224653501)) (node (node (lf 55528894275619) (lf 123157516910646) (lf 55528894275619) (lf 55528894275619)) (lf 125908377215173) (lf 123710025212065) (lf 3227925))) (node (node (node (lf 1695889) (lf 3490133) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 138553498501216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 101553901283135817486237712) (lf 68726792478765)) (node (node (lf 1677910025) (lf 3539325) (lf 1677910025) (lf 1677910025)) (lf 4228309015) (lf 6510288981) (lf 141303419363561)) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (lf 851282596235411612) (lf 123709890863261) (lf 14093884496544365527102)) (node (node (lf 56628003266595) (lf 131953878499386) (lf 56628003266595) (lf 56628003266595)) (lf 40136939708425) (lf 1876131) (lf 3178789))) (node (node (node (lf 11879587985) (lf 3342687) (lf 11879587985) (lf 11879587985)) (lf 12819226791) (lf 5839151123) (lf 132507057823917)) (node (node (lf 972865490711117960) (lf 12214255623) (lf 972865490711117960) (lf 972865490711117960)) (lf 4362510361) (lf 119311307448473) (lf 974899)) (node (node (lf 53328528793629) (lf 13892943916) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672799) (lf 53332690001951) (lf 141304157569248)) (node (node (lf 11879637129) (lf 14227767363) (lf 11879637129) (lf 11879637129)) (lf 8560262142083443769480) (lf 61029942616135) (lf 3522869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96768164659336) (lf 16912449603) (lf 96768164659336) (lf 96768164659336)) (lf 876623) (lf 13208400242012120989734)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (lf 35737416622125) (lf 51132995624981) (lf 139104127393965)) (node (node (lf 50031738724379) (lf 1105984) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 1794139) (lf 1040503)) (node (node (lf 53330676293661) (lf 126455380754476) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866543) (lf 105785658228184424664121374) (lf 3252619))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 15033172047) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7315628109) (lf 15638257893)) (node (node (lf 46732801122309) (lf 3285391) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026328720) (lf 120960574849172) (lf 110620845065368920025317422)) (node (node (lf 33537319477269) (lf 16912539772) (lf 33537319477269) (lf 33537319477269)) (lf 68723839311931) (lf 68725987057755) (lf 8523833451)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 53332555800657) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 3178833) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 138552693194836) (lf 95119232770189) (lf 95119232770189)) (lf 1695943) (lf 1941739)) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996881045) (lf 1777753) (lf 62129856913489)) (node (node (lf 121506572181645) (lf 125354526933016) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 105181121517887267174711324) (lf 140754468700348)) (node (node (lf 10773348923200854310916) (lf 139650191573046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 56630687899719) (lf 141302345474257) (lf 3408153))) (node (node (node (lf 1187857) (lf 3473751) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 119307280507029) (lf 3473791) (lf 119307280507029) (lf 119307280507029)) (lf 12752183462) (lf 6510288969) (lf 141303419347121)) (node (node (lf 12819112095) (lf 123155772080156) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 139103053652125) (lf 140754603065534)) (node (node (lf 10847144912192639614982) (lf 647232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 99135754527523827993837576) (lf 1876069) (lf 3309863)))) (node (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 127555161325704) (lf 116561655005256) (lf 127555161325704) (lf 127555161325704)) (lf 1794253) (lf 1071984270166769830)) (node (node (lf 3422773267) (lf 3457381) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 12544200349672429731908) (lf 9298240007368015970476)) (node (node (lf 102815008792731) (lf 1695879) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550600218) (lf 6241869851) (lf 8523800679)) (node (node (lf 88521357631641) (lf 100067638165556) (lf 88521357631641) (lf 88521357631641)) (lf 860289795624386718) (lf 123710025195679) (lf 3326211))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 15436734566) (lf 59926403964965) (lf 59926403964965)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 85835946946058649289785356) (lf 94568200896536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064438813) (lf 68725718605853) (lf 8255135803)) (node (node (lf 11476967587) (lf 12214337590) (lf 11476967587) (lf 11476967587)) (lf 55530236715013) (lf 106389051217826615441096736) (lf 3293455))) (node (node (node (lf 253969) (lf 3195219) (lf 253969) (lf 253969)) (node (lf 130304812916909) (lf 126458199326806) (lf 130304812916909) (lf 130304812916909)) (lf 53331750395977) (lf 1925291)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (lf 12148048020) (lf 48934106603545) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939732) (lf 139648178307096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399599773) (lf 139103053766869) (lf 2089087)) (node (node (lf 99517413499043) (lf 12482895930) (lf 99517413499043) (lf 99517413499043)) (lf 127008023060679) (lf 8302034753247350751392) (lf 3391773))) (node (node (node (lf 3288604689) (lf 3195229) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 138554572243056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8855446076609906966728) (lf 59930162339885)) (node (node (lf 88520954912905) (lf 10201653272) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 119311441764553) (lf 9445818464107210014896)) (node (node (lf 14966579355) (lf 138548935098396) (lf 14966579355) (lf 14966579355)) (lf 69823350956087) (lf 9298154428528259072156) (lf 141304359002353)) (node (node (lf 15503581351) (lf 15033172032) (lf 15503581351) (lf 15503581351)) (lf 128107132035269) (lf 1603340847951945764) (lf 3440943)))) (node (node (node (node (lf 73735) (lf 3408193) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (lf 1925339) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914795126800) (lf 12544200349672429617172) (lf 62129856929895)) (node (node (lf 119857371906203) (lf 14362402902) (lf 119857371906203) (lf 119857371906203)) (lf 104466222637210) (lf 6107586587) (lf 7986798647)) (node (node (lf 123705863938201) (lf 109963242962996) (lf 123705863938201) (lf 123705863938201)) (lf 4362592305) (lf 140202699612375) (lf 3490053))) (node (node (node (lf 13490135177) (lf 3490121) (lf 13490135177) (lf 13490135177)) (node (lf 59927477755949) (lf 16913129596) (lf 59927477755949) (lf 59927477755949)) (lf 15906611405) (lf 1080992019110461640)) (node (node (lf 98966516727957) (lf 3359091) (lf 98966516727957) (lf 98966516727957)) (lf 3959840787) (lf 103367511432038939215052822) (lf 140203773452463)) (node (node (lf 85837127663781805736230924) (lf 10201071640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 68725987057741) (lf 1711436586065559612)) (node (node (lf 1400995) (lf 13893025846) (lf 1400995) (lf 1400995)) (lf 97926090784102505085681668) (lf 123710025212121) (lf 3424531))) (node (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707655931444491223180) (lf 125359358771296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53331750363153) (lf 62129722712109)) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (lf 4228309043) (lf 5973401673) (lf 141303419363565)) (node (node (lf 4228128799) (lf 102265050841116) (lf 4228128799) (lf 4228128799)) (lf 139100905971885) (lf 139103322218709) (lf 14093884496544902529118)) (node (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 9445746396616225063072) (lf 3211553))) (node (node (node (lf 10805715081) (lf 3244383) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 6107603027) (lf 139104127639781)) (node (node (lf 972865490711134356) (lf 11543830572) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362526745) (lf 119311441666201) (lf 9445818463007429755056)) (node (node (lf 8191210140627843104918) (lf 102266124582956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 69825498701915) (lf 141304291885296)) (node (node (lf 11879637157) (lf 16912449600) (lf 11879637157) (lf 11879637157)) (lf 7969930299079227113608) (lf 15906709733) (lf 3424565)))) (node (node (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 14227767375) (lf 102816082665643) (lf 102816082665643)) (lf 7315529805) (lf 7584161893)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 120960776315076) (lf 62129856897071)) (node (node (lf 51129505521691) (lf 15301927012) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 14967070875) (lf 8523849851)) (node (node (lf 1008894837821505680) (lf 117659824472116) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11806208975238779502624) (lf 9371950412022486253726) (lf 3211529))) (node (node (node (lf 24740957888517) (lf 3260747) (lf 24740957888517) (lf 24740957888517)) (node (lf 90671650296583557193433100) (lf 123159530176596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 647239) (lf 8255299691)) (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (lf 4094074901) (lf 999917878962077846) (lf 1974385)) (node (node (lf 121506572230797) (lf 13892780056) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311901) (lf 51132995575837) (lf 141304224522429)) (node (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (lf 116561924391109) (lf 141302345490649) (lf 3211543))) (node (node (node (lf 1433759) (lf 3539285) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 101553901350691461298487312) (lf 68727060930661)) (node (node (lf 2214797333) (lf 3359103) (lf 2214797333) (lf 2214797333)) (lf 3691307031) (lf 53332287332377) (lf 141303419363505)) (node (node (lf 6375596055) (lf 10469629980) (lf 6375596055) (lf 6375596055)) (lf 1135011022429913244) (lf 139103322218653) (lf 14093884494345342271550)) (node (node (lf 56628540137507) (lf 138550948364346) (lf 56628540137507) (lf 56628540137507)) (lf 57729796874311) (lf 1925351) (lf 3309861))) (node (node (node (lf 14027071633) (lf 3375457) (lf 14027071633) (lf 14027071633)) (lf 16040452263) (lf 6107586579) (lf 139104396091597)) (node (node (lf 1269787) (lf 12214919222) (lf 1269787) (lf 1269787)) (lf 532533) (lf 123709622395033) (lf 1007699)) (node (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (lf 96111964126363120197550110) (lf 69825498701855) (lf 3162371)) (node (node (lf 15637733513) (lf 14362001475) (lf 15637733513) (lf 15637733513)) (lf 8560262142083443753096) (lf 61029942616103) (lf 3359031))))) (node (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 127555161342116) (lf 17046683715) (lf 127555161342116) (lf 127555161342116)) (lf 876635) (lf 16040911015)) (node (node (lf 3422724115) (lf 3375461) (lf 3422724115) (lf 3422724115)) (lf 62125695688749) (lf 46734814781461) (lf 9298240007368016167116)) (node (node (lf 50031738707987) (lf 13422362631) (lf 50031738707987) (lf 50031738707987)) (lf 94902964506261946789871642) (lf 6376104027) (lf 974951)) (node (node (lf 53330676293657) (lf 131952938975276) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 105785658223678075989245982) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 3162439) (lf 40133315338245) (lf 40133315338245)) (node (lf 1417261) (lf 15034081376) (lf 1417261) (lf 1417261)) (lf 100344827939109294114897932) (lf 132506789404873)) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 990910679573102740) (lf 110621361578709332567638062)) (node (node (lf 51131384602653) (lf 17046683655) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504365) (lf 53332555816989) (lf 8523833435)) (node (node (lf 3422871587) (lf 138550545711156) (lf 3422871587) (lf 3422871587)) (lf 46734412161093) (lf 53332555735073) (lf 3211535))) (node (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 139652204838996) (lf 130303739125925) (lf 130303739125925)) (lf 1827023) (lf 15906726059)) (node (node (lf 100615985504407) (lf 3506553) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 53332287348821) (lf 62129856716849)) (node (node (lf 121508719730837) (lf 126454038577176) (lf 121508719730837) (lf 121508719730837)) (lf 103916399665325) (lf 123709890978005) (lf 1153060608667254972)) (node (node (lf 11611185315) (lf 12482773050) (lf 11611185315) (lf 11611185315)) (lf 98530627489893313900199942) (lf 123709890896033) (lf 3522841))) (node (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 123709085524113) (lf 62129722466349)) (node (node (lf 88520954929289) (lf 3506559) (lf 88520954929289) (lf 88520954929289)) (lf 12752183446) (lf 6510288921) (lf 132507057660081)) (node (node (lf 14966595743) (lf 125354795368476) (lf 14966595743) (lf 14966595743)) (lf 35738356244511) (lf 9298167940976811344076) (lf 140754602934462)) (node (node (lf 12282290339) (lf 1695808) (lf 12282290339) (lf 12282290339)) (lf 99135754527527676485877768) (lf 57731139018789) (lf 3326247)))) (node (node (node (node (lf 4630683653) (lf 3277119) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (lf 1925325) (lf 1908841)) (node (node (lf 82814444134824463330082835) (lf 3506533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672337) (lf 12544200349672429731860) (lf 9298226494919463764140)) (node (node (lf 120409073885339) (lf 14227767303) (lf 120409073885339) (lf 120409073885339)) (lf 94905178115550791936065562) (lf 6376087635) (lf 8523800663)) (node (node (lf 123705863954589) (lf 102266661453876) (lf 123705863954589) (lf 123705863954589)) (lf 1144019321196232862) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 10268844169) (lf 3375433) (lf 10268844169) (lf 10268844169)) (node (lf 33538393350181) (lf 16107044943) (lf 33538393350181) (lf 33538393350181)) (lf 14832738501) (lf 16175145189)) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 103367511432038939215151174) (lf 132507192058031)) (node (node (lf 85837127663781805736280084) (lf 98966247473176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860077) (lf 53332555767885) (lf 2072701)) (node (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (lf 55531042086981) (lf 12986944728738600517664) (lf 3326223))) (node (node (node (lf 647185) (lf 3227987) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 131955757547606) (lf 130303739076749) (lf 130303739076749)) (lf 62128917192781) (lf 1941613)) (node (node (lf 963857191877664902) (lf 3375485) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366241058964) (lf 53332287348809) (lf 13577312605488242360368)) (node (node (lf 8117414157133615939724) (lf 94568469331996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021037) (lf 121510733455517) (lf 69827243663455)) (node (node (lf 12148121765) (lf 13893058618) (lf 12148121765) (lf 12148121765)) (lf 963883583378350214) (lf 9445746397716005191840) (lf 3440925))) (node (node (node (lf 5436088337) (lf 3244381) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 119307817394325) (lf 10469212167) (lf 119307817394325) (lf 119307817394325)) (lf 4362526773) (lf 119311441764505) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 139648446742556) (lf 12819095703) (lf 12819095703)) (lf 69823350956079) (lf 9298167940976408625308) (lf 141304359002337)) (node (node (lf 15503646887) (lf 15301640256) (lf 15503646887) (lf 15503646887)) (lf 119310502109321) (lf 13134568226422339960868) (lf 3178801)))) (node (node (node (node (lf 188423) (lf 3440961) (lf 188423) (lf 188423)) (node (lf 32438747488291) (lf 131954818023496) (lf 32438747488291) (lf 32438747488291)) (lf 128657491869900) (lf 7584161895)) (node (node (lf 46731190509587) (lf 3424615) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 121510599237829) (lf 69826572574827)) (node (node (lf 119859250970779) (lf 15033171975) (lf 119859250970779) (lf 119859250970779)) (lf 855787295844155546) (lf 104576584825608357357961242) (lf 974953)) (node (node (lf 123705863938193) (lf 12080242740) (lf 123705863938193) (lf 123705863938193)) (lf 4362592289) (lf 140202699579551) (lf 3514795))) (node (node (node (lf 900803498022609030) (lf 3162443) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416781) (lf 17046683727) (lf 59926672416781) (lf 59926672416781)) (lf 14832738445) (lf 1925227)) (node (node (lf 116558702772373) (lf 3391859) (lf 116558702772373) (lf 116558702772373)) (lf 1482805) (lf 122610110881943) (lf 8855513644349823500462)) (node (node (lf 103914654638235) (lf 10201096216) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 53332555702301) (lf 14020088513050138345532)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 123710025212113) (lf 3522835))) (node (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 126458870415456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 62128917192721) (lf 68726792478821)) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (lf 3691405351) (lf 5973401625) (lf 132507192107217)) (node (node (lf 6375612447) (lf 10469507100) (lf 6375612447) (lf 6375612447)) (lf 139100905971869) (lf 123709890928797) (lf 14093884496544902529086)) (node (node (lf 1026919682631049378) (lf 125356808634426) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 44535120453701) (lf 1892581) (lf 3359011))) (node (node (node (lf 11879456905) (lf 3277151) (lf 11879456905) (lf 11879456905)) (lf 12819226795) (lf 5704933395) (lf 139104127639725)) (node (node (lf 972861642219094152) (lf 12080021511) (lf 972861642219094152) (lf 972861642219094152)) (lf 532535) (lf 123709622493385) (lf 1007735)) (node (node (lf 1318945) (lf 11543248940) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 53332690034719) (lf 141304291885280)) (node (node (lf 11208532105) (lf 17046683712) (lf 11208532105) (lf 11208532105)) (lf 8560226109437932765320) (lf 1062977070777794724) (lf 3473717)))) (node (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 14228774996) (lf 102815948431523) (lf 102815948431523)) (lf 5436448781) (lf 62129454227529)) (node (node (lf 46732801155093) (lf 3441003) (lf 46732801155093) (lf 46732801155093)) (lf 16174686381) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 15944730714125) (lf 15436144742) (lf 15944730714125) (lf 15944730714125)) (lf 35738222026805) (lf 122060556427418) (lf 8389615723)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 565315) (lf 1843297) (lf 3293449))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 125358553464916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 778319) (lf 7449960491)) (node (node (lf 47830836371475) (lf 3408249) (lf 47830836371475) (lf 47830836371475)) (lf 3557072917) (lf 122060287959190) (lf 62129856946281)) (node (node (lf 121508719730843) (lf 116558433779736) (lf 121508719730843) (lf 121508719730843)) (lf 33538661785629) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 55528357404677) (lf 126456051843126) (lf 55528357404677) (lf 55528357404677)) (lf 125358017413317) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 1695903) (lf 3359063) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 123709085556937) (lf 62129722662989)) (node (node (lf 84628054144109948558278664) (lf 3383707) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730988573316399126) (lf 5973385289) (lf 132507191877809)) (node (node (lf 6375858207) (lf 13892812828) (lf 6375858207) (lf 6375858207)) (lf 1135011022429847708) (lf 139103053717709) (lf 141304358756543)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453641) (lf 1892515) (lf 3162407))) (node (node (node (lf 14027202705) (lf 3408225) (lf 14027202705) (lf 14027202705)) (lf 16040583343) (lf 102157552558725185994768402) (lf 139104396091565)) (node (node (lf 17044376608787) (lf 12482723847) (lf 17044376608787) (lf 17044376608787)) (lf 434201) (lf 1008925627905638600) (lf 1007667)) (node (node (lf 53328528777241) (lf 117659287601196) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 69825364451415) (lf 3187075)) (node (node (lf 11879620745) (lf 15033172035) (lf 11879620745) (lf 11879620745)) (lf 647245) (lf 13208400242012188368966) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd841724c658e0e29aa631c0cb05cd318631986f4907b079c172478788121e1c41e4c5f82d2045a573c19115cd317606582e88c4b18941034c5b8e1e1c742bc85310eb22f4c39a4889911217b262cc54d0949315e46f885e822b146c08a480f8f5622944074c558c3a197438d8c5395321cca628c6a90ce21baa627c5dd082d31362c484ba9897259c624c8f11569311e14d8062988b177c0044c43806a2e4a620c67d082d30fe06584be906f0f3425d477f8efe20dc2044c3d8d3615e43ad4c3b88ae1b4261cc3d30c560f3a61bc71d0e652b36154832b05862b343994c3591862352619c16b022530c631c85ea985f11cc258406b87ca01ac1f1475d8e0212423adc75d0dee1d6a616c72906111bee37d86ff0eb130ae358829b0de530a60ca89ec984f2354612c8c310ad30360568c0c9847087c1894c17982e018c610c10d07020c5260bc21d182d300610e8c00983f1a6c3654c1d8c9e1d2260dc839081130661a38314982f0dfc1894c158c9e1d02124c249029d304e18e82ca98230c844ee4c0f83a60b32606c3570595302e17b89529813183c38d4c07870a0e1c0314c0593de18744f94c0386e627da600c10d00c52ffe086831897fb087c18c4bc7815e2f1a5fdc10f082d2fe61c082e697ef15e43ac4bf583d60b8a5f9cadf06252fc617e895097df0a5c0314bed815a0b2a5f5c56306a21d125f4c38506252f9e0f5837f05c52f9619d866b0e71129e1dd84a697c70d5c3a24be1898a1282586c8ed16192f7e0598b9e97bb0d841ce4bdb975e0f025ecc36105cd2f5e49782fd12692f56199831f12e92f4e58788ce97a3082c0d5820c979f0e0c1734bcd8536082a5e5c333066e26225e4c29f03a208325e3c56309412f162f08416978713f40ca80f895db2bb41614bc1839608225dfc42f07812d360e68b4c8f9b234c3e64bbd83a60eec33c85f697770d543a5c67f0e952ee630b8b6596ca25125dbc1b300112ed629087409767073c5d8c29f04192a8e3a085d915452ebe218842f0e812eb60f782089757073c5a64ba98cf21d025d3c5db0bbe18d25d2c4cb0e352e8e3c88ba1917e1c6a5cfca8f05992e7638e866b0e652e6e17b89b6957b2af43014b9985ee26ea5cbc7230e692cbe105820d00422cba5cac85711861f3a5c9c20b165e08325c8c8b311ad2e3e5c589ee971b0bcc4d64b8b8c2617c25c4c1e700112e1e5aa8204970b1fdc2f8485b84a2094c21c80488f2f216c38d8797118d2e0e44688b310b12e06010800896ff079c1714b7d84e22dee0b2806296f3241455a4b7783ce0ba25bac443088a0fea5b9c79b0fa12a5e54b888896e322b45b7c8d311112db647c8ab496d7083410581ab03ad1f0e3c8887f0b651e2e3c587c288530fec1fc842907812da62658b6788e612425b2c5d7128d2d8e1e683fa96c314cc26d849496bf24145aa897696bb1ef43e4c8cd0f912486490800896b724145474b1b963621525acc977053e27ca5abc8f9001123d647a800896ab071c0044b53928a2d464768ab4969f2a9445f4b4d86aa0b225a5c8ed161a24ba5a4c46507f52d1e4ca81d314252d164828008968713ec1fc4b4192122a3a59fc8c3111524064808008967b1dbc4f64b3b83a60b22168c1d305a12ce631881d304112bde57b839c966f2c3c43e4b3582da0452599c42f077d126624c8744966306bc1644b2f83560022596c3730eb12cae34e86951653015420487a7119a20e2593c2e505d205bc0674b25874a128a591c5630e892c862aa84a0963f206c441c88511052c762d788d11637234c43f4b19958e22b2455cb0f11552c5e0ea82c8962b0c741644af795ee237244bc8c3112d2c4e4ad8b118a6606142d74b0f91be2372586ca8f05912c2e46188c09613224c3004b078c022c1655d88bc960715e42d74b018ac61d22400c8c310012bfe0f782e50c1a177413f86b895fb12c457dc8e310c7230c4314af98bae284a57bc8df10252bd62ad854b082d2bce26b8a0e95e31e6c3fd4aef8e061cd445a88df119d2bb656587f895d7072c0044ab98c262ae2574c53f0e692b9e0cc806295cb10dc0254ae3916a1c0a570c349059d2b7e10f800895bb20b43c7c0550f1e1eba56dc5390b5d2b66021808095af06c40f94ad5874a1242569c09105952b4633585ec959f11cc3814acd8f262352565c79710b52b2640a8ac791a62342559c1d315652b161808938958707340044ac18226147a55fc601157b221c55dc8df11251ff646f87fc9573284c55bc909156b176c0044ab38c5e0a8c10680790de92ac60d785e2955f04d4097803d020604043c2c00500aa1e0446687a68f0700143c28782955b17b43fbc7f7155722cc4464aa985fa278a40ec79b10392a9e17989b0954b234c42a4aa38a92156420b4aa180ae01641c64a9f81220b3a54ec00508121e0c45d883a8feb10542b647938f261fd254dc7230e651e36002878f0f192a664688a9791a622fa3f7c7a511961fba54ac1cf05912a4e3b887669523184c0f78a14951f07240044a8d8c522a2e0f7820a951306b40044a87889e14dc2d94a858a4e15cc2d74a83950613442728a0e9507292426a8a1095031344273894094ff28ec2688a3c94fb0eec24e4a7b937213444dd4a7994ee297c30b8a6094ef18743098a6694eb26f430e89c094e723f417ac2f712090bbe17782f5125d) (ReplayFast.packedGroup 6 0xbfc1a085210cca1ce446788d111be234c46e88ad117e02942008c6508461c6c26582868847185c3118a14850f199426f84db1436241c504828714291006211840109be24e45078cdf154d100621184010e0a1c2c4a68a5319be2712200c3410cca1ce446888d3117e1c6c30e840088470d04332873911a2234c45f870909961c6c66384018c462be2052c5210682199439c88d51186215c46d881f0fd6234446988bf10fe233c46f88dd10be310c17f84810e5e10042b58ba5085e1c2423984cb0e36123c2468cc705e6183c05282bf19c21a344e2894d006a108a346c71d0af21d5436285aa88470e7c08c81ef04160a0c12184230faa15e42eb8a64885f148417f8c4308021cbc2408ba50d1a136c4a18a490c5610ba346c52105fe310c200872f09022e941a086650e72234446988bf0d1a250c52e8a49085e1c14604468d8a420bfc3978481044e10043468c43174a222c31589eb085f13d41e6842f0ace33f628c84ba91170d04332873911aa230c4458cfd19fe2ee62eb8944974b0f541a086650e72234446988ad119e237c46e8bb918ca345426d8ba49a2b199448b8a2514ba295c143c71d050d2e961a086650e72234446988bf174931963828c64989b00d407c4bb98682199439c88d111a622fc38484cb174b1c6c30b89f08b0702ec258440187aa14841a086650e72234446988bf115a233c46f88dd1886167c48189e513ee1c74382840113e2185c5d2828688030bfc62184010a420d04332873911a2234c45f89e70c56160c4f584cb198e1ebe2eb89ee8b0713f462644018b3e0f5429083410cca1ce446888d3115a233c46f88dd129a23ac49d871d177225041438d15128d0a1e382869b0c2e1d543ab86cb0d9a057c038828700aa1ebc408887b1096160c20084589a2b13c449e862b189b0f34626842f885e10ac1f94bb98682199439c88d111a622fc38284cb0e36331c5dc4c4398860bfc1a08b8d1a3224d468a870913d6346e2798d1a9a2b347448289e7044e148468a8d290b7606646934d2993ce241469285211a3e17042da8d270546342c21b87630d52105c2a5804a9a4f34843b34d25805e3484691cb8905c934861c4838b00c5347e48289e701f603e404880bb0196031c4f58473091e214c46f885f096215c42e9846b00c60e243b34d1593e6199439c88d111a622fc68a871a9a3b131426589eb1a37163c61f4d198a421dc42e185c9126a27cc332873911a2234c45f8d111a2a1c6c26f84cb13c627ac01a8d17819603e268ac61d0c2e344e66d89ee9a231c2438389eb19be27c2687cc5711792d8e01a8b629a1b2a646554d0b805e0202682c4c509be278c3198cbc8feb103c3fa4d018c3627c2621c2ff068214844f68d011a0a24d45c68aeb8c5e24144f384db1a16310c460885511860e9446a87390c9e2baa621c62f120a175c4f887070e36186c62189e29a170a8c14d80631a130e2c6724d078892110c3794d059a02148417f8d048e2f1c5c2f64d05868224d44f781bd0cd61ce417988d5135a230c44585ed1a0724144f3860f0c2618844f889e303de00d41058cd30536018c1c582e49a0327b41a0852113e6199439c88d51186222c68089ef037a33fa680c3410cca1ce446888d3117e340430b8cda9a03136c38d870719b533fe30e85ec95d72bac2fb4cfd91aa230c42b84db036e06f467b89450c1e17dc1d282bf092915be26d8cf70ade1c6a42ac8c1117e230c46988d510aa33ee39a8cf98dfa123267bc8d51186215c46888d3117e1c6c15f86f9091d33d623984b299e71c1c38d4cf191a21c1c5d1468d886a1a3420a856699df175c4de4ced88a61b42675c02f172515be37b87348ad715bc206856a99d30b940f58ce780c6339606382e699c707bc1754ce18bae295266fc0cb19bb07bc1744cdb8bae27c261acc350e693366325822299af010c0048cd5838e087c1284cd3854600cc1054cd185520cac1614ccf85fe083401a89348ae711e42b984ae999b1c743ac4ccb8e121c6a664c8cb0efa0012412c8bb1049331e3848cc58c3a1c6a661c1ef006a082a660c8c1118622ba3eacc2f0b5616bc0a9845308ae0edc0c58823119a1f5265fc0bb096532f601a83fc85831ce416085ec9977131438d47c38f862342076c07501da00da640c16502c627dc17b8c8099731c8c65bc5390e6932d641f840899670d1c16743ef89420fbc2524cb189da1282657c54d0a3d2dee17482e704f62dea2cdc1670a3216ec2cd4cad92522e7a655c32b172d32a61928a9a994f1bfc39b8ca5911a17b2651c47309920eac2488b830bd5328601a83f8989f14c42474c4d879a31346274c9f8dfa123a64ec1d905d1326e1d585ea99330d4c1644c978ae2130a64ac7371927309c2474c9196321b42593c1e7164d323e1e286028fdf0a4c3f78054991b22342f54c8b82fe16ca5c8c5ff0d261bc2446cb9111191f1e32e87328f371e6c3e347a78f4e0152644c3c50bfd321e05882ca8fef1fdc1614c8581660b2a641c16d022d320617389c498ff015442288cb0f4931f640e839c98f707bc1724889917e187433087918f22222263cc71b18ef2a5c2f64b4f969e123a63ac70b138920ee41d8408959f11cc3898491159e214c46f88b498e7032c2604c718756187c2f94c6f814631b62998c6989b231a2635c3ab16cd31a61d5849498cf)) (q (ReplayFast.packedGroup 6 0x1c743828c5b005e1cd44f58a8d11a2032c4f888d301f222fc27a8cbb0c36278a122c34d048a0dfc1c0806300861f4c0a786810ce62fea124c2a10532018a122c24904892b8e26284df0baa119c4f14adf91be2b8a122c34d15be1f4c5d1824506252e8e1a68c01029d1f4e1a680430fa50c5e48281af001109261a686810ce6105c0878249062d2b660188ad8907310243528839119a228209ecb0f11790296052813d12ed2e1e460871d18692bd626584e31281224e06682e68feb137c69d413d971a04f42b547d199261cd22b5c9051a45088626284cb01f2032c4f5413d844209c41b0813d120a1cbc2408d290fea15ac5c680a516b20a74690806313ee0e040b7871d0e0a338446788df11ba09de3ab869b19ba27c2110c13d12ae028c39784811a5215ac29082b70442271c1ae82ff126a224c01cc343120a05dc57382771956236c40f87d10ff604d46688039036e0942449c221138e1c8c154872f027a0adc1ae836112ae028c1a18521112632ac46788db11be207c40387fb0612334410781b710b5224e5c6872f090204f42b58d110442271c39189570686148402c8057005e0e3c68e889313e631546558aeb93de23440e888d3041a2a2e45f8c0891271cbc240813d0ad62e3468e802f1a22255c0518521151a1dc468f89f10b6a13f427989e313d61d8c30d8473078a1a4c24788530b8b237c44985fe84430d8409e89570686241439784811a5215ac5c6852107060dfc1c089f700c61c743828735119e234446f88d311ba22fc3ab82ff126a2b9c3498705120a00bc11089f30d3627c40f78b86844311ac2e280810442093c10642b9819612f20a4c063028f007c01082e2827b0ae45c680a50a42279c57a813d02922e8c4e3872306560bfc49a8b59179234440a34149827a0ae44f38af5120a2e34052852106c22d6414e8d2115d627dc4e3871d1a062f4c655413d8572279c57a8b8d0a420bfc49a81491746271c391832b1792344409e89f3028f3434545413d971a0ae417f8935032a34445e489e715ea05245d189c70a4204f4655814711a2234c45f871b15ca278c27e8d13806a03ea5e4c4df0996278c4f5803501962f0a545c56718aa344a09ecb8d0572279c57a82ff126a05245d189c70e46148465588cf11a2237c46988dd117e04f44fb8771179104f64f38af50ce6065448287050b8a0884349864b0d561d5412b8571008604f403180c702e9171630786330e36137c4f142218dda17143774149832a279c57a89050a420d8454589f304420d340a48147138e1c8c65588cf11be237468189f71a42349468585c101f5340e38287570d3617744f8422186c206544f38af5120a148466b89c705521c8c1958cab119e237c4038309041e08844fb8d210086342c12b85c50b6e190c3b1422193ce2bd41b0864504412a2e1b089e715ea24142908673151627dc38e8221063a0d340a48735138e233c15488df100e0c241078b5504a9088638e89e7120a148411089c705520cac65588cf11be201c184820f16aa094a5f9c5671a252f263548764974b2a643984a8b8ee22e94690446d8d5a183215cc72f090234545c68521120a27b426d82b91792271c391832b19562344469887f117e0bfc49a856713e207bc2368297053a018c06382e888db07bc39786bd0ef627b4482846d13ee1c1462a89ef03a21892236c46d05c9159e38386170e3511b668a8d250a420e2469080430326342c225842b0b56159c2368571082a1d8c35b862b15152f26482872f090234545c68aeb053a2fca575c34d182d0ae64f684db171a029429089f315d627dc3828d03138e32ac46882ff11a624d445f8b590e36183c57289e3006a2a345e482b89a7b0f344f84d03920a1cbc2408d15171a02941a68b5919af305c5f9c34d19ad2bae4f989ed09b6241439784811a2a2e34052852117e6271c1958cab11a2234c45f82ff126a2d646928aeb151a27bc4f88d0319e52fce1a6838317e52e962358ba49a77188c38d4287805e0a1a2cdc5810afe2ca2110caf50442166c12b4d39890e12322cdc34d0b3534de2d583d7095d34d61de85f68fa7002410f8256831701540c587a511961f4a56fc34d15be094a699c67b03a217da698c4470886174a697ca990e6934b634d860099c314846558ce113be0d0c695c71d0e6934a620584110ad9229605d80f4901f203c02a47ab914a1eaa63ac70518e9349e26d84e31285346626d84cb1491300660082569a2b102c20885669a0b1c2438589b899ff27544ef857913a52b662348ad899c32bd44aa4c658c4e1ab43794b0991be2c22621c1190ad92e9635486730de12e8e1a68af984420c4a2cdc13d0631121e24385f0857327bc30989f0814b2e3417f8c43014a148449a89f715f2278c1a0871d0e6a2354461885711a2234c45f87050b360ae438d459b806a148426284db099627b44f584650196341407b859b074a024424942b98a42310c17f89f706821c7439a88d51186215c38c82b9126a2be44f188cf11be22d438287030b3700d44f3847313d613d406584bf0b3603e257cc3410e3a1cd446888d3117e1c1426f871b15cb186c3108d12954f11cc247488b937a217e2eb89be85731c0415c848e8fab1124222860c8d1b247c004442f97462342211cae51a15100637986f5086a190c20b4287817203ea052c9f31886) (ReplayFast.packedGroup 6 0xc844aa48c386460ce44ba40738076115403946538512194c59448c1838e079c17482e5018e0dfc031802f053a081245cc8b9144d22ee50584e5144d22e62688a22916f22dc5798938916f13542748940916b0e0c18d48b3806211a404048b18e721ccc29685410e3e20ea44fc21d043e2044031489d843e2d1244cc7231599221648c800890f32494004486d91da0022435c8fd0011219e488800890af2454004485191e20022427c91d001121364948008908724240044841888a30e241fc90b001120e601180088d6f008435b43d3888a0f4a1e7c445079d0f4622283d09023243400443cb887a0f2a1e4c43d07910f1e21e83c687970e841e543c987420f221e3c3a1078d1fce40887f28fcf20443f347cb90221f2a3d1c8110f451e8640887a080ab21e402a400590f200123cfc8790f3d20ae43c882a88ff22ec23f47e391761f8a3dfc8bb0f7d1eee45d87ba905322ec41447b3919a1eca41ac8cd1835092e466824a904f23344364823919a208a3dcc8cd0f711e6646587988fbf232c3ef481f9196209a047c81f011d004e40f80128fd7207c3f5470391861c0a3d4c8c30f511f5e46987d68f5b234c3d647a591a61e92404c8d3101101ce44280728f1322143c44833910a219a407c88510691ec645987b0901b22cc45847ed916622623ecc8b310651ede46f87b68a2f237c28b41a991be06a2381c8b90e051f5e45b87028c83227c32047b7913a190228bc86b0a2d11fe427847e8f6b214423f47b3909a11fa213c841084d1ec6421842684db1fb413641a98fae06a23d6c7d90351023e3db808e8f531ed404747a58f66023a039c7b100e501563d680548f331e9402a47958f520152009c79900251e263ca8012800b1e240024807865a2aba3fdc4cf1a6d100668384008fd3110441c47db89a2332a3d5c63319a51e063b68c508efb184c2f646bb806a2ce2353c6211521078600c81e08187005c06141e38032078a0f2c01903c911fe1d1847e8d4b1104353445b8876116a1dbc39f076d161e22086a48b0b10fc2c343b5887e1612016c39f0769005600a802c8057005401543cb80360f2a1e4c01b07910f1e00d83c688b310ec22c445d88761172062c01701891ae61c1876a806f007401b4471888611c2237c44308dd033e00f80ce81a3007c06846b784ea2b5a31dc4490d6d07ce01081f28bcf346453f459d88921ae22ccc4470b3915be22385988a1b112435d448584f23362076c01d01d9045609d8114848b111c2218244881327641bec61b13950d7664f873485d70f3465042998f56015213bc80f06f9092e3c08004848b17345134221903e20320e2c8df100d00e601c8b8d120a279c0e2807b04320bfc6748934843301ec5be41c5838a00e45c6890513ce0bfc49a8297053a339a0e2c039171a24144f3822706c209c40e289570a7e0bfc49a8219138e1c8c65588cf11be2d6414e88dd1a42018c4fb80c70e0a09da0e2c039171a24141138219138e1c8c19581c513da0bfc49a8b591a222f2462a8ab513dd071610c89c706561c8c154803904e20d8448289e713c2240c11380a50a62136c65588cf11a2236c46a88df11a6207c461829d100e22fc3fd885700c60c240b581c50122052c125814c843300e41388b8d120a279c1c0829d00c500e601c820f85fe24d201cc245138e2e3448289e70e5e0adc107821909b6132c4f68c2913d62b9c4ab835d019607ac29f80a300720baa10cc21902ee1c8c48289e70e5e30a40ca8193031a14c40318cab03d6233c46888df11a6237443f88bf0b66088414c8ccb13d6032c17542998c1e2b94143820a8443112c48289e706c2348413f89f70eee1c143ab82990e35083e5c6820f09be0884143c03513c5083e12289c7171a083c10cc9570a7e028c65588db103e1fec66881b7043233da107c245138e0cac39182a9171a3444143871b117a230446488df1186207c45a88d50ff61cd41078409048a271c5c6890519a206dc242802f17120812242c90513ce33a2107c7230656230446188d50e6a14ec45e88df116a201c1548361061614341078409890a1c0a143c90516aa08663078207199e07bc68089e2841f0d841958723055224144f389e513c2089c45e88c11192237c461881f100e237446a87fb06121ccc668820f0c9e18ec0db81a304aa1024021883f1a4220444fb87e90eae099410c41c58a620cac6688c4f092a15bc0d184770bce004400281c50efa232c3ed4245971a24144f38245050e255c1a18ae303322b9c1bf8ce895c7279c482828712ae14fc4f684db15c6348a575c8550e352b8e4f681770e5e0d840b28383033a27dc3bb807d0e3a1c1439a88cf11a2237c46988dd10fe22fc3ab85b30e361a4c14cc6c50c1e1bcc4f94287869a064c60b4245971a24144f380a5048a27cc1438957068614fc0518d1105320b9c67482e5019600bc0f789eb044227c42398b4f0acd0a664f9890513ce1cbc1c1837f07020a644fb80630e3a00bc39a8c5515d50a6626d89ed120a279c1c1837f07021dd45718062850f2e3448289e7069a335a122cb8d120a279c05282b7048a255c1a1853f053227b46918d1112ae14fc48289e709020e0c1bf838113ee018c38e802f0e6a0884546828711a227c427e88d313c61f4e45f82a18c361c6a14cc9051a4624144f3836107060dfc1c089f700c6))) (q (q (ReplayFast.packedGroup 6 0x2f4e5e98ccc91bf1c74386869b186e2c64467839511bd395629f8b2a80ef081c03b82089ca714e458e4e5186860cd44fa4e4f8e3a32da726c38306bd392e4af84169ba337442d54db5878a1c3c26785791b69392631583cd0c19391e222844709853916196830a9c87112422387629c83327c3984e3f8e3e195c3994e3d8a4e15d42d74e3b85fa271a71cc1b1040937c66f885f09bff032c27784c0994b32945ce4aeb89be0eac29f8aea8a5b14b46ff4e378a421d1a71ac5270aea16aa664ccc9104200b2719c3cd09ea31ca718c0c701f1058e07d816301ed38be0f7820b01f603dc0b18c4684bf098c12f86009c5b19fc1ad4e2b814638a61d58b689c4f13b425d4e2588961bca711c5c511791f0e3e187389c430a7c376465b8e3e196c3994e1f8cba30da70ec9750cd6275a331c88d186d194e14886630ca5386e43983b49c3314846f84b15836e2c5270bc759166e16ba455c8ab0ead38564708e1396de17aa708caaf0d3622aa707c0af093d38365878aae9c17315c67a4e09991a1ce2703c5db03e50b4604882d09c0b1a6c4ed4e038cba326a700c5251bff1c8439a44258e6a1ccc2128525107537f63f688589bf717c46fcc0911bef06dc1664c9199221ce26fac36f1be70dc45944df1874a129234fc69f0d2e2ca258ecb1d0e69307e2298619183d37be64289d09bdb05fc56d4deb81220b326dccdb910fd37566ea82e49bd3020c0614de791061fec2464dd78c221c346eb4d2d8c2234b2644c70f0d3632226f2cba50e35378e31e8ade9bc302c41664ddf87ea37761d285ea97bb05dc5ee4ddb853e081a6d1cda30969376634287489baf1a6c2ff46c78d8e23c439287569bab079c4804b1b963616ba57ec2e505d20d8405d8afd0eb5374e05884a09ba32c6c2464dcd8e4a37326e7c473095d37363938b289b97153425048f188ae23c265dccbb0c01372633f8dc786aa1d0a6e2c6f50dd609cc2864dbb88a636ea6e1c6610d9937062a687449b7f1a2c6dec4350e8936ee26c85b29b732a942474db78af216aa46ec8dd12e936d62ff889b112e20cc47184af1b671bf46be4db188e6123c2578daf954a21826d6c5eb17072e0c2464dab874a12726d4c677082d369e322868a9b4b059c2cc4da39066226a6d0c1c912012cce59984a09b3f2ebc1df4d9d9576180a6cdc9ab0e46270a6ccc70311a9365e19b8325131d35ae1928d6a9b2b0a34332839d15921cca6bdc9571af625da6c9c27b04fa1d926c8c2750362088a623c2a3188d2d9e1d584e10e260f146518b6710a6216455d87d90bfe1b041f14d8f839e0d1c1644d8d874a0fd26c5c46507f936261df849c9b0f11e423d8a9c855f0abc158824a904700b4411879c9b0b02c46594b19986e2c643664d8386c232ea6b5c31d066e0cec4c789751ad60b226c0c2c9039a219a6bfcaab11ae1cca6bec70f0af21d52650c73316321b2a1d3c4d9092a32841d38b2896cf13345b34d7b86a635e2595c4cd154d113e36886cd08ae113c5954d79859207345a243f18ba20fc42e74d77958e1cd20abc10502ad35d646a8c25091935ce2eb85db0d19054e0a9815d0b5d35c62ed886a9adf1c8c1988ae89adb1aa43b148ef91de25645944d6b839a24026b4c325065626426b3c3730ead359660d85e11689358e5bc89ee9ac325ac1a989869abf176c4264d5d89d228326adc43b087e16aa6acc3a3073e123256ac43b08821b2a500c09115a9246e5148a0112362ca26abc6950bfd355637e872b0e5a341c65a4d53856a1e0a63fc6cd0da209a463f84589aa328d420b4d4f943e105a620c6831881353660d867d13e5352e33f86851a911a0e33c86831a9328c420b4c4194c228ac6204d478e1230ba6a2c119016d350e0c185b29a8321b40d582e499c30ad423b87d68a8733842478d070a8534fe0cf8b449a6f0d5c4ab4d258aee16ba59ecb3d13ed348e6918a6f0ee62972691c76f0eda296268fc43b08821b3a68ec41b0832125268cc35506ae253a68accb50f1a0acc56f4d11887610fc2d84d0d889e14bc2d54d07891e108424845438f0e21c42a14127824e123a681c475020a14ac67085169a030e8c1cf849099ef28943b98a2e99cf27dc3b689f299c311d4283848e82af11d429185750a2d05560aa81570eb133661d18ade98e31ca42be8c7099af1ca41ba869f0ead334e56f885299a30da43ac4ccf86d22bca665c1c10be12e165c282c2997707641724cab8d361c343aa4ca188ea148c2474c7186ee1d6262dc0fd0ae2147a455c8ab0d9931463498764987302ec1744c3582060c3a614c0bb05d9306e4f38416982f0dbc1b887948eff116c3bf88449803216455585f097f722442f84bf78e520da45664bc99332105a5d1c6430c752df617282e902de033a5b8c9b5082d2d765b886cc96ab137404e8533091d2ce63948acc95e71ca45574ae3959a26e256ec455089a29fa56bc357016d2b363878bf6955f1c3434d875695231e5441483c894ff15d42be8b288b47168c36841a9842606a2494c477091d24763308c70923329a42ef8878922b07341644911928e242e2ef886c92132d3443348f1889e2ca2476c1b705910426045810916ba031246fcb0f0ead23765a6890091a708543f4478584221e12468c85310fa233624a85b3074a112c1fe43cb887a2b741e548cb851a1b42461c8c3129e) (ReplayFast.packedGroup 6 0x2e827bac38f05c93dce17b89e69ee3135438d4f679ece3dbe7b48f6d9db626627b5c1c910213da617e89e69ecf0d2c7b2c9e71ec70bf44cc48bb8c521f52150c2fd1e0a266210fc0610826087c0da8222844b282c45d82a0843f089410f88109ec312ec5114f5f9c8628e2112c061082606d41124f5d83b23172794c28d16b93c3e52f8f2914a92d763308f0f0c222d727adcee91e22018a7a9cf531cf53d0e0488f429b5302944f44cd583e20b925f7c70f1339011e1a6821f008e2fba5ffc2730b392fbe5ff800719aa0a745f749298e3a2b32023c929008d2f163428da8808f011c5e24ae395c626ea2f9c65d0be536f66de87429eb31bdc3994f579b3a22f25fec007108524a61a6810f17f9025604a89289eab1c9c2ba87550d8216aa7a9c69b16b93d46379842d0dd93d3e54c8b9c9e9b14c426d8de49e97188464d4f4996161c6a7a3c75904d61d527a2c055114d3b963358ee49e872a945638e409e8306b44354f3f8c8e0c4a79ec0b309493cee33485350e713ce629f847309921f4279bc02118893a760568e9c9b6715c435c4d95901e0f8a68fc6810ce63542363c43b0d8d31fe00c8c7e9a2b131c6d945439a02150a460c33b1b291fee00388c08d2314c438e8735119e2c3c6be84c718ae11cc3878579095e2354612848d11b2220c3fd8acd04d630bc0ad8441002e16bc2d5806f0f2a20a41e484190f32211434d845a8d131a24207869089270e7c68a43a789260e9a63fcd1f18fd113e68f844e8a8710fc2a14e2f8c5238ba799c7131e653bbe1cf8eee95bb10fc56e4eed8e1e3bb273cc4c71cf11a7e220869e91e310ec478459b887e166a681c72d1a0529fe21f8a7e8b8b1c4c2e247c3867a1f0a664c39f1991361e1d18d8696cf18645b348ef92ba23ba039c18300e52dee0108b7a990301d46404b27800e2c9a65cc331197132263088c8882af1cb40ab41a9856606a279ac615193539963888e649a8f132c6a343cb80360f2a6a5c0ad10d91a0e33b8d4a8ceb19d43414d8b939e105a420c02310810f4e01183d287a3008c1e8482d89fa362a3c6c47508ee1e344168cb5078e355a6fec5190b31124623983c509920eac3018dfd09213cce26483c508e618541d585f1110e223c62b880f159612cc1f2849101760094798c09101ed03460b180d0990332040ce4f2f88a618641f14f2d86961d12665c3ad19953cae4ca8f0913393ca65098f0914953c9e30a85ec9e4b0bfc78f4f2387561242790c64f1bb93c7e18089909e3b07645834f1b958e1cc260ec52118393c6633a87429e2f14846344f158cca298a789c83d109d225e44b88e315e50f3e01183ce9e2307ac1bf82e49e1f06f4786c6611cf53c2e55d8b0f1cc6360c61e4f098c321a6c6da4f07813a31b2782c34b16613c0e30a86029e0307bc30686dd040d1ede10a87b69dff0d8475e4efd80420022775c0771dd53bee0e4868c9df311540c485b29def11542d84c8f8c2a323a212ce3f08493bd641e886c9de70d4c6424ef188aa0fa2777c3a9075a2a72776c579159a1bf42574eeb806e0822774c2e902de0b92730c17309850bbe73082ee9da3252c768892e9dcf1c743aa4ee587563b4a771c66b1c25382e05d8e0a9dc30e0c3b24edf96621a3238ac2ad0e2a077410981b90c061eb444a4edd8d2a08543204edb9662204276cc4730a7e027464a4ed7877e316275dcebb05d13b56419888e8fef19840de87f71cf53b4e64687369da30cdc49a4d6b9ad60cec6c7892c8f8714e40c287c299f72a945638cfa9d9f128c25083a50a423822599cb330945008600f802105d13b361b0883c9d9702cc1664ec98bb627ba152c20700ee0a92763c1eb07120b92762c65d1afe39f2761c83d16ad035e26980d69d8302ec75fce6b05d13af61728ebb80422e2275cc665186d2bf63878afc85df0bbc49846058e1a2aec38e8b290f2a195c35087b70fc6181475bc1a503c10bc6386836f0d461d5a177c2ef05e13ad610381e710d93ace21886f49b7306142998db89d63131c29885790e3a235444088e30e6216ac3608d7c9d5f072443640d78e1e035a756cb5b0591035e2bc80d69d570dcc59c4ea98cba2c62753ce7505c93a961648ea38392215a750cd8f05923a7e0e488f49d3b0d241654e9b9d220b2274cc2c91d2f07244264daf92a60d5c06ec2c901b3072443540d788e6035c06e80d91b5e313a74ac2c91d2707244904e6f9cde0b92748c1c911093a3e1cb8b1c9d1b0cec5ce40d789a614c42d7887d10fe315c5528c2f01ae2caa745c3f71d1310c41e04e8793d60a344bf4db388e61c4c2bc8db30d36076457e4e8593d20a344be4e8393e20a344c246638cba198c73e4db38d361c3c7318db3112e02ec47182e706c230f26d7cdaf185d3a0600e8021041539fe0e488789cfb197473dc6110bd90b6616c8aae9b7336e42d74e798e1e15e462b8b0f185e0b6c5664e778e1a34b273ac1e710ad39ce0f388669ce3079c4424e6f83ce21e2733c70d1ccd39b61a982c69cc3398417889ac9cc30bec7304e6b83ce2d5a734c6430a19399e34d88cf1576398a6d9c5790d36398c44d88971066238c6d984b09ccb0ab41b982de9cc7184430042f193220bc449a4e6185de263272fc0350419124e1d1839f09253976019820c9cb705a40674e59815e13ec24f4b2189d62c8272bc1f105d1)) (q (ReplayFast.packedGroup 6 0x157c60d42a18a9a0a824afc87b0b0924f637b8cb680b7016c7ad490d80b62f12023c05b008d22ee02d8e2e913f016c62347fb80b61fea20bc05b082d086602d82189023016c69046b980b6301a224c05b19d1052602d81488493016c124444780b62dea222c05b1545110e02d8ae68837016c57f406380b6018a209c05b008e2d12208ca6b0bbe2132205cbcb13ea0d044bb43199ca225b419b89568543367c24e42598bbe219a111c07900fe082a0ffc5df10d506c62ef892080c30f34214405f8b5e106c2d8405b80b61ae40ff405b8362017c02d8a1f00c2289c26d841080c306c458c805b143e017c030893d09c61c6a030c05b143e017c0308a0b022b137c38d406180b6287c02f84fd0e36279c26582f7144628c44da405b80b628d408a855513ce018450584f706020bf449e8dd31331018602d8a35022a15540d88443088e188c03084c509d213542e6893d1446391c0708b20822b045422284471ec204540d88a2700be13446638a2b04b234ec5054115898a017c408871a80c31c6c02fc9e71ed226640308f8500b628d40d886bd0826102c5d5805f139e0d2c3a482c903a61a2a02fc1b113ce016c51a8bab12f60a34464881d117a2c3c182832100be112451c8e430ede289c0c2818712be303449e406180b628d47b4899913ce22f4587811505ee26d402f8a391c861cf476d405f939e279c0d8806100be1d34667838f117628b208ac9e7022a363c4bd4115844e016c51a834b00c2017c20982a10596088c08a8318889311241ce4811963206c23eec7e3182d1f561e28f2e88930d841b484491471115e22b8d428823159c38d8a2d0c3a104235cc7090e16288c6c589b484b3111422186311ee9080601a8b328387197430e8f4c80b7016c4f34139800a1f740e1405b84023dec0d886bd0826102c3978687063a0c9419b833b067a273c4cc897b12be073c486805f00b60b3c44f8f8b02720962100c2011f09091614686b8840308046988f630362197439988d5167e2c2c30e8301127a09143ea8a2d1bee3b12122c72f015a02c4694881103ce0ba407280e1019609143ed8a228fab07bc3ea860f1bee17b25bac3c5095d2c6630b8f8695ef0d4c5f64abd875e17aa45dc8bb05c904ae3328732824b04ac09285ae824f04940934a31888a111c15c4449888e11243b548bb83e22042409caf715e51ae63328b188d07309c39844118bae28aa112c0bb0969087e1cd83911c2d08067bd8a2a836306c40ffc93d0602279a0d8c201146a1124221821f146206c437586ef0d061dc44f38a3903fe13e427e8a0b0892110c10f8a310dde102c14f897b05ee0bf44da8999044a28b47b38a2b03a634d2112c1ef117507fe0ff8225144507fe51a8a3916ea282c38e89e70822104c205829f12f60cec17e899903fe392c55e809101623ce450f41ff832a02b407d81ff05991a0e10084490886087c51881b10dd61bbc7b9844708923dbc4f387770d723d8c14f835f015a2af2100c4490886087c51881b10dd61bbc3b6877313ce080417e8f6c8403289c141831d1472279c208806100be104c20582f705fa0c044da8999127a0d2c1ab89cf071e392c1b48185073a204c5878bf718c6288a0d8c21f1462018402f84430892279c0d88a350d061dcc37882f705fa26d44cc82011ef20b241a5881115d70e3c41e48b9891617c2341ca310d0618bc51546839462279c0d88a3511720bf44cc8a270c1e1044209840b05ee0c044da893d0c661a0c505871b117e2a9455e8091015a02c47258c6d143d2af67b582cc90b70d2c16541b193ce06c47b141d583aa32ca112c445088e13cc25d41b1844a279c0d8831d067625ec48a8810836328c45138abd0c1e087c208805b0826102c31786290c6628ac5168a0b10b628e47af8f6712f6073c1668e391c962bac50f80b1006e012440882050362095271cc1cf00b602b41a98037102238e41294f678cd63a3446a8301167e24f479a8f27143e06dc6f04f5f8c5e28ac3148a2d0c66282c100829f12f619ac74688d506022cfc49e8f351f05216e42d8a30957b1c1455e8771147108964f38f5f04493d960598ae09de706243c74225946228e42cf862f0c5218cc5158a2d0e0e089445f8ac71f0a104420984470816112469886b9139e0c9465c87330e6a392c335853112f63bcc50f4f5f8b3e279c397821f1462110c224874d0eee1bc4382860f05ee0c044da893d0c5e0a7c3418a2b12f61c6c19d8f4e9b1711142238f7e8d07111422384c50d052af63828f5e91731c147c0485b8ee2390a341c2b9117112f61e28abd1e69087e5188f6708221a0c68f821f1efa19ec515864f097a1b8414f885b040d34c62088413088e102c22487230e3a362c35c8a3890b7073c7b244bd917628b43098707053e1114221844708921bcc7c686331416216c39988d5167e2c2c3be871b044a06dc26284d509d208146988a23127a039c25e485b80b60c747c48999039e0b1c1028037015a216a7c6c71d1ebd3df67be8f729f170d1c18c4f89866e279a7c3ca2d0bbe20425bac03516e93e1617b89b49f07378450f4f679ece279a7bfc0cb09853d9e7bf8f669f033de451c4f7f85ee26d47bec1e710213d9e7b3841308161a3c7bdc5db10213dd61dd83f29ecf28c47b38f751ee73dcc4da4f7580c2017c7ba8f798eda390a7bbcb6f098a) (q (ReplayFast.packedGroup 6 0x102427f80b1059a074c58984c50e3603ac20484ff01620b340e984c5117a315c55d8b0f168e3eac1b0836905c6274c4e589d703b2323a5a3c4c501d6102445e84ff01620b2c1a58bd9161e315c6668a191f4e2942589cb13142a188452f4b138c36184c5a344099e6e13bc27a82e707a203a464b8361098a10245208a0d12c2186c38d89fb121e287426288bd1f1e2c3c29c8759148a1ca477e89d0881313142048969030a14cc70b871d0e5229a477e89d88813131420488e711c6220c585871b0c362c4a204c4c50eb21d6c3948441187a3bf44aa89cb081223fc4e48bfc987b1d6c2208ccd140a248c50c896d0c362ff62998f8f0e3503a605680e881d73cdc5fe80eb0ae215e44f580cb09ea3e2a075cbfd1e6e27c42628c3d0176032c07589eb1f3e27a427d8f8913c53e7e4f584c51a8e315c45e8be6939f315c55d84af0dfa1d644e78602987b2ff46864be78e36183c30989ef17822d1256cc035120a2ce43ad8c3d199a271c34989f313ea2f9c3198bf9113e018c56c8b6b08d219e43774d0d96ee2d125fecd0d1e6e13147d78bfd0176032c7d082fd134626544ce8f898c360f14740c71b1a1e12d25fece811a1a3cdc2628fa309fe3e847d48fb1015e3e945f382e706c20e040318007124a2ff4666868d1e93186c7a44e819a1a3cdc2628e810176007c06580c701d63e2427d8a3b148215e47cf88bd18ae2c3c25886fd1956290c319889f17a2219a7c4c4c509fe3ea47c48fa11f633ec47304fa99f5239827c4c56306a22c8c7c487490ef219fc37286e116d53a066868e811f5f13ec7d64e819d0215e42b88f3707a2130c7c24e819e6e398468684c51d023ebc7d8c2fd1b6937ce1e2861b0c0536d647b8993132e26544a8899d078a186c0c28f490e3636d445e88c70d421a8c62b88831dda15cc77b805f1be53ebe2778fad85fa266a740cd0d098a3e8c27f80af1f4a3a047d4c2fd1f513eae3ac872913963e9c4e94fa9932a263c4ce861b1e922fda7d3c3c51dd93a062b18be706a22c8c5fc87490ef2018c37286e11d013e96017819301e53e8e2778b7710cd33465878cd09f330cf43484d35831a34d2686c4c51f323aec00f80c71e6e13d405d8e61006a3e7c6868fa18af23e12686c8bd161e315c68680631a8e3c4466889d29f3f1c6c307861305fa26847c8cbc116ad343603288bd118e315c58788831f223d9c6a38a211f3e293c34d8cab1a1a1d6c39287271be93e7e01a8633113e2f4442b4f9d8c1e1c6c45e8b0f0c6638142bc8cff199e293a200c14708020b8a702c60f0c661c6c45e8b0f0eb21d6c3948e049f3721f44408c57161e2c2c257875b0bf61c6a7c9c6fd1f253e6624084ff1f2f032c75d4e6185fa268a668c72919a103a6065802105ce0ba4074827b01e600bc7308062824f049c2d74b8387562e0c2f84f499e92238a5c3cb870e352fb618e8c87063a291419e8bed12c13bf61a582cb0592039417481ab1df90e4e348853107253e5622685aa9f27325c3ac4393999a0e4c2d74f9187420e8c4fe8579095d3e3e46388831df222f458785af0b561d643ad817d089a1a8c6e64f8d8e520aa456f4f8b87a2130a7c4c7490e8a19e43bc4f87878a256a00bc017003612d27c2c2fd133909d61bf82e304ea0c4a623c01d188d3e0e18f898e9f030cd44a7414d8aa20532725c1851c953dfe2bc8d469c4b0a0c7124f7d863a0b1a7bdc0bb1a8d2a9e29980a3154d3dae4f5857903de3daa7bcc9e30f5f18843d74f75917a1c6a7b9c5df16ad3dae62b8b0f1ed61bf42c1c58305d130e62bc8c571872351a7b7c21904093db63918ade9ed707bc6338acc9def060c77b4f6982f206043ca4a91887a2a427b3c017003633d44894f6392c62fdc4aa4f6194a22fdc4ee4f5f917a2c3c5fb4bcb9796269c19d897097ab2f544c7832112e134e61d58b6f154a34e46344f5b9b2e28e44d34f3985fa2d5a797c5791db7061438e8e4b8a720cf458e490992122912723c57916722bec6174e4383de0ba477480eb1a512ffe30685dd17fd379e23988e111ce2a944198de681d303a471cc193088d2f262a7856117912fbe0ff8bef135138be0658b770d1907fe38381ff05fa27c2485c2fd135907fe385890b03fd38860f4886a99bf0f94035802a9217242c66f8e209bff20e46ff4e218e12383e17e89ea98cb11a46324dd3812203ca6cfc0cb098218241744d7f8cba35fa6c5c6291c4135d62ca87629abb05cc1c64d4d89de2f1a485c2ff121534ee07a80fb019200bc0314d358326018a698c34f0e8534a644f8a8c9a43158c7074ad983262b62674c6eb00fe1bb265bc021102211225e0c1e7178132ce65984c709b2283a659ca3b099e2832613c031184d311e0188062984f064c07d4c078ade1daa5e2c6f9075613642464b7b836e3baa590c9f10bbe2d1258ccd751a552bfe023886c95cf138c6ae446d8c5211b251cc2b7147235a419b89c694732b9c4fa431f94720cd418f895495cf0c7c4ee4aa393d20cdc5224a39938e0ca44ab4a358e0e1c245264a318abe105a516ca2d14c2188450b4a2d8c4618745094a2b87e6289e1dc8416880307ac031414188d2100205ac1410169288e33c8444943f27cc3388d4c94171db45d4459790221d9c3b285970d62018a4f3c3d10975104e2098976939f07644dac36105c5266672d831492f7) (ReplayFast.packedGroup 6 0x27cc22589e30c5a27ba56cc0cb1a190fe64f8871d132224140618f9d07a627ac2bc84d115b2087c05d80c713c600d45e489e907f22e4c53c89f317971c6c09e8caa979313442bc84730d2230bc4308aa5057a313a57dca8301862f2c7ce8d9715f602bc17e84a10bba2f2257dc5e71f0a15e466e80bb05fa266c4d38c2f15f630f25e5ca8317ce2f2c6cbcd971f0a15e417e89511db6269a5e5cbe71796365e2688f8497972a0c5f380c300422f2c6cb80c71f1600bc01a80631e223ea27c5cd97018e02bc07d819300c63c447d48ceb172629e438d88bd161e0bf47c54d97815e03d47d2844697973e1417e899b134e1a446cb8bcb008e3ce25f3c0c31f392a0e0618a83120a2f9c7ce89eb09a230167b588bd0e363de401a8c049f3f2414602cd0d018e175c6948c0497cf27c47cb89eb0af2134410f89e3120a33ac4f786130e3622f462b8b0f1a1a02ec06384b117261bf465589f295b315e4268821f13c600d45f380f9117a064c0c68b0f08020d8456c421f8c360f1410f4f298b5e1026204871a95073cdc5414b93806a2e4a735c69b1e51325e01a83f9877618c41fc4bc194be18c45e0868c9873186c64b4c21896a0f145064a83818630845418035187239ac1e982fd134626744a886130af213440c2871b117a231c44185b108963c2c1fd8f8f8c6626927abc6331f1d2e4e319889f172539ae61080c3019631cc5bb83c31bfe0ba40ec82fd1346266c30984db1ead2c16582871a987330840618f9d178e0bf44d1899d1336179c309871b117a39ac61c4a839842030c1e88c7305fa268c4ca899d150636d63098c97878a15e410fc21f0e3530860108c21192e030c1e88c731f0a0bf42bc89a3150636d2610c0211842325e6758c969f3b032c639883996ee20e2675c0350c622f040044c219842325e17e89a0843f087c45e4c2181860f446398c2105fa325a610c3d118e630845e38cb31f5130861a88c20992f325c4d14c218c5e3c440108c2100c6227c6754f9981622cca112c4c71621087e62b8225043d3e4e63989ea9b47323c26783c51b453c2e34d8f0a9f1f11a41fd497b8a9a25ea7c5c98f17ee26727c4c34713113dce7b989a2969f11cc5a7871a9eaf3d5c38d4a8580be2a145944f8386463e0a316c3bb0c5a0fca7b1c34b05913c265638e4e9d4b01c42d84cd18bb6215a2ecc5d9082d056e330898a8187030c79b8cd114a629ac52e84c51d4a26a478484fb006a291c2398f63012202b474b896f109a14cc0f3815a9ec7030c7528f61995a26a2795c7230c1e3c3e21787349e13294c52e8a37140e131450d84ff0c360f1405882cd036e073c0e9898b14ca1c6c45e88bf18ae2aec5b78573191e17fc2f8877d04d20ea43308659106a3bf645086a49d4b030c71cc2fd13ed33fe0e38205052e0a740314cd181962ddc4264c979e5626925f6cf0912412a2e7878a60939f07ac10240c38186273c5f680e515152fb606180ea95173a4416649cf818626d64f682fd133d1e2e12587e103c1087e58789ce81d72ddc44240c381d6087c06180e501d32d6c16640c3843e3cdc4f880eb098a03a44f58579136a13ec01a89e908e6030c04880ad12ae2d1429981e70392056e2478209154a2a2a061c4fb13d211cc01a8579056e131416980d301e605dc5f689570a6616bc43e887f1f36315c5528d47091e056c04b830301861e2c4024bed806a2fb24dac9eb098a278c27f861b078a3d24058871b059a22f40e98c57157627bc2578f030dfa07644da875881d33cdc4f884c509de13d417389e907a2278c1b080e90c36255c38d8533117a22fc5878aa51f26123c24680910756303c4f7421f81d6087c00f80e5173d2ff6309842e968f303459b8b47059a2f660e48866968f15e46a3886311c62fdc61e8e9d13b92cde75182cc8813220c463421f81d63cdc2628409168e13ec01a821f148229342bc8bd913b22fb45fb8b3712d12f662bc8a41098a3a745fe89691f3229a210fc03509f63cdc20483d3098a087c2bc8a3b17b233fc1b48f9d17da258c0c285330646325c38d861314962f0442b4c9786d21ca445e88c9118e2c3c40e8883199e1d5c1ce85b3149e1a4c141844b041a1bbc1fb81d31d112f6627d8a3b006a131474e8963030a14cc1c98a510e3a0cf439a88d511b2309458588830e3616cc307861308960fdc52583a503a637ac24a439386963a9210fc03509f613141c9871b0ace183c309821f17da2f6401a8cd1192e2e0451f4c97992e2cde59b8b1099a300d44b38b818d762f045c04c9788e63d8c5fb8db9192e275a5eccbd913a6334443e4bed815a38e4079421f898a3a745f68bfd043e291476d8960843f11cc77e871d0a62087c3484efd92da298c6dc8c9783a637aa61ecccd07221a425f6ca3b12c62f645278a4b0a6621fc5d981d3158e25fc1648339069634ac5284393898a22f44638b0f11060e4c5f68bd91ec62fdc58889d097db02b46068fa501e63d840c68ccd06c210021c9c8c7110622fc56384c51d3a2f645fe8393148a25845f68e4e8727231c44188bd161e2c441c9896c97fb0d2c1658b310122214443384731b712f6651d8b1112c52d1e0758409056e3cdc26284ff01620b2c16681c9039e074c5898bd9168e15e442b4bd9949a261452f871b117a22fc5878ac717ee3a344ec834b14d12d1e79b80eb056e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c0ab8e45185a31c43ab81030422084c10a811b10fe22045528b0b0e36078c73280c50f7a092c41a80a107622d820f1c69303b217f44f88e491ef1046e0818c7113d60dcc394853309b6240c4f089e501a6046c73280c50f7a1f0441a829908a2350a08dc7570d261d64482890313c227940ec811b13c600d472489f1155e27cc319820b0412227c1628162823714cc26d8add0b66060c08d8055074e1f9455287d303c530e630985fe852b16cc1318294980b03c46028c2185ee27a2604cb3110cd30165ae80f117ce26447568d37069614cc4e38c0906aa30144bb4c0986e61ca426284ff13d600d42bc84731c8e39e470b80bb10a605dc6e9848e980b131427a89e31d5a0c7469b834b0a66271c1b982ad16f227bc1d586210e3622f445f81c516de34e4616822d0bd52fb6310871a97cf0bdc0784bc98a6621425b1c441087e1d6a5aec2f301e1043e1a8810e90bf1a6c5ae47cf838e21aa078c01d135a26dc078885f131a1f3c40dcbab12e51f3e06e80c309b636bc0c2853313561ca470b8579137215f41918d71137a1f3c1ce881710362c2c441871b0b66183c3108613089626c45b189be8f9f0364299818509b626cc4d788fb050a0a341458799108a21ac166819f0122201c3e787cd184a21fc5b08c690b660ebc22d485f803a242a078c01d01e225cc4858bab131903c600e84db135a26bc47d890b131a36bc0c285330672037406189ab0e52385c2bc89b909ea26c407889bd0c420eac38d88bd119222fc4638b0f103a2dbc4418757073a30c42d9828515b903c66d78339030a03c41ce881716161c6c30d885e81e3074c141828d138218bc10680f1059903761a580dc972719c420b4b478a9a157c6b248a991e2161c3f488a908a21e3a584c57909a216ba57ec989064a25d23a5c3590e952a2e1a583131e820b22518c7451b7a1d0c2a889e78ce2353a3f8c5710bf2279a363c0ad10b50e6e38e839b07223a3a1cdc71d199a385c470839b1aed0a5603880550d8e1fc414a48a58a9a28c23dcc313035a2d12248c9c31e5e26e2208c17d1de505361ab8c84821f043c0a6406d80da3a92061c36d06d226aa041c3ab1715007600e80c30106007c1f5ce391351020e00e8083148d0c661b08c7c814f0fac1e84083803a27dc52e80c30632020c4b781850a66029c01a8c811436104426d861b0e3622f445f88c718ae2a9444185af0ae230fc5298473078a123c67a80911149029e00e83191352030c74b8a5d010625bc29984db1f3a294c23980a70122123c4268aa503ce22fc6048208814f007418c8f60810712444d4400f88e6186c1e2871b117a22fc62b8aa5096612bc247848d02ba020c0078de9014e1ee43de4491815a32b218cc01d1c7103ae2258d8c803b030c18c801d003f2a0c00f401d803a27b448280c313d2136c0758d9f180903ae00e89ed13d2136c06189f101d600d44f183d118723e4a075c0c3003a27c44f689e909b624147ce83d313d615e410f89e3151633ac57e8d1513e5007618c80c301d600745418c4509212a0e01a8a5581620b340e98b328923030c075803507a231cc01283191506124452b8a3d1422292452a85e70c260f141d5871b07ca1f644624491806a00bc00e8b090af232cc2488a41043e2832248ccb308920d84248868d03ce2ddc02d80bb1c8e2762248c4730af232cc7cd821f044a210c248895b168e2dda584c85716ee038c59b4a83803a2ad2075c3190186007c79b80ea803f02c407b82cd003e2a3a50bcb81085103ae07580c3063200847ce83d319d62a2c50b8a5514b2295c74886170d36179c38d88bd118a2aec587880d1cc6333c0ec89d5040a016c141829d0d9a19844c04a17950615e42688b09178229045338a17198d2c262bc8afd1612290c2b38f0b11792c262bc8a790e3622f462b8d4701763aea57eca3f14c229e4239869b0ace3c7457e4afb83b22c22545cceb0c6610a2541c3d307aa288448989fd149a28ec52585e70c262bec59b871b12c6024445e88bf118e0614299842910ae2aec5528883092a18cc0cf848f0b6610641d9878d149d285e4638b0b11063ac41128bc8892302440568db912b503ae1e880c318e6124452b8a3d142229242f3861b078a1c6c45e8c5719ea02ec075449181860f446398021063232cc2488a8315162e4c2bc8a171482285453384730756114c6e885330a622f264b48c0d14d1285e61c8a0d1a2a285a5c9ca4d0c262e4a541c5db15051246659849115b208345e881d31d461a344278db510852b6644f82a3018e111c71844919966183c317849114be29345208a150af20eac38d88bd117e315c5528d4716d202ec79844918c5e183c6598ad9172615e45e4849112b62834204822489232fb404884910176031c6d1889f17cd12461748b7703b212444334bed82c603dc44f80bb1b462f9e0ec8205036e3ccc5ec4bc9815a03dc5a3c0bb168d2e4e6598a3b141e0eac38d88bf154a2dbc2f881b715f6258c6f58c6c95f702b459b4ad99966292c61c8a129507215c4218bed0d1926d66178c2086330c644da462d85fa27b21fcc0cb16ee37fa18cc0c315062bec18c8f9d13d613447b588bd0fb63de401a8f9e863327d438e8991018627c41fc89570632393c29c88cf11aa23645878b0b11062b641e989eb0af2134434887db195616ac10f89e90c26) (ReplayFast.packedGroup 6 0x6ac16580ad0f9211420d5c36f0e3a0e441b48361029206ac1cd488d973a19ac446877c83570b1415b82e50356074c589885106923682589cbb70a7e1cd446a8b0b0e360b945cc81ef09fa2c4a1cdc36f0e5e2404113839b06be2f9e05682cc87370dbc480834917ce0b341b0814710a2079c5bf80c701c60814104889f0c1e0e6a5f3c36f07221f241664b99828e2e625dbc147098a2e66224802f033203ea3e4c71d0a7e1cd446a8c2506c2024428a87a785ce032c753451588e6132c247408d833e00f401d8c170f0611dc0468aee87370e441b0885112d6335433288df12d10dbe1b7836d12620d846a0436f87221c741b48933090224041cd8349125614fc39a88d5184a236c5b988cf157637ac1b68931127623ac1c8839706e20dbc1b48361026a04bc01d8c170f4e20a43e48515091e1c6426584df078e0b940ec81ef0c06251a28ac51508ee042a1cdc36912660db4498836105960b941cd80b692030da44808b5d173227741aa897497330d2c7c4490186da0da45ae8b611202030c1a3897292030da41b08b9912ea073c16681471202079c5bf80c701c633fa5ccc71d07220d841a38349129e14fc631897f08e6132c3e8809117272ce41664b6192660d1c4964b5d85922ce60e78e9e829305243a6801d12870c044a14b1d9d36267a58bc1b7161b2b5c7b1830112652b5e180894a953f2a9418e8a9f092905263a6848102912b0e1a98ac30591212e1a38b1687370d2416582c90356352a14ac67b0de9052656b8a7b003a2b8c14a836106da0da41b8836f072e0e44180893b11d6252c49889330a621a446938d2b1282235446c8893184a2c2c44182e51e22052438d85b303de019475789470f1e0b3430b861b1096024468e845a852b0c0414a8777003a252c38e85310676349c69588cf11b6235446c8b0f103a2c2c44187570e361a4c307839b030a24ac5428d4b0bb6177c4a28613128d0e6e19d88c1073a16cc7128948852b0c0400e894b125a14c4693839b0aea15f40e78295030a326449542958a621c7449688eb126e24ec6c78933064a34ac46788db11b22c3c40e88830eae0a541ce4ae5808e352a571c301125d2a261a58a8906252b76774889f04092a26164802115112b5e180801d14f624bc5428ad716192a1675782cc95070d5c5988d4a94f70074518c2fd041d241613386008d0b1a1460d47a18f42212a468c351146108de11b812c919b00ec09648cb875e1252455c6fd0e4a150a454c7a705121a7c366488b89ce349c49f4809815a39b2062c33d182602b44b7401d818a0074400c9c505ee27da3e9c9bb05ee27b23d7c67d17250b4674882c6823b15442b285d8818b03144f6801d1731031600e80c505a226b43e980b11d5a0c7408e89f5100627ac3d784a10a4215e438e80b109a22c740bb88008f5f3ab418e80b1098a13ec4f187af12520dcc4e38e9d059a255c0e98e4f13de23543108b0b0fb51ebe4718f49161627c43d787da823b03143e982d11d5a0c74058801d135a34dc42d8355138e25dc1b982ad003e1ca448189e113ca131427784fb13d6278c2bc8b3911d2239c11088831c8a30b477b8101020a084410a8a85165204747ca47d385a2264400e8b8c85a3031400e82d10fa6200c17b80b1138626e453d88090af213ec2508521073520264e189b913621c742bc8e4b12a63a740618ae311c63d2458589bf0fb61884677480389de007a168c7d3018a0b4400f4801950603ea3e9c01d0f7b0bf417b898c85a3007406282fd098a13bc27d82f7131a26e44d880dd13562fdc4718f49161626fc2eb8bed1379031600e80c5023730844db40c585a20c74062801d0f7a26b448289f509b614c434882f31a5627ac4c888d516161c6c3e984f5176e046a3e9cae513c51ef626d82fd063a17f43e987bd05ee00d42988d2b11b2220c46a8b0b184a23f44c6871b0c1e0364106820904de1fa44a98185119a024407d816300f606723f4c0ad184e058c03147d3863a17f434887bd09ea1f0617b89b88f7b0bdc2fe831d0a6234ac46a8b0b13621c6c310861b111517f617b89c289232cc4421445196622142168c0c5003a0b4422887bd05a20bdc228c9ad138614c417e84db131a11444a98185067a393c46a88d9184a2c2c44180d90e3616cc163860f0896024424a83a507c232f44d8445185fa263405680d9058d0b4622882d105ee1ef2168c533098a26b44e1818509220bf419e84f5131a393c4d888d511b2309458588830e3616cc31083e1137a0b445b0445188a217f43dec2f31d5a26422fec2f708a326b44e189530e3a0bf44c680ad058e073c0e98973137a0cec33586911e9a26e431084f513610ec633088aa874f0a343308e1083c72694078c61f0cc2114c46540c581e2308460280f1003a2f9c26d8b5d13223ab469b834b0a66271c3948373018a15e47238b391c2e02ec6f38177189a278a062cead0696271c156837306aa25dc69b8533063a136c4f580c5117a1c6c3078ae513c600d408d81d903c60b7c05d80f901ee05dc04888d083c7183c3948533120627844f287ff1006200440488e31c8a30b46388757020a084410a81e313de187430987e9115200fc1d7866d0f61078e0e9820d04de336c2fc8e06823700d430786bb13de10a43098d3c818b27ac15683730e520c7426d890313c2279406987fd038a)) (q (ReplayFast.packedGroup 6 0x3c4d181ab07aa137c30d83d10e3622f402d83f118e63e121f8cc57078a3b0467a405b801e05240d584f31f0a137c30d871b117a0f1402d40eb95763274781405b801e315c67a80bb16ee3ce2007c1ab001e0fc479b81490c0a28541e98a4d09fa00d42658a8b178229dc533871b117e23145528b6f158e203441c8a6917562614741805b0cc203ac36848398e3a1f244148969151e2612393cc7d1191150e27e844301ea03ec0638c4687e335cc0a486051e6e297c52683ab0c42045445f83b1954a2dbc02dcdfb16d1003e0d5808d029212042fc800f0a86016c30283d3156e13f401a8631142d0e4e557813d0acd016e24081490bf218141e983b10dfa1c94393872900b630345d583f109fa00d45458a1714f20e4c265871b117a232445f88c518ae2c3c40e8aa516de20347b38b631072241c1668f63012227244ba89db1c0a2554683874f0cc2160441a88a8920f06dc59c8f0d1d2520e64278f0513ad1246327877c87270e4c4e943f193960d2c248405b8e5217e43a6860507a624945318a511432277430984cb09fa00d438d8a8b117a22fc5368abb161e2a9434d8d2d0eb607642b883f101f6066402d43f189fa00d45458775124a12040488c9f142e21e429081c907e23dbc7374605819620e457443b18bf205241e98605181a2eac48384fd006a2a2c53c83b108e6132c38d88bd119222fc62b8b0f103a2a947b38b630eae0bc43ac8aaf0d4215fc2c08a031d26261c16680911a0e25ac3a78b28876317e45258ac312fe1a6c74383b0920f27e44838a13141e256c4bc861308e6132c38d88bd119222fc587881d154a1d5c17887590d421d3c2cd8a238a7a0ebc246474f8672060451146058bf20f4c5318a511432184c26584fd006a1c6c54588bd1c1a29b22a1c00f0bf206ac046814907aa0f4430d811509be22f446488bf118e315c55d8b0f103a2a944078ae91ece18140e98b3b059a0c740488cd108e6087c1e2857f0b021d3c6838d0116c605242cf875705e21a84594854303020e74038806907cd2ba62798c728c0b186c08a88bd1576137c302821f078a2ba43a7c74f0bfd2ba62c0857f0c36045445e8b0f117e2dbc55288c9103a05242cf875705e21a8423984df16260b340488ae90a852c4e0db81c90106213a574c473012231ac683884f14c6246c5a68b310302260c18e8a2385160e72302c61b022a22f462b84df1ece2c3c5b188bf16de232440e8a510726292c4fe8c0d1756230c4e983ab17163cd44b1897f0e5233840df81b904660bc43c18f690739111633c87730889003e0d5808d1446003c3028ab7006a18c45c046058e3a17e40a486050f922ba427e803516262a2c1e980cb16ee2f0c4284b1394c225ac7498e8d015a35841634ae99426256c7468af712f118162fc88cf11aa2c3c5858ccd0ae2181438d860f0c2629e4509846509fa00d41fd8c3f07a5181626284cb0c0a00d461f8ac387a6293c545c633169118161e882b9141d003e0d5871d001e074c16680ad0c36045445f8ac70f923122007c5f907aa0f4438e82b703560b4c04681490c36045426f88bd119222fc4638c57161e20745b78ac7101e2d8c666875705e21f242b886a115163d9c3028195015a2b0c23983c50966003c05d853b01e600941f283e7073e0eac2cd8901051601bc19d839c9587292c1d58b8b1d1a06dc404897e8c0b259c4ac896307563cd41e2857f0b0219a40358604951f2ce44044a8b89e60ae2511c71d155e23844718ac716161f2441483991202074c16680ad0c2e214408a81e70d76256a1ccc6110cba0e62480c96715ee260a414c33b1d711f2619e8ae887331c7446f83991c2114a61d085fe883711cc2648b7483571d3417e892f0356252c5d5892d0a52251c3e4894908362ee23e4c1ef00421f2220dc1ef05d202ec35e8829127218ac20d83c3079a250457a8cc710d7343c67a48298cc218743aec4df07561c6c333ce13117d14a60d5894b029214a44a487730cce288c4a246678356252c17e892f0a5225245d5892d011a199c49c8633004221aa333c61309be0eac38d88bd117e07145528b6f17163cd40db8239045a2c341668c2d01221d72294c2fd125e252c5d5892d011a05242cf86170d360a34294894503a62c34164872915e60c841ab8e1111d22394471892b0cce20743f6880d16160e74367871b0302132c26f8459109220a41e385fe8a530a343308e111ea61ca458b41ab85fa24bc0d5894703de008429489490f9318a43e4452983de0ba405d874d0d7a14a449c862b08360f0c1e6894115ea33d462b88bd198e2ee2294c4df0c461c6c45f8b6f0bae380c4a241ab85fa24bc0d589491ad6008429489390c6621ae5c487c99dd2227c75782068a531c7426f861b0e3622fc56387350a7e24ac75782c9059a0d4c6a5892d0bb62e744a241ab8e3a0bf4497808d0c2e2abc4708ac700421c746b588df0e6a199429f81aa873714a439a41ab925a2b0c495408d811a0db40d582fd13190e5e34d86111d5106ae046836103550dbe17e898e83570b940f38f3881870bf4497408d86da0d8404681ab01862a2c4e141ab86c206ac0a38a8e83570234164836106d237541a58e6e811b24041b6836f035603641c88397059a1c741b680c31d3a254c29f873511b62dcc4d789b311f602440978135011a21aa0d5c36f0722) (ReplayFast.packedGroup 6 0x28341e789f914822b0c6c789d093f327e46c54ac3961e2aec1788b1712f20acc0f04a8b85ee26dc1448ac29053291451f826f973a2354585882900471c1417b82fd136e266c3028a3b1182283427e8633006a2a2c5ec802304dd23063108f70905329143828b9d119e2c3c666857111ae2034335871d0e9a1dd4521861d18aa230414686d1098a20a2363c1c9109d114659888510d8e02b42284c69866a269a626c6330de52a2679a8233010502361b0836906da023400789d1136e2a247d6400f8e0a003a046c08d02931c143a6801d029224fa5d9c035176520263098910872324cc63189d2811b0db41b08705011a0e4449f8a3f136e29146318c7b1476290414486131486202450684d5078a087c38d87531c452c0e2698b0298930d2c3a44c3d944e1272613c69b0355206e308881a929f253c4a8834d12e1253e1a48347129d1bee39481010afa1bec7224c0581762dda5fdc4310e9112661a5849910b52fb6782892097d70d5c6044bc381660d5c1674b89837a2e225dcc021164e00225dbc34919092ec61d28c8c97332aec0ec8978971319ac6524b83806a18cc5d84b81920e0efc218825496c718cc44f8bd084df13f401a8a8b175a09bc1e9480989fa00d46318c7b10112d265878f46963f241c0a54b17838a2aec587830912f20bc475b4b13907a24820d8c1b114cd2bfe57f893283ab0c9419d893303aa24b2574c14d12550a26386828895bb2c9c4364ac39e6e2902553c61b0c26284a50bc4fd0c66285a00dc01b0032180a326c6690bd506d632681b50bc500a63828028927b0c8c2998185073a2c7c6dd48dd988e0fd2228cda1058d0c7e228831f12a11e36191833911ba24f206ec0dd1319026e239878c8027026c0094a17806a285a53ac61517051f7619d87dc94e7135453a44bd8e2612f232ac65514e52a462638aa685d718ac175478d8df21e32009c3ad0025285e00f8a16951f18447a94a7780422b723eec33d0fb926d638989b494eb1c4c7a444bd8c2a12f2539c72b1db927e63148f0091a32fac4684007800e33fa175c4f505d5106e389841a937f006c54849a380663d5a4bcc713191d24f608c8f82924b0cf449e488b8b3e222a486c67f1a3d241e21983be92032a0c42d48f98c1e29e46618a2c915700bc1024839975624ba41bc29700c520a60bb844b0ba5206e70a8aae902702ec67a47dd864a3d6c57e8af712a91f2674e8d8f129d11265b0892e828f051c22447bd8a7619a439846c38cfe34c2331c6450bc50ec62398c6b10a603ae1e28c57197e03aa148c61f0bd50a26308869b0cba1c7461b8663072e32844678291051210ec55d8b0f1a5a1d5c00c81a106da0ec22ebc7e303c1150e4868978892716043ca43f196de326a1e5c39f0bd5091619d824487631f740f040298602003a009c03d037e00a40098bfa87330da41918812830318cc44f80d903d6081a06cc633113e3974031406183ce081a007c08d001e0e6402d87bd05ee175c030882d137a060445480d9006a18a4710820883030184416862914e6052426f862107561c6c45e88bf161e2dbc56381810bfa1dcc06e89ab0e521d5c3ac85eb0d2615c41d8864f0dda1f0444f84f3019212fa0c0c71d1d1a0fc2030c5d7079622a435e8481135e26cc47d8149137a29d42a185fd01ba36bc4d58729064601843e084cb198e124c45e88c90ca2197c587881d0eae1d6466b86c30b3606041ce4061806a18ac27e806089271ca423984cb198e22f445f81c5161e2dbc3ab87590bd61a5c2bf83af0766124c15a81030615150e35e8a75079622a40a484fd0a86233c46a8b0f1616333438d8571099620dc3e043cb8bf2188c08a88bf158e150c2fe80dd1b5e26ac6778623022a22f458787290eae335c19188c7101e22fc5b788c9103a137c1d583b10bd61b0c360839d07c605540c083ca8a871c7441483f18f9225cc57b89528733003c04683f1088a0e643de444585ee26fa1ccca7302920e64416854303a6111445484fd006a09bc404c3d3151511160a4882d03a611142fe82f70e3a186c08a88bf158e1f245f389528a870e6441681490e9a12042a188091152206c2fe482d85ee270240dc0350c6611943b9882d1d120f042078dc484df18cc01a84fd04de0822404c543115205241cc82f7101109be106826f113e110c06480f8901300d44e089bd0c66184c5d9882d12e60e94746866b1919150e2a185fd05ee23ec4d989af137a03746d7861b09be04544d588bd117e1ca46708b0f154a2dbc3ab80831e6a1a840db8bab059a25cc04881b9037e19b46818a9c8a870bdc38e89bd0c3604542a188bf12e62b1c0e788090f92254a1ccc839115200d41cc86bb03a618c4106826f1c0d0e661cc85fd05ee1a6c35e89bd14ea03744d58af311ca20340d5881a91530bdc4d848399072186438e8aaf11c62c2c08a48398bfa0bdc06e84df13561ca41c943998e3a0e622a1ce8d0cd6235459f8f3487332abc4708ac707321f24414890087e3003c02dc2f71261003e00782fd11f2311402d436f99c6086407c41ab851a370a02dc00f05fa06ac046814900b6265427e803506de032c07c8199088d0dbe01a814909fa0bf44d188f90b3e12047c283d3099633ac5458a791342269438d869b07260e6445e88bf0e522c3c552836f0eb63c442a1809101720464455405b85fa))) (q (q (ReplayFast.packedGroup 6 0x345a4c2c46900b218cc3798e691669072e0f381ca888b13bc25044439cc2110c22289f092d31db43a049478e421494398493d8e522cb2095c32f0255247e2728d148f9714fc77246fb8a66322a1dbcc25076d1a9e29f85148bc719ac2f5444393e20c044a386fb0bc6295c68d84428d1b2f6c1fa4443923e178c52b89f10d4e290418089470df63b1c2218cb7149a132c51a87cb0ede3bec34682cd1156079c5bb809101ca01fc03b85d50c1e14845a747cb93e20c044a38b3b13e229a43538a410602251c37d85e314ae25a429f8edf0f960e0c5e7834718c602ec4c28a4d146a132c239893d0a2a0244564493d90a6309462b88d5096201042b88a9314cd1f2e76f835f13e20c044a386fb196e015c0178d0f0d191bee53589f10d4e00a452046a78bc6295c353894709f2007a353c30113e1178e4f8859f0bc61d34382801d0df5178e4f88a6b0d4e297c37d85e314822eac4c28cb7005e30344b4853309b6320c0c28efb0d1a0b347b1883d03ce22ac04889d906c229dc1418a670f9624f45e08a148bc7167c05882cd196e38bc60781c900ae310463085e294bf27c437d8a5f12d22cee0568ac99df60b3252fcefb13e229a40c2833d0a7232dc02b802f0232297c346883d1156343c1b0838305060e745648cee94bf32dc017805716761a3441e8d0f1c991a9e4f886a71482247c5cf80b10df70c044a346a793e2247c26d8301128e3b7c18e86a714d20d541a58c0d0eda26144ec896914ce14cc0c28e831df60b34048868d107a0d8449e87cb142a33ac52f46a793e20c044a38cb7005e015c7638edf063a167c39785310ef60a8c6668a5f0df62614335873911aa30945858efb123e03641028a150d4e2f1408a46fb999a297c298831d09b60d1c0e78353151627641028969142a1a9c6b7872311aa3c3c6128bc486ef0ddc37d4c83863a0ce41648c83130922ae0f388ab196d320e0e6868c96931c746958b49119d0a4632e829098032a6439c4b038ac20ee472c4adb806a18ac10444338a3a320a1e0c433078127e60ff8f8c8f0b1ca41858c2d0202040c3c2484792520d0c78488e08c9b11ec23c8d871dde19323e5c61d051a0e7440a8817154a2c2c24786f90e351f1620989768f4712741dc81d48d0b0c044a644b98e52359a20fc6ad1dc1104e33b868487c31a9430043df8826255a1dbc88116050d766008e2882170d244ab408b964e2d12033cc8d0e61010633283450e71003638f86570e6100060bf84dd0a7e02744f289e106ba21843e2887f0b662b6c006885d184a2dcc46a89f9026a35bc727839b0e721cd40ac8067083e1bdc37e871f196a20d43d187cb108e21cc08585850002022c02080df096619941ef400d813a137429f849502fe327c39a88db16e604d4006835d10fe16cc03383a516aa1be460889eb1a3a112c45f87c50e360be430783e1135a278c25c8cdd13e23314309845b076e35964128848897302ec06f802507fa12e41fb435d954a2b1c1ae4d61862609e43b24d4388d21bca6a0c579096934f67578b0c801f003c49f4aff925a2bfc4954d3986ee0c2c0ac87589a5f1ce429a883a9a5b18742f944ab85ca1eac408437596de22fc4438b0f1576375c65584ab0e3509961ba830904ca1d5a693c40d082a1a2a68fc40d082a1a3a547c661151d2abe55d8b0f1cee360c55742618eaa1d6c1308dcc9a2b14e47874d0f83ce001a14ac62f0529343627d84a081ef27bc4fa8977138e19ac54d40d181a203da5efc02117bd34060d782cc84df09bc4fa8977065e271a67fce3f0cb6260a677c7350e721c8c70e4cdb898a3b3a66bcb8b13ad33560108b9e988331042b74ccd83a618bc1064cc59a5e159a661c199003932fe3848df2997b138c6624cb39bba1292652c4210bd532762208f450d49326e1d083a30965323e41e88669903197451f4c7d8b2a32ba41bc077106e081a236c1ef08d9072e0e5820687bf0f7c22d4c738cd606f47934c6b851a06ac78a86cc86670ccc7c0897086670ce4199895098d30cf4192895498c319243b14c41882a178a608c09d1ca92ece1fe884107e92cd62348c6091972a5c79a452f8a5e232a33ac675188219c45304b1782ca0e3257ec03307ed2b961c182e495870d5c74c4aa38cfa105a414c8291169285e3958ade93fb19f42b2874084f3192c13c863a93f314cc097491382da14742b7460594421812414c51d166918164fe89131651124e3258d90874f197430e85ea87371c841cd43358566084c61642f1867a31a2137cafd0676304212cc62f0dd907562f08416811b252c76881d5067a0cec192892b125a2b944994023801e008c4b0808d17d63eb2046c00f0046258449f8a45011a2a8c19d899b15ee25f2046c00f0046258449f808d12fa2bdc7d6408d801e291451f893f011a09bc0a44023801e24fc04681491052008c18e833506721e34750899a804720a451f890f143a1c1417b82fd136e266c5d5860512fa28ec604834b13a21ca412c8a4107a60e9c5218023142e22f44648a0d161e2074561875905e21d3c3f18492874f184c1d34829947e291419e882913f225f2545c633176527e619e871d13f6287438282f705fa26dc4cd86051516290c011829f117a22fc5878ac70eae30dc71f852d0d26193c3348cb513f2119431986ee93f31f9c3828b0f0eae1a4c51d81cf136e) (ReplayFast.packedGroup 6 0x27c4510871314b6265c21f843d1b9e28740588cdc947b1c4c51e4cdd98b215bc662c4f91901329e00f893a993f296c4cb4c0d981a2572641c0b1190315542504c4189f630f6180893a98231d146de8c078a92105a56ac5550e89098656a826097130cb464140eb8e2603aa1d8c7130761087e386821e86eb18441ba42658e5209925bac7291a7103de13780f68f1700643c54b1d86822e2256cc4f7187927f63898b748e1f1c3c6a044b98e2212e249ec71112791f763b689fc8ef71cbc3ee47778c5e34ca2cfc59f0eed13fe2cf84fe8a07167c281419d8b3e06722b4c59f0ad11de62cf87788ba7167c3bd446f8b3e11ba2b7c59f0add00762e9801c8b9b173400e45d18ba200722e7c5cf0039172e2e5801c8bab175400e4199833200720c7c18f003906460c8801c8b13162400e454b8a9600722a4c549003917262e4801c8a8f151c00e44eb89d60072279c4f3003913c6278801c89fb13f400e45c78b8e00722e0c5c1003911ae235801c8b7f16fc00e446788ce0072232c465003916ee2dd801c8b6f16dc00e45918b2200722c9c593003916362c6801c8b17162c00e458f8b1e00722dcc5b90039118e231801c8aa7154c00e455b8ab600722acc5590039117e22f801c8ee31dc400e45578aae00720cac1950039065e0cb801c8abb157400e45b58b6a00722dec5bd0039170e2e1801c89f313e400e45558aaa00723b9c77300391dbe3b7801c89ef13dc00e49138eda1dcc4894abd80522872556c0911b612a662988d5a94f702bc2524a5d8bbe20fa52dc2fd13c929662728566949322f451ecabb1421289626a8b74942310f422085fe93ff3a1452149ed9c7e34ba4eac1ef16f926ee5878cab13e1267e2f0800892871d4c2d7491383fe29ea3e9c4c507f51a66653869882930a7414b8062803b250c48987d30292007465b80571901175e30c8d571e0617fc41d82690bad124659a8491159126061c18c4092cb00bc65b49138e0e1c243858a49137622d60658bfe910b18cc72f44b7896e147a0a4c14912851fd65b78ba0883310640168d6508b11b7637b8c788db707a456d412b8e4604ac54c87f48c5b0ab47b6414982921f4a2f3c4fb003d05260a48a5d0e0a00720a4c62d133e39c417480cb14921c2417287f915ca275436d8149130200bc7488a7700ee2964307812b11aa2c2c38d84c5003e179a36dc62d133e052439786f70e4600744ea8383179e2b9463180c7110a22d448987670ed61dec36d86dd0d62018c7488917805e0832442cd910926105460348778682184c5c448759e9e2302439c46d117600d41e7472784d61a92195c32b15351a6655682c28d0714fc3418c10876b2dbc55e42d18e8a1d0c32288a4835f02c416681af00110a663568762829318b44cf8e910291079614687270e350526316899f14b6250c58e835513020d2c4ea831d01a60b444b289ed122e27fc51282cd012202c44428a3d0292067c52e87d305a6079c65b883d16ee22ac032802f00ee0d8405d80cb01ca0a0c56c807f0c1e29242f3884114b21c24239871b117a232445f8b0b18ae20745528d4719ea0e746818b691a0e05e41d283b507ea21d4439887714221f8c41a8299078a079410a869904d92c763168b1c85a3296c316899f06ae2a0c1684c978c52183264ac61313e1250e4a189ec991730cc3b34c3d914a30f2641c3350f0932060178d0f110931ee35686290eca1d8c3768ce902e61ae413887f9071931960f78ada98c3031c031432986520b0a622c0b108892eb61e2871319ea3b5479a4b9f8686393a344c2270d112d8e61180088043008469a44ab804212aa41bc021106d0dbe010836e95fb00845b140d9804203620c0c02103011fa601087e895b3008456c4ab580422eb2549c02119d527c60108b9e930b008469d48bb80422a4a2cbc0210b2d227e01088ba9023008444f4219804208623fcc02110211ae601086b884930084124479380422ad2031c02100c51e1619687848e6f320452141558afa05542d7461f8c6611a457e4009804200222fcc53f01460d0c2fc82c30ff21e4c56588d5193e1cda2fcc6ff0e023252033c5310c3e0eac32e89f10dfa019a221c5f9130906d62fc81b484f317e413c441f883e110a620c5f91ac12b6e56d8442974717e45d1446d88da110a1b7c36f0885198e2fc866297ff33742214bc197fe110a5d6ce430885029e2fc80a6973f31142214b3b9cae110a596cc7b08852b2663284429563362c2214a939a52110a546cce308850bae175844294f338cc2214a6b9c92110a45dc8bb088529a65d684428c4b189422141ed83da110a305c60b088507a60f4844283e307c422143cd879a110a357c6af08851ad635a84428bbf177c22141ef83de110a314c629088518ae31584428c4f189c22146b78bf21ada31dc5f90c7507ce2fc81f28c1b18342214a678bf229e2356c6ad0885182630484428c0f181c2214a5f8bf22ac22eec5dd08850f4e2fc83d28a1b17e428646358bf218d21e8c5f907a1295e5468442886310c421a849c93e30eac26c85311b5923f6338874085eb0be4436402185ea008447e422f8c2608bc2f64443888627c2526c723025529066c882e4892f125c24d80fa946b14c45cb42c183fe1c6c45f8ac716de2a94298865d058214c432e8e40942b13ec64b42618d3e098436649d989ea)) (q (ReplayFast.packedGroup 6 0x1160228a94849b0e2c2c98766808b0934521835312c21c1c53c89d1064a046c391872f03e2193c180893f039e2a2c506861b008a247c49f8a8b08c611ac65b8a4700460ef43bb40458c360a7c49f8707052a1bc40118693148e32dc022802f117a2bec102424d83e21af4453873683e329e44e8824d148a1c8c4f483250e66233c46a8b0f161607c452182f7136e29e44e88301127e073c2fa8ccf148e32dc14e8a3c83e329e44e8824d148a1c8c4f483250e66235458588cf161e07c414f8a5d06020bdc49f89b7151628340228a470e0a0da43ab80230d260962022c29f0c4a32dc383861b0e3613940cc80448c4b1ab455845f5839e07bc7748149106e18943158a3f141a1a1c26a8ae71476317449f424d9b8e07c648481f1184226dc2fa8a95049a072c43341f193d207c4207ca7d148d07c653c89d1064a1c8c55e873311aa2c2c51f8b05081e10d42168a430c3a0bdc4db8687098a2ca451d81f1111628420f8cc5d18c609ec4338ad903e218ec3b14b29898a135c3ed893f0baa066465b4b05957a1cbc20a86451a9d2b662c788b5911639cc62e468785ee26dc2b38cc7060228ec45a893e882b103420a8686957b27a461089b7153a291c0e7829f060228f449f4a9d94fa27a254cc02313d129f6180802294f30d1c6c0424984921bc209ec13d0ea9279e33e89e694bb0c0417e893f15ee266a459c46507f515b6235801c808b11ac262801d0baa163c2c58a3b0ada135c26a8045127e22cc5064a5b8dae1d8a37ac6330de929262c78766947b22ac4334a378b261d8440886f2946735cc39b4a2f8602008c453c5db10cd20fe2318d88905720ac4534627879a389c313883e895f15c42574a2b805a20943ca4a299eca26aa411cc77198d0056411801494430bf450ecdaf131928262c787711ad927b638389f093cb154c2a38b70939b1114068404f809e27b22ebc04f0bad26ce0278b888c9b013c3264785809e1e123bfc04f0efd265e0278a9c92bb013c6fa4411809e104213bc04f04ed062e027818a8137013c04d47ef809e1fba212c04f084924ee0278eee9237013c6c348ef809e3552458c04f182d20ee0278b288f0f013c3c34835809e20d2403c04f19691e3e027878e80ab013c02a4799809e1e623cac04f1075194e0278794894f013c329443f809e22c221ec04f100d10ee28a8b690a660e9427e840988ce0fd2201c0ad07fe0d4c6bc80ad08060ffa202c0331271100e056830110da073464c43ff925a0c044bb40db89e612ea029c3311e1d014639c81b71ef9013e21d843f009e014402983ff0806101406d8a33094e287452e8a5b0e0e265c21e853109b610242d5860f0c2621fc48d8aa5158e074c4ae83a50bee193c16680911c8110f64f28a5d0e0e10f421f84a7143a23bc51084cb1b9e1014027805307fe100c02888650fda273448d8c57117a0c0438d893b05ee186c4d98a93141123be514858f11dd28a652e84a7143a1c1c5148a0909be186c524871a945328a44d982f713c928a627889e5060230fc49d4a118b1e172a4aec0db1466129c50e8531153221fc5528cfb092a0c7415e8091058e265a204c0db1466129c50e8409153123f623283f291df27942538abd146d18162b38d72894f129c06d8a33080a100c1ff805300a2013c21f88fd0dee07fc38387090e16265c30289b317be23bc5088a0914f224ec273895c9423036c519843f09ca257672589e491fb129c21e843b0f2628a44ae8a0914b6139431089970e3623f446383a51b2925763c98a2912ba2aec4e68a5c92bb296c4cb84a714222884268843f087621f44ae85aa9423327c3c98a29094e284449d84e713e2184c58289cc942313b400f495d894e036c51985210a72257405984a1188227924e6c613142123f606d8a33094e10fc21d871b118e220c2d585210a723cf44ae483f88ca13dc2c483cd0bba28aa2decabb117a2302253ca5b132e16f4253475b88c6154c2e545bd89f216f449d46758e1223022dec30113c9129e25389e4895f0f3471344418b9e01f42e543e791fa2b62112c559180d036e4f280db05ee0c044d9893b01962ddc41f40db93e2296c4cb840508060ffc0298051009e089450e80db0c1e186c30b8613141228bc5de891a81b7036c4f28a2109a227c452d8997147a21f41808d1112760614606422593ca10f421f89f114421c4c06d84d11b9e315c43e8a5b132e0c041128c0d1275036e51080db13ca27c4389843f087a110450e830108e6132c49d84af10ca315c3f688bd0ace28bc6718a0908ca0f9c67b84fd0b9600742a481910ce9110622084f91879110652d84a7132d036e52d899701b628dc22085bd13ca00a450e84a78602329a220c0db146e28844f2844115aa2af2220c9f114b6265c21f844106962af44e6855506d21d6c4708a7316de282427b87410c9e129c0588c3c894f129c24f8a29074a20be30985ea81b7162c2c9876f1442036c5048675105e296c4cb84c50996135c50e8c83127520be3b789f10e2610fc21e83e7112a226c5b788331b9e287427b855514fa1d0424e8f21145119d64f8860f0c2e184c517867510221bd623286f487cf28444f840db8b2627c451087130c36036c43287ed1421036e21d89f10c36288426a843d147a20bc1f183a507ce1c4c21f84b519ba036c49d4ce393e2186c3898a1099bb) (q (ReplayFast.packedGroup 6 0x2c44844221844212a44f883d305f20bcc17b84d10e16238c38e872906fa1c6c45e8b0f123e24024c0c34b138d0df630d86131302184c4f781d306fa3d8c4fa437d86fa271449948e3844212a44f883d305f20bcc17b84d10e162b344718a7316161c6c309898107a624d44f381af1419279e30989ef138b28544f44981933624bc4ca8a151341088617b84d10e160884480c2f311d30bdc4c8445188a224ac4808932844311cc2bc890313c23ab418e869113ea34dc1aa834b0a6625dc4e38729055a3aac73c8e1711d2214c0c18221091e02844d94929806a13ec07d49278392002248fceab125227d448489e9016224d2484c85b138d2146598800880df01bc2d5484d925620a627c801e9033072442846c392261b0a400c4e50e351f361d789968f1b11940ca84fd0ba91a1627286211e1d03164fb80c50d091dde16281808d8313ac25043a796de0e9a312c3c5075622f445f88c718ae2aec5b7880f083633d44bc85ff1e6a01ac1f1815d04d230c43608c9c82b7112c3608dde818b1894523815b0996294c0628a1b006a1ddc48f880082b7031450d815b154a22fc3bb89090e35056e0628a1b006a1ddc3128a4710520e9440c89090f9a277c537871b118a20340f8896f0f1a14fc0ad8a711d3227dc1aa898b051a0bdc36889c50896247c5d941f1815a07c23c6c0c5143600d441483a510321f344ef8a6f121218945238d5f14ca0ecc1d78777140e249c38d88bd15761e34048884d0a2a123c0cf8a5301360baa3c6c777018a286c40c8909006a20a41d287cd13be29bc07d8177198627dc4c08a7110b63a643c6835513160bdc0f289c506c2051a4efc63308ca0ff24c0c7771abe29944c0871a93b311dc4cb491f93b2032c4ef47cd8c4a291c0628a1b103224243e6896f0a6620a41d280350eee27dc0c2871b117a231c55d88830b66112c1fe83f50c560f0c420860305ee076462e89c49033031450d8625148e13f427a8a53123e1f344b78533103214524efccc3088d260645f8b6f158e0144335865d13162a2c537405180a217b23e6c7770c4a291c6af8a65015a1f345618a711e9a1c8c36e89df036e2b8248fc0c51212286a414c0c5143620a4484cd5f14ca184c48481e9109924266af8a650c263a5c56d48fd83da2f3245ac1ef1dd222ea414c8291abe29942f587770fe920a63128a470f9a25bc0ad84951033024465647cd9abe299457b898b0cd62b0c53847378cda196439b415b8c9e18945238d5f14ca148429f853314e23a643a0835502b6348a062c625148e357c5328a07124e0eac31084df0f9a22fc5b780c514e23a641aa8357131625bc7a5864f0cc219b432c8a6f090e148429988158ee61d02062c8bf16de189452384df1abe299431083ab13ee031442a853f12de2bdc2f1898a8f9b18945238d5f14ca188408a87778e0e1c2463a81ef18ba294a39fc2691939121e5528b6f091a125423a84770142121c39bc1b9132d1a1e31083f08c4b3a5c6f045bd906a3bf22d2c5550e81165e0228fac8b2b18cc47e45038eca11ac3fc44438d5235b42c98248886f031c079442b832e018a1ecc55117c50116453804483e3065407d404583e201144f4830105ee24fc01189b7148e0cbe6848bff019621ca08dc2a30885011602285a5127d01160228a0d03e20cbc234811b07b232dc523432f81a60cbc54c8a4687b3034c54c432f865e27a46848b9a865f01145068a3f0c261c1c0f88633006a204419786f304160834031869303b206dc55f8490865f18cc6154045808a27a2077c32f153501165cd85bd147628fc022897d13d203bc19d866b07b23a343998739148e1c8c4e883831dc22b9452484930a720c4c1a4896087b3184c38388cf11aa2aec59f8b0b0bd61c6c1ec83011e063d7449f40ef93d216f451d83d507a228fc309870703e2291454e8a470b2e18941ab834b12c216543a085210a061a1c6b68d4f085610dc180893f05462f6416682b901de342a343c5710b1e13940c28f288a07152428c8cfd0986032c281459593ce1cfc2ca8c8b0a3d18960f882c90e8619c452f45bd93d2046c54e8a47147e1c1c0f88301127e32dc151802f0c4a07642de8cbe8c4b2f6410245a5860227a221ec4d50af2087a207c1bf075a17c20f8c11b13d210f40f889d1081e0e0c4c08b2c887b07c44e88a3f008a0c741a58349148a27a44ff843d070628bc523443d94862cb41cb8a471dc21d9c13c882883e3046c5218625181228fc30e804512fa07c421e8a4d11aa2c2c3ed8a3b116a1a1c4f4443d86c2290c18e8a3f0c3a25f4330890f13f629141ab89e913fe258453e8185148e0e743fc8815102e206403287cd16de2c2c40689f10efa159c0d586d1036e06e434e85a5059a024421e41f18c3a01144be8b2d0e0e07c438d88bd118a2c3c40689e9199e06ac6288a4683e3222c26881f08c4b18944f482f7191e26da312cc09060a290c51f804512fa27a44ff8a7d148e0c0449f82f7136e1fe41c48199005e27c42fa8567098a03e407d82e101962f6405682a5040a0f4c1af863500fe1a322fac70700ca187433088bd117e231455d8b6f101a1df42f586d1036e06fc20c83d707aa3c0c31a81d900ed0ef60818105132d0a56180893e83e3318c51d404583e2193c0228dc7148901164f4804503e228cc022811b04b3073c0f786291bb5) (ReplayFast.packedGroup 6 0x2d5c6878cb712e20ccc5f789a903c6080c64089a6840721d44ca86330c560a244d24127906a386a078c03509fa22ca03dcb6d07da134475f80c70176268403d89a90406018c01784b501e207bc45d820b134a2f0466383c3024d12d61f6807b135215e426887091d7e02ec307871b117a315c58784b10dfa35f43ac83610969080e1f6807b135215e44d084d10e123afc06380bb0406183c38d88bd18ae2c3c2588bf70dfa263c6be837f096b2cb421e869b04473e3c4ca420387da078c01a899516ae10f42ef41e383d6082410581b7050620440a48271134a25c45478b2c80f732dc03d89a107da134475f80c7095200bc078887314d21afc4d281b712e2222466340f1805e26841f684d10e12080c75f84a907a6184c38d88bd118a2aec406807d132a25e40ec86bf041625c415181e280fb00bc27d83fb16ae079c111407b93420fb4268870904063afc06384a90c1e210438d88bf16de03c401a86330c56269465b807b125202bc5ab895103ce20f4687818515ca0d844b88bd503c901ee27d803500f601f41fa83a517162d5c0db88aa81e30fb426887090c1e1c6c45f8b6f117a2aec62b874d13423afc06380bb11ee12a44ca80f1134a21cc4088979078a07642e284b50af632dc032802f0d92081431c81b70ef903c64ca83ed09a21c24307871b118a20344d08ebf01e225c465b86bf818e00bc6878b5684073afc76182e116ae21ac01780d31d7e266c1f684c71096008c4d489a10e1202ec063883d1a1e2b941b0897117aa168c4d284ab0bbe20ac10181b70d7d168e38484c7198e1874330828d117a23140f28c57101a168c617486b81a63afc4cd83ed098e212c42bc02313521fe4761484b81760fb442580350c623e42425c709132a35cc30d83c510d60452082c105020220ea183c3070dfe0c32422c99b005226a21f6cf9707d90ae63d383ed019613cc62e81eb03de16a422380630b0e05cc1e882b88b5300bc0cc80f887db215c1f6884b13d6079c572884513a60c844bf43ed909627ac00481e712ca0fb443e8a7687db334452589f113d6212c479800903ce259457289d30c260f4c422897f107a0d845bb83a5149e0a3433088ff05fa17ac528899d11222cfc5b787f703920b3440e88af117e18d407280b1073a1b442b383ed0d1a16a43b748ff8c2219743918d7f0bd523ce4798a4f10ae212c4f5887d105523ce73a884b0d7a23cc66889f10c6a00d442089eb196e0ba417e899d1d46081403f83f501ca0b32422c84b12ca3ba442248f390ae212c65b802f13d61fdc7c248e794b23304078487d9d463e12425c9eb14a6034c707899d1096008c0588b36909727ac60780b11095216e71888ba909700a451d48459a1e215a421c62f146d0a5e14b89ce9067211450d896513c6212c42181c91065212e42581e71085212e1018209156e18d2422c84313c600a45068aa9132a02c4680420393c6080c419c2fd132920ae45582a3196d080e5a0882b0c5e080c42181e714ed080e4f180d3005e080c65b88329057278c0698aa9132a20ac0178ab7108632dc0e4883394363784011482b90861fde0f381c904111ee630d8ab88f3311ac31a432785520c9a194c8c9117e2bc45b78b8b19ae268419489668f0b1344663473f88461752364cd9d0e7e1712194c2a906511afe1e28cf51daa020a35cc3350f091a7e1e287131b3917ee583871a8b0f00d427e80f888b714642b74327864e1fda20ec7070e1207bc62e8a4e87bb15543a443c983320644031437d844e0d6a1bdc7630ece1fe435c827f162d0de62ac85491a910bd60cc846700390b6e2e885cf08ca140216ac4f7044311942ea41ad89fa344a0c5c0d3190e212c011412585e6005e0d6822106da15e4385801708e60b5416d8d4710c227d438e87d6802f005c1be822106e60db409282f901ad049e45e8c570e1d04960858125190e2582092ce9d1bdd035e49f8933176e24aa00bc37d035a08841b684d1002e049c4fa401785f2088416d82d501ae06b41bc837b06e60db438589f50af2134438e8539002e21f443f888118ae2c3c5638b0b096a3b9c398871b0c721afc2fd83c91056161a00bc5390e3a15e4268806f0b56049462b8b0f19b2005c25884b51dce1e6423c89bf108a1a7c2fd845b0e3610745d241258e3a22f4467871b1a561cc43648345083a116c422879911e6243c47588ff039e361206bc4d101ae0bd4093818b0249049e29c871d0af211cc3488e7910a621f409342f5835a08841b689f483170c7406b81ad04420db42bc84d10e1627d438e85391c9e345446788d905b6062a092c22106da27a459882cb01620bd206bc2210f720f743a8836d12ae08841b9836d138e06b44fa890306f20dec2bc84d1176e27a423980d70d2239e409247b984420dcc1b681ad0af21d34473883305b6351c2cf89c7008a2edc4ab43dd84420db40d685790e163b9c4fa410b8216271a1bec22106da26420c5cc57110612d41ee85aa824b14c4429887d189e01bc2d78125031507a60f48008835b0be4110837306da0d8417982db1202214c48f8981035a0df43dc8f62835b26044e38f6310b60c4c0d680911a962f2428a491f84420db4484c2f3132124062bc8c571a8e0df44c889271ec501be03785ae8d3f1a5c34f88f100be16ac29b818a91c716ac2d881830a890df64c789d11266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19643108707003610ac1eb85f1037e08ec09881350a26021439b442b80363c0c2ff826914fe1a9464e88a10aee20d21f7c66d0cb22a9431083ab1ab2121a19ac32d0e52391419a83bc877311d4295848c82670eac26f849510ba21645b98aab01063cd40df81b90cda08ec1de8132829b063c21541259ac61cf40a683b91322260422381250c3a00843308df707de2cf438284a11eee17b21f7cdf70c3a008433083ef13c613942f68b6f0b8b22fc2b389f087df37dc30e80210cc232c44f584d118ee1712092c9f319ce1dcc09289ad1bee1d7c310861313c60fbc45a475f824a26b43948df10e0a2dbc45f875f13d632c44f187918c4220023afcb6f117e221c587870509a22b3438d83610c262cb2092c12513d61114374c2f91269111e0a683b91322260439e8957012202c418b8935168a111c4f98ce70ee61ba417c89ac8dd3177c49a84e702fe1c14309871b11921e6c3748025180a037a374c1e70fee1ba410244478042198422388bd117e231455d8b6f101a187401086610d7a24d42f282f9135a079c2f685df037e17ac1d2849d0ebe27dc76382a5164e13b431a475f8cc21af43a6869b1bae1de436686cb051e0f5c20c4447926a0be44d685df0ace1314273849d167a0e943948ecd10350ee601082b703fe244c0de835b13e6198430e8a3105e626b418b83ed168a079c57289f718ee23044f1803518ca0814141885e829b05344f483b9088e278a39fc1950359111e1ab8991088e0d5c4c885631a1a28c22e2ccc717e50ee60a689e313d20ee45914447815e28c21dcc4471322244c5bc89e907721712364c28f187517166d38b00888f32144f443b993d22c0c1dc8935088e12d617f8990888f158c79e44338f2221820a6c9e9086605344c844338ac610cc2238a7b1461111e5a28a31074a00842ed8d4d13d607fc4f786c916de22fc46044338ac60f544f989130b8a12d41798a31135a02bc1f68433088e2ad421e89f70fba25a476b8a1e888f0a8450f8740886702bc2b18447032a13e42198b1f1a411b263108661037a17ba35fcf170e8d1ae62ee8dbf0e85147615683730e520c2c62d893c804300844bb416d8a3a05b42b746a38d7a2d6431986ec8ccf17543af85cc889f185c2274639816224a230ac58f003917d600687310cd2201a010c02105ee25ca2e2c9131751153638f87210f29133636684cd0d95071e36e8c54806311cc27e80590062071c50080fa899b01c43f744b592262342010c97705fa008221dc1d90c0207ba1ffc69b1bae17ac1eb86ca85c313ac24e41af8bfe180c13481e0804325dc010897d035e0c0449641af835e25c2010c971099a00840f388f4804325dc5ae802913160ffc0108d191a1217141c48c470ff212d462e897f0d762ce44c182cd18ca153404883d3117e2a9421d402187fe25dc5ae831d0052262c68485c50712311c1c18975096a26241af872308061fa401084fd09ea03cc298897f05c21c247878b390c1e060415245c585ca06cc47a454d998e06044c344cd92e20ffc4bb8029131632dc0178b3911ea1fdc4158ba6896b0ffc24fc4cb07d9125e2a6849c888f065427c85570b9d108e01e803b07830ab435c437589d612ea199ce671c3d0ca6266866b1db109c654880a315d9088e319881116d5080e62c8d1e81e318cc0784139856604e20f1c58b0a9217420e3c063188e066420480f90786204a05fc57b017e351a03ec0230052229a03dc07b040601f40e386bf0b51071e101807d00f6066401786bf04e203ca03ec07b04060664017805703c62db4069807d004626a41f6899b08e6268425481c7134a21cc408846b07a61c4c04083c10c3e26542648615078a088c13880f3017612cc5d688650c9e1fb45c8427181ca3afa111c199005e020407d873f028a17520e3c97107da12a403d8b6d134201f44cd8203038e187433084cb0cce331a101cb6d01a601f442b41e396da034c03e80231352266c4d0807b07da1dc43b789a5134e1c24265861d0e3622fc5b78cb70cba0fb425485eb038f00bc1d283ab132a13f42338bb280fb2db403d83ed0952071c0578b57093e111c06380e11a1e078c7b9807d107a080c4d0861307a625c427c82230546269431a866107ea0e9424b85eb0b9a175459f875f115e309c4d442238102108c39f804b0b9a10343af85988407119c3cc407d96da0fb42548f7307a6078c24f8b57088e031c687897103ce12044d0807b041601f414182a3132a269426a85f50acd078e5ab85df00f60fb45b689a1093e071c5ab8447018e343c4b880af066612a465b8bef1352018c0f18203134e15540f3809109f23c440a38271040a06dc6d5898f0e5226845c5832906ea23041114447893e01ec27c85a9088e03e224fc1c716ae067c5b689a113260fb425482d3004a00d401780e3132a32dc59d8bef135218541e284d51182087c45e88c70afe2aec4078f030bfe0f9435186a10752078410dc7e7100d071e03d84f9096a00bc0e38063018e064407a41c7896a00d403d84f916da127c2e28b5700ba05240e3821b1702128a24fc03509f206542ab80f5093e241c1df814b1e22103462f45c592e212d476389a907da12a45f78035132a2db44d0807b0666171443a89a68b8b00d427c8555093e3c441df835b17f512d603d84f916da26841f684a902c603ec0ca819900c6) (ReplayFast.packedGroup 6 0x139438d88bd1576006c32987e307520e7c4638883117e2dbc2d785b10a4e0f5c41d81af0cb206e43be4003809e0614383862109ca1c6c46388830006149c69240038e0e1884272871b1192013c043830105fa0bdc02682850672061401583ad07520eac1cf88c7110622fc5b78b73117a2aec0e280730bfe18041e283d70b6616c429c8159000619643be81b704520c1c0c44003906a1e543f087bb03c2000c0dc80ab046e1df2039c7070c42139438d804f010e01341428339030a00ac1d4839f118e220c45f8ac716de22f40e288e7046a01cc1e283d70b6215f40ac85bd06020bf417b86590c7a18fc3be830d036e06260be83ed030d01ce47387070c42139438d88bf158e00ac1cf83a9009a0a1411a88c9009e021c18082fd05ee0ce40c283ad16de2dcc45e8b0f1576315c0e28f03031219643be81b900e603fc3c54189906a1f8445081af0d4a067c1bb8eed02fa0fb44364187961a24ba0bec1871385021e1ca804c80e706e411881e10f1604b43f080870112378c41a404d809e0ce40c287070c42139438d88c9103a00ac45e8abb0036231c44188e7073a041c0268f0312f218041eb83db06d616c4039815f0ea60fa2026c6210e0e139438d88bd1576013c19c8185119220741ce810705ee00ac1d683a9073e006c4638883117e2b1c3f5817d036e17a40dc81e10fc61f9c21f804d0ca600ec0398455047e0f6c403863f0bfd01361b0830105fa01341b383a10a560e440c3c0dd135505f6310870709ca1c6c45e8abb009e0ce40c288c9103a0e7408382f700560ea41cf801b118e220c45f8b6f0fd6239c3be86590e7a20d43f088a104ce069411e803b107625740af87270b620f5c2ff404f80560eac02783650e0e1884272871b1192207401583ab009e05f414288bd1576041c0c48187117e2b1c5b78c730cd617b407781b704660bdc4db898d1452254a0c4c39d06760d920bec04f00560eac310870709ca1c6c45e8abb117e2dbc1b6860102fa1f841b2866b0bda0bdc0dc81e082fb1c1c31084e50e3600ac45e8abb06da17fc1eb8601009e0eb41d483ab073e006c463888308220abc3f187e705622b7c0d3824b055608ac40383e102fa062432943e188fa16ca115c7070e3622fc5638b6f16161964115864085631c1c38d88c7110622fc5638b6f1616141c41a86590c820bf4115c77d0456085432d82b0855f139438386210e36231c44188bd1576006c015839f07560ea4027836d0bfe0f5c2088601075a0abc56f85070f66000c1f04411904e12cc41a871f0e4a15142d985ab02fa10444af45078a1e14242d542af834e0abc0f044b38a22142c2d5436d91ce1c1c31084e50e3622fc563802b073e0ea411a804f07560d9617b82fd06020d941f6894b127e2ba4497436b89ca1c1c310871b118e220c22a8407117a2aec00d84b30fc60dac64e87530ea20db42d785b10a120f5c56f8f03034e06ba1b5c7070c42139438d88c7110622f455d857706d616bc2d8850b0a120f5c56f81a71e0512ce45188b10d49115677c845508fb141c2d8436b82be0dac2d883d7035d0fa63c7895e85630bdc180823306c908d611385e50cd63a3419d894719fe16f2027c02b073e188438384e50e3622f455d88bf158e2dbc62b83c50ae608d433582f706761df402781b90fc606ba11ac7070c42139438d88bf16de239c45e8c57161e231c4418abb003600ac1cf83ab07520f142ff857312f209a411a86590efa06e41d683e9104e092c2a2847b1df2378c158808487d309a43f083e185ee078211ac8350f0e201c450887108221a942a289431dd908be11a822e87431c1c272871b117a2aec62b82f7010b1c1c1e285ff04d2006c0d7878b0fca11ec02a84b302ba2892015c6210e0e139438d88bd1576006c45f8b6f154a315c2f885eb036e06f40df81b90cd6196433683a1010a06140c3802b106a092c23e83e907c20f142b943e98a4612321f0c3e100b6302c1f48a4517d6266a1f4c5fd1a9a1f02015c1870312061438384e50e3622f455d801b118e203c45f8aa50f3a337c01583c507d2169c17b826b06ca0f861f6893f125e3b2c4954365943a270a135c48d08ee11d44cb423387da035e06b892e820f09ac48240858c421c1c272871b117e2dbc2f583a10cda196433585f1047208cc0dc81bf037a06dc45e8abb0036231c441880f11922074473839d05ee0c041b08447078a14ac08387e111420d9429480850a661cf43c3887104ce1804393895d0ea61154471426784ce07821b2c36906ca07841f041078e0e1884272871b117e2dbc2f885eb0cd608e411982f7119220741ce8361117a2aec463880f037e06e41808447078a14ac1d0866d0cb208b40de81b70036071441a824b0e7a14a439682b5020e0c3a39ec527010914ae56b87a7138514a61808a2107230e443d3892e87233d8c1c84447835e337c3cf87e4874319ac32787070c42139438d88c7101e22fc5b788c9103a239c1d0839f140628142f883e3037a08cc11c8993088e14842d3896918920e7406283691391111e383862109ca1c6c45f8b6f073e17c40de8993036e19ac5028aa5010a35644ac8bc313f5021627287070c421c6c46388831df2196445e8abb003622fc5b788c916e620744738185067216cc2d7808507420e7c2948f030be209a4119839d02be1d4c64e40858cda)) (q (ReplayFast.packedGroup 6 0x2b1c39a87330a4219ac01082490d261d840e7843b0ba201d453b40c38ece1d9452480fd0d2606d44a04073811a24d403985a5127e0eac0c380c280e724d4046861b010e19fc338867d0042105c17e858b0a9224bc3b3876317c60e0c3fc86930dae230c22085d1098a05dc38d8073036b22f41e282b8830f371c4b480210a92156402a8417141225020acc5490ab21762046c41f126602344a58723010e0a6449a832518f6193c39988d516162d9407ec621118220042c78940811b0f5404683cf08d902363568d750f5e31ea043c707122102165638aa5075e33e43de404f809e0bf45a5404f809e0bf449780851296003c3a68357125603f45a940858e3a1cbc007804f0e0a28c417b892f011a24c40e88087010a0082043ca95053e0d4c0ea892b0c1e3452007c04f0e9a003c4a5871d010e008451882f7125e24c40e781591b1e0da443685df03ce0e4c4a4829f040e0814319803700b2015c5754159804224bc2248a94810f003c4a5833b009e0216488823716a5003e5a98911009e003c24087050c261c6c45e88bf118a2aec5878b6f101a02144a4869b199e06ac49980210456061c27b8159191224e2042c04f0e0a184c38d88bf16de232440e88bd161e2aec62b81c50bca003c2aa8481126e1dcc2d28ad50c9e19c433f867d063a1df42f58021082e00440dc83a505fa080c24b892f016613dc0ac8499125624e44998cbf06d214743a78084809f030c00781b50512021c4a4804f09ca24e400481c905ee24c408dc1e71dd20602027c1b5010e252448884c5001e1d343b98bbb17c62ea4010894505a2013c232811b0b96066c2c683e6809f244400784811272135402742d1898a175416a883e8513267c4524255969a00820dac94b16a6016c0438949051219ac010829f036a095445b41b5810e2524144866b00420a7c0da82558c66030c0eac1cf1d6906d60438949051219ac010829f0c9e24442f281d5120e0bf449781cf036a09520eac4c5122224e427283d109761624007849d10da154c0ea42899222184c38e80871292131438281d10e66233c46a82f7161e2cfc49885ed0bd606dc1d2886d03ce0a241728ee906c206043f887588513131445b83d315021652043c911010e252c5a8894503a20a22043c911010e24cc1b48af311ca20345a986170d3606ac0108a311071021e35e8911001e1d343c989450456021c3bc82d084570d2c1a7892f1cd60082043c08712221e4c4a282f712621314007822b051a098e0108bab018508ae1ee864f0c2e1a6c3668e11115a0d845b783131e7e29040c3c55507ba37643278677082e17ac1d28496810f1ca438e8a31010e061a046c949129602344a281d1051224420e8c33b064a0cf457f408d92921c14475893704c6252c046871d03a2181445e88bf118a08ac5878ac7101a34ac61b8d730d36185c1c98cab06e2168425386ce83a3003c48884e50d36185c49c8245077618c401081d10bee193c46f42638e9a1de400782630e8a3c64452426384c624ac1ab80c284c72524061818506aa0d2c0108933051a0e646b940fd929a1c1407e88090e3503f6518892f069624cc1b4872906aa00840c2831d001e1c144758937117a232446381c5161e207444187590eae0e743a785710d26098c141828d12920d9c1b586710e7619f43798417089632bc2d980fd0a6e0c3410a8a7e86d71a4c377844b0b6614dc53f86a113e10d9e3198629000624e21b2c67b00410c4636882630d950ae655d8707187108ce232823285630c0449782af85ee01ee03d898c827b04f438d42ab8e3a05fc2bc84d31ca50a2e1808944850b0c044a0426b96362a42134cbd103e5092e33286cc847b1c1c2fd42378e0a2ff45ce42358c4608d46608cec846b188c400423387920072115c8c7110622fc56388bd161e14947aa894684530ab41b98c2c83c31aa428186730885069e6988020834b131c246409b87560ebc04d4121985a0484188419f98ae11e456f851113f9015626a87070c4201543fa802a80ab1354383862100aa06263fa85f080ab0f1426a87070c4206e40c4805510ca1f6417b8301088d06261e284d50006188444a889b15762dbc40788bd0bd60f8c03585670cda0c0422e87a119bd01561e284d50e0e188402a806b101e231c38d405592f218840dc82f7078a1c1c2ff8269003613540d780850fca0e8c64d805502ba27f20bec8bd1576006c014862480e7000c383862102fa0eac18084df022a00a445e88c9117e2aec40e8aa516de006c015808315123cd40dc839d05ee193c33586590cda19841b080730a5609ac6918bb482fb000c1ea804e81db19ac077404f8e0e0bdc17e830101da013c15c8159927e13ac4a040ed926226e44db88031319013e1e885e5057202ac49f8941125e0b3425d886d0ae2163c2c481e7107a03142f08eeb06c2105c31a84630aa629dc07680370baa01643b9804f17a6252a055c2b9010f3abc497404f8572250449784c109760334436858f107a03141c78e8d060a013a039c9af057224da027c17d0572061a026c6590cda20d2015c621081d000e383862111ce139438d88bd117e231c55d8b6f110600ac1cf83a9009e0614026828505160bdc0018073010e101c1f083d70855021e31087070036194c3f1878f10f620ec32c877d037207844bc86010d421612039c6210e0e) (ReplayFast.packedGroup 6 0x12741df840d08c61d6c6d285d489670d143e542ab868a0aaa194c345065110962128f3b0a99129e33585f889370fb44dc426984d2082a181cb351d12187a044c0890f690016051809d0142025c18180051009126624d8bbe892f0e941d589e3006a13f41fa89df0b6e125c0488499097627aa24cc7070362184429084cb169d125e1d283ab13c613f401a81ad0b8e0fd2249c6130c3a09640d8449188ee025c2474485868e271a23ec443109d0ede1db8b2a88f326b4180893081370ecc04d4403868e0b221d0c3a1082d0d762a9841685170a2c4f742b987560d72113cd6f0806255a010c2b90041080e113820288e3089c6934223844e088a092c227024911a611386b8852f0a5c010445d9706008222acdd90041062e0c5802088931b0c010425984b200820a4c1490041110e48a8020887f2ac4010442b844e33ba20fcd0f004109be113826e81ef089c07b441d906e0082209c74b004110461138492881f2a2c010440b8f9e0082003c0070041101e113840a808f011c01043e9921a00821f1cc2300410f7660c802087b72eac01042a5844e0a921ebc89d00410eee3fd8020807300e401043ad844e12121d1caf90041010e02180208097089c025424f849e00821d0c67700410e7e113868e848f091c0104399844e1a2a1acc3590041095e12b802083af089c0eb425384a6008212dc25b00410d7e113835e872b19cc01043918d0200821bcc67f00410d3e1a78020868f0d1c01041cd839a008214ec29d00410a7e14f8020869b0d34010435386a60082191cb6f1e86014218cc3831659073e26f86210756215408a41b183620dac191894906f229b40e78e951b1e0c7401089f305ee27041c88a6f0052290c058801f181e131418c4391839e0e0c589437997da073a1b8c47100390c8e18089f2863308dc53041cf93e6073c1ca82fd134a02c41b841cf93e60e444b581cf030a0bf44d289db0646290c299802914de0bdc74a89c106e20c044a483ed05fa269404882c512421454455883d10ba0a0c18c41cf93e60bf44d28e9513e60bf44d2839914860c04014894914de073c1cf8ec7079232dc7498009059a22ac5bb883d01ca01fc33385e106f10e7e41689f2839f27cc180894905fa26941c8896b13b60c8c536835f0a7e1c8c0e782f713820fb420e8d0909963c3c65b81490c1e245a1ccc9f3072a27cc17e882913490e464f98391072b0c044a44391872202b41b543938192161a1c8c9f305fa26941b8ce9305990db617e89f286d727cc17e89a486d3363c0104367912e39da10ec21d004109ae299857904d50946128802086c713441b182f305fa0d6a1b1c2fd09ce24d21adc3ed13590d56382869b0c2e04f2190cf1f125d0c366e587c485c302c436042d186c6300a15cc3551b8e1d142a48412814b02944ab878d13c50a6623284fd0ee6155405882d50b96372c0c88598851301144cd41598ee605645d442638a8e306a124c621022a0eac45f8b6f07de17aa115c355004107460278934811b023449a41b58c2e15e43948bca830f2d8c01040c39b920082046c72f146224bc69e8a31125e013c4a68bab010e3bd43fc838b030e25243b68811036a02340db81d312722514319803309562b24234849103b2184c0614187816e07445408ef506c228c44978bab00420c8404381870596303c1ab8945125618740c281e4830f02dc0e88a811dea0d84518892f17560084190808715062df449581ef030a061a0e8c911146224bc7578ef506c228c44978bab00420c84182804f129a021c05b82cd150624ac0c281b51292061c262888b09ca21b449c85e11866229463e87a2836b0e2c5d5876d0302023449c41878c2e079205bcbd7150a2f5c0e88357126a0bdc49880b7030e08ac0da85550b4a19145a8868b175e0b8456e41d1830e003c4a68bd7036a25240e887430e8a2b544a28521044a24fc32187630b1e250457a8cc7117e2a9456985148457061c5eb8dc706aa19dc60841e38c3a247454b8114830f1dbc0c341e18b12173a0eac5cf08820dea0e8c7451e3208920dac073030f2534007c00f126901ce3b9818700e608943c085b71ad901ce40a867d0ce2105c2c581b5126a1dcc2e581e305322ea44a2818705ee24c4039876712721fe427b84f100ea0f4c74541b58cfa19c420b858b0ee6296a0c3c1870ee625a433e86710da6105c2c58762830f18cc49c82250d521dcc0c3893103c202343b2418785ee24d208ec2250e8103f61fe84f107a5030e4438b6f157622fc301871b07861f4a03bc1ef0c5601da046c3830ff201cc4a28021011a252c50586790e862acc08e835a811b24d41c189330ff201cc4a2808d0c360f5404380c308d603f410c80751462333449740fd81fa131430a88b681fb1c8c1908f0f0a42210c2e840c3870624cc39189350642021c2728f0f1a2a14c40c3892a80e7030c4a58073011a24d40018262818701cc043808d0c360f541e880fd117e2b1c06183830369030e0398087011a186c1ea83d101fa22fc56380c3036b24cc65c892b126a0c9451a8187927e2f7c5eb40c3810e023430d83d507a203f445e8abb1dc21a4c65d4073810e023406180731296021c046861b07aa0f4407e88bf158e0e0c49989350e460c94399864f05fa061c49740fd87aa03f438d84c5097622da0c3c7f908d60e2c45e88bf1576))) (q (q (ReplayFast.packedGroup 6 0x24404e80a1012e02dc1bd89eb06b604cc16882ad04220a6c35588871122223c59f86f1038a1fac2258121066a108c013822d084d0dee39483ab08e629d46d6848d037219b439b8853077a15fc28b424380e6031426f83ab0e0a1dcc35e8105044a00c405182430e8e148424a885310b22aec3ec8aab0106332c51881bb01a60bcc22383c506b5090e05184df07560d3c17989c70e520bfc15480b7159e0d6a112c7730aba104a099c3c909e62612082c0a5146101c653e89ee804f0ab41b98229084608941d587290486009c1e0833500e214f42134027875602843c48133004e14f4082422587561ca4116866d066a041405080270f1108461d582ad0e52137c382808300563cd40dc822d0cda08a44058c250e060ee44ec410586123914108810483ab0bfc007407383aa01cc2ac896883ab19f4039c07309b21dcc20b858b0a920752039c4d900e6162c55180730b6a25a2039c77300e617043b186d712d101ce3b987670ee613641bd8059044a14242e88199029a01cc28583830a1f0be423c450b8ee6136428480570d7a1d045608a1e844b0dec3b984d9060202dc0cc82250ba10dee26c82250ee60dec2e845098a92156460d44d98ee61aa426c87628a0f2b144f145038b2e27a226cc6710d521dcc2c984d910221bc226cc6710b6e25a2269c31d13c2240c4c0813313dd12ee14289ea894f26446d489f4893f23a44c6441b874a06dc69640b3816600c21f7c3a50cd620ba1d8cac70a5a196c5b7866b17ca2b442a081bf145617aa02ac00900aa177a1b6c4d916de08ac1ab80310a660ae61f78f4a84eb024405685150a6600c2138c3d10c1109ae2658796832b132c1d841898c4a1c6a087c77315aa38b42d240b9837a129a052c1bd0bca03142408a7d13e60294051833f021e02e426284db099611941ad8633006a27c415383fd0c260e945c240b98bca120453e80a3067e043c0de8119120612040ff82b705e626b41ad84a901722a442bc827104d6214c37f82a902f6060c58784bb159902e601a84fd01e20f4c05c889e821f06f44f1862105e60ae41ad40a5818a0db42f2848114fa27cc0528031021e136c26f89e30aba1e32087c5e5018a120453e836d021e06244f189f3014a06f417985e5090229f44d689f306b600d4254819507a622d20cac0350c6612042f281950c262ad4214419588e600c42f2848114fa07fc38d88bd117e315c4fc8b6f1efe271c2f880bb06a20e9413a8bf90c3e018a087c0310bca120453e89f3014a06f40ca855d0f1a278c31083ab05e60d6c23985f10572221c04889f9138e0d440878a1f0e8d06261d58621037a07fc0c440a58bca120453e81ff13ea101c5ce88d516160bcc20d849f0e360d6c31086910149127e26d84df0149106e33581bd08361c642fc436d837a1794062848114fa0db448984d3006227d433582f30bf2127c4d644d386da244c2f280c5090229f40ff859f13ea101c0ca887705e626b41ad887513c613f401a885a899f1d142a487c50e85131e0ca803087d717546fe801c815f02bc01841e18a920782023c0470061031606283ea88a313f401a8e3102b910862ab803081eb0f2407d80f5005e318220dc3430a7e028c34c439b899e1f5219bc331172d093613e8204831718cc6a140ef8e0e19ac309842f01dd00c64ab879312ce09340c589f100060bf44ad803112a10c7e210802d1456209443785450676196a018c03112c20c042f3892a860b17b42f581bf037233220c5c95705fa062c4a8424d92ae09340188961060224ac14ec0b1172509365f88956831700c44b083011099061e0db85f2824f1cb43e685f0806327c4018831d063e255c093896d06020c140c38bf08063255c17b8030830f0d2c228407f853e1bd2018c957005225bc0c389510316049c4b6876f12a6255c180892b0e0e12041f68ec7196e132c1e48009039220ac4558b77059a25ac03f80bb01ca159c00e88bd006215c462b89b48317061c4a8881912ae0c044958953030e2544014896f196e00bc093896d07b60fb426d870700121fdc41581e7107a2ddc307896b06c202ec38d85a3117a259c62b86bb1f0e33d20c3c2fd12ad00c6265824d117e2a9445e8c57006205743fc8d930ece0b8c2b88f7a82bb22fc55288bd18ae00c4031412792ae0bf44ab83011256131c09384db0a62254414e8957060224ac38380290e7225bc46a82f71616254c2b3871b1a1225ac30987b90302074c4b3412792ae302c19b896312a2255c180892b024e0c7419d8c690316061c4b7412792ae0c04495812702ba184c549896682bb255c014896f09960a74383871b117a22fc62b8ac7195225545728bcf03b202ec11e8d470d2636ca093c9570052132c14e870712b2256c7c3861b0e3622f445f8c57158e106c67a87390e660e6c0ae853b0e3e049a19bc957060224ac2548336853b255c180892b053a132c19bc3ed18150a764ab830112560a7419b84c7867631a43e48950853b255c5f884d312ae00a44b7830112561c1c26382b705ee254c59c8cb7030e0a7401789551e560832269c4c70a62255c014896f060224ac38382fd12a20bdc4a983ed16723b1c68483c900c60524017820d040a183c0ec871b117a22fc62b8abb154a00c465f895a830f0e0c4a78186898f19ac62544c184fe0f2225dcf4704ed095612a8b44881b) (ReplayFast.packedGroup 6 0x312191c76d018905761e4815c86072b1c191424989be09220adc6c502b50a8e151830282fb1c4c0be431f8e26189210fc4d5043d04f6382813c836b1c340da419f8e26067a042c53b01090496240812486331c2443a42c189b60b02000c30100010846299821081c31cac070423389fa08ca00ac32511fd002e005801486171c743ab42f58e122892176c4c917590b8626e86fa85b31c1465e41f183e22462150c1e10541062e151818a85ab13f417a42d18c5223f2116c2a3166907c61a78ea0814b13a40524109802227a200bc9ad13d20c7408480170dd1042638289e900620d4c116810913c5005e382871d056e14fc69581cf119e23544f18b0f167e005c4f581f109b63454159c613164107c60f889f313e21c7416c833283e313d401a80f1081e277c1f783cc802f00d4382871d002e11cc26584fd163231541d289df13e5042618e82f9126a0adc018810b015a042400b873e82132e744678b0f127a07143a682d10e3a0ab418585130e0a2dd401882f9126a00d43fe89eb021213d473281f116b6076426d823715b508b618e862113d2240c08a88bf16de2b1c5ce89f506da08b43308f4a85432644179835a8533007c5dc4295920627bc4f18aa709960622138c90b1319090e29084971b5908b600281b0829b053401842258b160312066c0cd0b2212fa10ec55f08a904d63b780c4825f04bc09a803d077908562318eb2842302740bf813483d307a406241e185fa0ac2034c0691de107561a6803080af0d2401840118f262e6c00883ed0529004610881b103aa01f406284a90e1200440f7846d09560f3a008c211036228fc02b807d018a27ec309871b117e0854001801103c22912008cac716de0cec33585e30bda2f9470083b100220c7a10ac211036201f406287710b2d075603e80c5052a0fb419784a909ae134426a83d303aa24fa108c07d018a1af417e899b051208442e982f7060226dc49f83ed1a123b1c2548cb7079200bc5ec8215098a135407d8a0d10ce119c632883d07a6199c24c88dc842b01f40628a3f00ae0bf44cd8211148a187417b89b7060224fc10a803107da1c2419d89fb18aa331c39188bd117e274455d83b115ca0c640ec8cbe842b2f645f3421185fa266c1088beb0061084617b829500ae28fc30e807d018a08443b78596842326dc1f68709067206142688eff03c907a610e8be880af0c0449f807d018a0bdc4db8cb700ae00bc20f886683c31db42cb41d581e2283203ec30100f9066e3b880c482d7366439941618b1e03120a8ca6713e104de5168a670db50446329883b0f06085415a8c34821f054401841058d5e09ec30640e18cb21eda065c551006102d62a7803080a71c8c29f8052814b0c044f140738b96117c20b40278a8e0d72009cad713e9003e15a82b300261e0a002c005001e0ac417e800f801e0014011cb8d1321003e3b980270a922ea403980c5001e29f403980c50ee6009c2a48ba9001e01c405a84c5004600144c889e913d602941bc82250e8e0414018834f0a02278c0518e3b07561ca41548acf1569029603980c50ee6009c2a48ba9001e01c4002899113d21af405281d4801f02d403980c5000a13e400784b500e6031405a84f90602003a05ac773004e15245d480050196034c0708ad50542128405a82d481c3009c03980c50ee615245d480cb000a034c53e811c819700140398773004e15245d486bd016e032c2098bc7026d032e01381110b1a02dc011800500e61dcc2a48ba90d7a032c23283eb079204141bc8137021e12841bf80e117e904de11680c4820b00143b980270a922ea408240cb818a2ea435e80ca822302dc0028073018a1dcc013854917521af42e5846501970a841214023804e162401180b7019613cc25f4023800a01cc0888023004e15242c4851f0ee6173c09b87448223034c01385490b12147c00280730ee61d043a2837906fa044401185cf0882066a011c4eb05fe21144c840058ee6009c2a483d91e5a001401185890a3e04a40f4821102c203340b581e105da13c413842119e5a044a0f4c4c3019a044a094c0d30a1d011623286f28047001418080d305f22ee44d640058ee6009c2a48ba900e602dc00284f905c20a642064005816e009c3b985490e82193c1ec80311e5a030c1088073018a2ea40388023008a2784481837b13d604a40db81b9110a278c31080050c5207a4103400589962eb425e8ca305ba00121bdc58909e6147c2e78161022504a63b980270a921d144c0831d0e82193c1ec80310186084428289eb0252278c07883d306f504a648189e10c4204a21bdc62908ca03c401a86f30c16082a094c4730756137c2f78891111e1fac5658b691446123405080970252090415cc213042a265a108c773004e152410887410dce17442c68810848701c4011899113d202941bc8740845b01c40118991014a27a2108c0270a9220440b081670a3d04765188990804f1ebc3b980270239056626f8b6f0571009e2ee81590ee6009c108855507cd08463b98073018a1af453e8a1f133e0472099c90313c2184c5c785eb024306fc39b41058b4a1dcc03f80730ee61af428180c500e229f40828990804f009c20b867d0ee60472013c073018a2a9c3b986370ce21694038850314fa278448189e30756137c121899101861d043a18521063a260469b84d30e52)) (q (ReplayFast.packedGroup 6 0x10d432785210e0e04fc1b2866f082e146c2a384410212039c164835f0396091c38e807d126a138c34181fb13d6186c4f1818109e203320e5c66f06ca18bc36c81cb040e0eb40f5831b07b20c9209fc70702e20014025801303ae10d432785210516184c3228417073e151c14f8109027e1a4c36986d5040e07ac21d83d9112a2dbc1c58f3506ba0604283413f8212091c0fd8a7d027d091e0cd83b083f707ec0fe83b083f707f40cd4171800a012c00984350b7214642db85b5082e19bc2ee8643049e1bcc408817302e2164417183d303f60fec5538246849f001421a804b0a32105c2ee80130c1e18cc123c247116e02940e88160848f1c1c3278521177205840fec71d1bc907e6600871a83eb18a40f7820683af06dc0258435000a07d42a38421082e19bc2ee839503ae07e4027c301009d07e64fa89ef068a22320ebc19b009619bc3218395076216d40b08b270532075a0fac1b7009610d432780050212039c59c81d3073e0a2c2ee86430c261df4383888716de315c45f814503360ec42b885b702c20e140fa846d15ea0ba405d89b5097507d60fc81f50de50516014871b027f138c49a404b800a012c07389270289012e09f804b086a00142a3801f03c227d40718991183603d433785dd072a14341b64145827e012c21a8521000a0424073814504b217740fbcd73073d05161f684cb0e1212a4327800507a603c43dc8833078a05d40cd836d028a03d42b88aac827f012c1f68709086a193c2908005098a16d42e184f909fa04240738473156a1ee4419813f028a05d6014811513ea22fc38e8f1a828b0db41ae8063102200bc10686d3076104fe08481b71672074c53a839f00e203ce32183b080970fb42548521000a03cc4088b2d07a603c441981750096170c27c80e7028e0fb4084847309aa2cb4327802f199a04fc10682050da607641c384bd00e104fe0db81c914ea213a073c1e1094d012e0ba80f3102210d407383c900c603d4235802f1a16051400e86e10096093c10640e781e604ec05d8b2d07da12a41e980f110660f1426a87b90e12039c2a38109027e33d2073c1eb02ea0fb40798811165a12a41e980f1106613543dc84350a42001407381fd0daa066c370828103ee081a0fec005003a1b8c36b8207070e0a040fbc647048e306c6a8833b0a4d039e0f580f30276204421a8005098e039c621820b003e1b4c0f082810c8e306a0bac0f3165a0fb425483d301e220cc1e284d50f721c242b885b5027602ec740413f98ae3dd209dc5a9080103ce1f687090a4201740c880c705c62a342c38b7f10660f1426a81fd0842042407981750ae216d46d8809101e903ce09f813b01e607dc5a282c703c107f60638191086a00140fe85b509f2147c0ba41fd818e2dfc54682e30322017421a800501ea38c40fe81fb0a5605d42dc85288a57146c6218b4501620782294c05d0b6e0e14379864307b1149e3828b868a4b0c0c5d04523864a0d7a28fc51b18851476357860b0f56018a28bc66d0a6e00fc1d487b0849314cc124451386a21d12288c61d0355110e5878c6715e500de38280e3126a029401b89f30a2226441b483db0886271c4fa831d0e523154764451181c628c201bc31701c60a7c01b811c8a1f011c4e3403783ce0da410282e51dd200dc02c838e81c72d140f380e30a060ba21bec9f3000a27d2071cb4503ce0c5c07189e3006a08241028633050627cc1be883c81c70f545a281e7062e2ddc0718a77174e08221bec0b113222d1418b80910bb631944f78327037a2a3c1be450d90ee27ba281c0c701c6107a028c9ef074e22fc5638b6f0cba140c2868129126a02c40288521196514364f78ead063a387c62a8723138e142e1928ebc8a072b1c5b78717162a3d621d3c56716410a464f7865d0c42137c1d583a7117e1c6c37c81ff052226444478b3f159623547918f5901220c745ad82c6874f0eac1d34501845612d2270c32f192d137627a83d28063010c0184445815e111226cc0b50941132621084a089870c941c44279864a125c13c831282db05b418a44bf82da0e2a24bc325018910c62188d88881b04a449a43e5881a0f920d2c4730349065e2ee8c1a8103065c0198467008602021f2c0cb183503563308f35111e203c1d5861909c20f145b3849701aa0f92255c5310c3a1e1418188be892f1984176449586da018a10ac2150ba2111c60d4215832e11042e840fd8c6611940318811092a00cc10a80fc892b204431982150c3d11b64088c4c88c70d241c4437d864a271a08cc11906f90d7e08c835e833b04640ce414f823215a2025c1190095012608c8048822704640894031829e00c20a5c14b00610d4e1a9803086b30d64018418f831e00c20cbc197006111562ae8030888f156c01844418a9600c20c6c18d0061010e0218030828b05140184143828600c209dc13b0061064e0c980308847158c018435186a200c21abc357006102b6056803088271584018440d8aca00c209fc13f00610436086803087df1d343bc43eb8e9a167a1c7c74d071d0f9e3a6877487b31d3428643c18e9a1672062c76b01890ec63b180c487171d9c06243898eca03121c3c76901890e162c980c487071acc062437f870a03121bdc38701890db61c480c486bb0e2c062434d8d6a03121a4c6b101890cce35480c4865f1ab406243258706) (q (ReplayFast.packedGroup 6 0x26440eb8a31019a04242d280e309f20c32066c04913ea04d4010899103ae28c42868011019a278c1a6838b05aa0d7424a434d809227d409a8021132228c400881d70a1a03344f1842b0146132c0ff82250f8a1d042b8803509fa14842dd85b71b6206b41e1849907e9033609a8021132210ac0518e2b032a214c0f78c57019a0ec41c5834d06ba018c0178347883e2d12066c4cb08e604d4010899103fe15c42c1404980920d1c59c8de102e2022c0ba84eb019a2d140a489f100c2029c20f429581c60a52022c19b0c1e184c310832f008a278a1a3c9910092075c51880e309f20a5607a80db83d60d1a024c011021214ec1c88049167235141664049809227cc0cd8b590022042429d8391167214fc44289e30c420eac0d984031d5a271c18e87231da6193c21f83d1052a27ac0b080da83671c24385835a8323137c1d586210e36073c54f88be80930044084853b072214fc148865d0c3a144c4f189eb0a8224d41f6835b0e1614940c88035167200441068205009218ac02c81b28a83187432e853f013a138c29286f70df2324c398448593d614fc1f6835b05aa1c2c2928049032305240c88392809300d459c853f041a081431586b700920c7424287390e460ab446a8aef167e120c2f5404984a6012412843918a7e26440eb850d014612a42658515154a22fc66389f316b20e444f183cf032a13860f784e08723066c232863300fe1bcc1ca83910692306c11282ff046624d229ec35316b914ee6bd81090a1f00e44c8443f865e10fa113cb45044e143a29bc4c7015a06b2296c4710f450fa634984c2805300a41f482250b9508ae50c822b0e861d142a485428a570ec41c582d5069a147e1ae80628a370db42048062863714fc28941cd89860c940e6831a83e719ac0f94517832a37e4799451389961c2432e8524899f0ccc09f44c18662271a18ac05d0629118e09a8161027e173c260838a844313f41104439816e252a215c13506b2133a208c3570e89100677188be83d307a428f8062821f043c0f4851f0a2d0dee13f82e586f6018a008c01105c90e8e1bf846286cb00a42e54315870a08ca172c1e113dd064e19282e503b21a7a0c6c193031a018c0ea81e885970c941d1428b88aa04d4289426b8c762cb2125c1dd0351004600889ee81cb02b4165407188e6132c3e84025804a037a029c6170d36159c660824a809310e4024401180a60c5419c841100220394531853f00e20d7c21588d5184a09ac35380910d8e0b1a135c2f7137a0fb4145407186ca104403883251e2503961b28f1308220a2c1f684a900e20d741b68063005e09ac002813517b61b1c42782cd16ee1fdc0728841081218d44f8426b862a1044008828b00e20db41ae80630a36220440b802f06c20fb426587090952014c19c818516220e742b8828d14c20c8c45a83d30546100413586c70a5309d4166451b805e0fb4265870916161c6c30787f7109d125e1928b2c88fb0c8c7964401954e1004516441188220a2a20ec0cd03010b9e19282e6882302c420844018646100218ac31508231b1c16643e380ae0b2a1a3c36d05c90cde02b8325092e0c4c0e6c41105c9014e59c8053059a02c4145407d967200240f38ee90839014e28d80110516014c530836508fa0d4c1a3853f13ae0cdc46a8b0b081e0964509870700f9014e1b283e313ae146c42781cd0a52014c41e452986a60c54163405380e20d7414580110d7a0fb40a48709099623e402943e380e20d1c17b89bd064a0f8a28fc37b0219146e531822b08f90c56056828a81870c8c061410d83aa043418a43e387c6213a28bc04300c514361508a308a0f16042bf859b0f1e19a465285f4899313446db44bb8e121c2c1f689c2886b02b41634401865e0ec21d0c44d0a2d0e7e4cb83bd0e5a39121bac0290d110d9617b89bc84f70cbc1c4421d843a07820d3c34f034d087653e827b060207442f38a7d0602074400f8a7d10a20d2c1b285550602074405884ef04390d9653e830103a202c462284a109f2087666a82f7115226ac4dc89bd1ebe19d20d3c21d034e37041d042e3898a2cca144c42305110a6605982ca85131d143a4837907dd0a060598421196109f605984c884f729f456b80b104c739fc16641c9863a2142030c1c900c1093e2f38ad683ef1be40ff828903e70eac6d6417582c20dd209fc1610761039e57384df1271012e27c8f98805300a436986d9000a10d432180e703a6081c13e804b027e06cc197413f8c861b4c36c800503a6081c13e83d90c0d039e0148643086a00140734029886a0014322802901cd01f630d8114805319144f8804b086a001412781d300fa1b940cd8885005101f61278005086a19140e981f7110a27c402581f300520e1c28c813e805310d432785210e1a01f4084802913c6186c0ba41f7800a10d432281f683e7001421a864503e607de14f8793073d07ce0fb89f1000a10d432281d30096081c13d81b3836607ca0e9c1d3073e2ce20fbc64513e2012c21a864f0a42001430786330c5e1c1c03e81f7027e14641d8424f809605c2123c1f903f717f44fa41f7821229f40ba89e283af07845c641cb89fa00d40d6849913bd05c6094805b126901f62a3807d13c9039e07381e104c504fe5b8807d85ee306a025c435000a075c02585dd03ea07dc14f404b82e20014025801303ae) (ReplayFast.packedGroup 6 0x124c12c871b063e22f45628181157618cc2328ee90de60256349843a80ff132c38483010c3a331c32e88bd117e315c55d8ac7195224cc19284c307161a4c2b8843b1852351a02dc30100b500a6084809507da01fc042813f036200a450c81e1167209646f58194827f0354502892307da132c38484730c3a331c45e88bf038a2a945b78a2303c2036c09d822b02470eac7a5817d1c520ee4246865103e22cb404b80a10246265c4ee83610be2068c183413b879211441f640d5863a2d74178407f87da132c3848085067a14fc0e780b9036201fc32781f90926078203fc07f106610fa05cc61d0cba07e204ac09503f500a614f84fd08ca00a437a40959a0a021419e853f039e078404781b1081e22a2047c61d06361f02042c07303c101d60ea81e880e72ce4022c35308690086010808f010a025402281350172022a022c085011e00840228075000a15542d2847101160584275813f00e610c203ac095010a008403a80b98952031c7568b4506be0c9441e4075812a0214047802100ea2644756813b06bd01d60478a30808b0254042808f126a00840088109008a27d400280b902c204fc1c5827f06ba018c17f899101aa1d043218ba3073207bc21685d116b601d410c820481ab02140088021011e0254084804513ea02e409f86490a1102e60088021011e021404a8109008a27d449a809d01721d04593866313a902e64f58935000a06c429085090a2a214c62b80b90c920ec205cc52101b611cc384861d0cc2138c2b883850b6a351c6e7806301760f0c5ff80d51b5a278c1d280330811011649a84e3017226442a089f3029603f4408804503e60c344f1414b926a27ac1948723138e04ee0e68e5b05cd0256047893500220254210813b026a066c4fa81b10c3a0bfc4c880b317c2014209dc0950842023c09d8095084202140478935004200444fa866b05fe264405984a5059a1b0425080db074a06dc4f584f7029a278c4838621029617bc72d888717fe2e641744095811e025409a84550277104408e4095811e24d408484e3010a008400889f5012a066c0d8829113c604ec0b082ff13222d6c19b80fd01b6271c03180ef00ed04ee4fa89350212138c00889eb198e22fc5638a4d01ee0474192810b01d7266417340958212021404a89f301d6058426780db029a03f4031846b042903f61ae889281d7023c49a82ff1322042404a89f3002200844fa866b010a27ac075863308ca04ec0c4881108da060437a833306920cbc07e81d28313063c1c282da812b27d4047893509c6021401080110d7a0a444f182ff132202540b0833716b6271c077862b03de2cb41b682a4812b27d400889eb164e331c45f8ac7149a03dc085832509860eb41894085811e1032039c64300e500362718085158e2dbc552866b012a384c2f6800d0e620ecc0dc8721132d04ee0108441088e0dd460d83330dd5023e04784f9052a26b404784f9003e2422079cb5b1bc1031e2868990811f031c4fa8135031213f401a808f07da12a4079899116b62d145ed8c6503ce20f41e98ee90a3503ce084808f07da132c23981890022031c4fa8005036218740108661026a06cc0de80f3014610cc09d852b07160c9c1928e3a82770fb427e8571070a12c405d858702760db41e440f3831213f406389f5000a06c409a802100221154263828b035a173c2ea89c70122089422f8327032d023e0c484fd0022031c4fa8005036218740108661026a04240d989e1120626b417989910a6e3ab41a58981009227ac23984cb13e20f4c121874108e2023c06685cb08be03cc60d408f899611cc156861d0cc221a44308863154a2dbc3eb8655144617ac3be872d076606e44cb83bd012e030404741898022031c4fa8005036204240d9890313c607b41f689f109be18740c441ed93c6004406389f5000a06c40108661021226b417989911d5a0d2c0ae89eb05ba27c20aec005026a05842798463027e0e2c2ac827f162e2a841b840c7821206cc01080110e5e07b40cd81b10522278c12689ad06b6132c66388bf158e03dc78882e7018e0572126c9e3006a187433581b313c2240c17989910a6e14fc1a2834d0e7214944f588cf11aa235c0b08abb167e20345ad89f11cfa17ac0dc81bf074a0ebc24184890c5a271c12683c907260a0a126c37f018a09cc1264283806a13f41e480630b0e019420480bb0786355c30181d905ae08140b582830e4231fc4cb80ff0f5107b600880210cd61cbc08481ed07da132c07582ed017226441a68b5b13e60c540c042ed806a13f426385371c62129c5a285d5107a119c24a40eb899611cc254801113c60f3c3108291075627cc2f5888701d613820f6c109002226b4179899103da14dc17689eb069a27cc078c46501e20f4c18a851d08d90d3630e831a85db058416a8049048f058409f837b071507b608480210022278c31084df03da07ce29f84b30dfa07ca0f6c10913c60a444f989ad05e6264400880210cd6091c4f583cf05ba18a4197860d03da3ab41d8838900ae0e141c642dd85da0b7425e4247935a0bcc4c880ad098e04244f1829113e6137c0088621004219ac39781b302c213cc4c285cf074614841378246861b2d6c0c040cd88e600d427e85711b9e12c41e180bb0b0e16fc346404982c204fc1c5827f162e0e340b78586804301244fa81350042))))) (q (q (q (ReplayFast.packedGroup 6 0x19e084888b0a621492014c0b30599008617e82b1167201cc0108de10211008617b861d0a72197419e873911aa2c2c3ed849b07da136c03387c30ace22a422583cd006a18ac27a83fa8003005400889f50042000403a8029192a06c4273812906d209645ae89c7003a1c1c18e87231a2901d64fa8011002a008400084e70c3a014400a8011005312d40104001802a00440848531005206c417f899100ea000419889c7167204a412c832505ce1c1c1ee8169032206044f140758566042417f899106a62ce40d884e702520b1c12c8cf1044d00a6008861d058226442a0853d1321008649a80a702120a7449a80a7021227d44c880b703622d6401085390686075c2868363015212a40d987db1e1e22f439189c7064a2cb4014814707a6278c27d89a2804302dc5ac81b1132224d4053810913ea00844e38a3905521c8c0eb850d06c601d4054c6130c420a1c52b4075926a06cc4f089030fb63c3c45e88c9117e14d45788b6f158e109471f87bb0086278c56f8ccb123611ec0dd80a90585010e01a8633165d00865ac81b103aa008420980b518360f5c1ca8257008601d2010c1d5015e008205bc991126a06cc4fa86bd0ba602dc29c80c70686134405c40b78cba1af44c881d706c60e9c45f8ac70656271c0ea84c31e220c94165826a814f06cc4fa8531011e06c405380ab9672103c0c889e2814f143c4fa408f89b614c40d9861d0cba1c6c16088bf06062642040cd5d076101fe3a18dc1143d01de5b9812e80b709544c8404986660e241d8835d0add011e3a0897b06660e241d8835d08b5009e5a38740804306340874015804200540138047060202da023c2fd09f20bdc00f807a804f008418080150042009c02389310092016c497807709ee09f4428850b06bd01de01380471262016c497894b004200540248077177212a40ba80ab07a20b242918b2c80ef004449c8621125e021c24080b301ae03b4171842e80b70bf4010404985fa24bc03e800903ce2c9c7748175000e029c2ef404785ee0082013c021004e0782014c1931659009e00a84f90162080425080fb004e0f242e485bb07060ec200ec353053100560108301002a04d405b82fd003a12a41f68028803b005400281b100221874023802105fa0a343308109060202dc09a82f70936132c3848cc7117a232445f88c518ae207440686d10356112c349807b0092033429b84fd003a0e1c19c8bdc809311cc02483b10ae2351c05d8bff05ea20ca024c3f11361011e00a802100830f6c0f0402985ee0374024815c802b00840848301002200a40238a31087224bc02a8ac500b605842788171010e036c07e8eaf00c60604032846700ee00cc0d88041051a184c18080870872015419d866b11d624dc0a683370b9a24cc29080ed0e4603bc00a8c9111aa3b141d783b3090611640dc87031aa6212202dc021008e00440848029060210e45188055158a0cec335892f050a2bd4384817101b6016c0d8819b08ca01fc30983d30a4a0a8c290853f0312018a03fc1ef065e3ba4236405b8e122bd462a834d0e4624cc192805701d5011e0148109008e12a41f681fb008e12a41f684f302c20084008805500b606c40cd88a900fe0a6c119405b8022008402a804703c213cc0b084a907da22a401a853713e21c1c0204055867619ac31083ab00b632347ac40418a7e004419d866b051a18440208c91119e236c46a88d71576207459f880d0bd631ac1d7869302b603141e183610c060e743a7817918fd011e0088021008e12ec52884cb03f6078406d83c900aa286427e8035027638c443c8e7f15fa04dc38d405587560152023c02100220cec02383ed0e12016c06d83c9010206c40cd808503960882042c3cf10661382040c0db07da1c242658cc718aa04ec3918833092e272a023c0470362066c0788d051152016e31083ab08020452023cd0505fa127c04784c7015a06b4454812b03c60bdc4d581b700ae0b1a018c32f0c521bca014c02102120c04008802902c2016c21c8171010e00c40d8819b03c22ce407e80db01b2018c562846b0322148429f814d0ba100c602d802102120c04008802902e21af40f08b3901fa036c0a4806301020d4c0a6804304b6094420a864710da105c0238447022e00c2040c3010872021c32e861d067a14fc05c8739098a039c46788d5006601dc55d8b3f040a17ac0ec83a50c060f0c204405b8022008401484a907da07ec014810900b6066c0d889ed09520fb4042833d0cba14fc39c88d516160bdc59f861d079623ec38d81e105fa27c43be85eb0766120c04089ab1b3605ac15a8138810312a41f6840b0805016e25483ed09e60584084805b03620a7c03f8081048e1dec042853f1152188426f81cf0e0e07dc327843e810306642b6407f88ca0d9437a405b8212187432e805b09be021419e853f03ee073a02dc4a907da0bdc4d8816105aa091c25483ed009100a608483010052066c0d8807f08720a1432e84cb0e12331c45f8ac70d0e32a4562893300b60c94040833d0a7e02e2040c10d00ea0524040407f80fe0fb423984cb0e12187466388bd117e071462b8aa516de3d9c09f8a0503c201cc06d80d5144604ec0918a18827f0fb40f0834d00e501fe0fd8d05010a0cf429f80b909961f02014c109060200a421c88eb050a016c38484cb00fe06c414f81e11672) (ReplayFast.packedGroup 6 0xce43098707049e14e40fc8171098a2a044288ecf01fa1dda019c48100260bdc019408180220054000800d03c201d40d88633030a00d42f38109010219b43358659011e22d40fd4081806a06c431981850a6602044f840758362061403a8099860202340b84075864618cc01a8075021202c431c84fb1b9612840b188110282067203ac0350c6614cc03a866d0cb227c4047c4db0a66184c383871b117a22fc4638abb154a220c00d8d590b66121c22583a5005101d626d8035064618cc03a881101020cbc13d81730761020626d86130e0e1c6c45f88c71c26220c1d285b3089600a203ac035064618cc1058885036e021c19781ef00ea09ec1688080810f184c3838c78810b02c40b18afd001101d6197827b05a2062c17240518bce0422023c22d033900a61fe84dd07ed00360068029008e01b44c84047808e083c014c00d00520782023c00d00a2011c036c3571d59011e0288011001a000400a8991037a01b4211844513d6134402389f302a21984411404780a200340368423000202bc35e83230e82287c33e8671008e080a036c011000201444c881bd0366005408484db00da27cc0a8866118f101b60848011000201444c881bd002a0bcc4d6835b095201b44f183cf09fe3ccc270406d80a200d402a8b4480c700041ae822280ab079c7748afc80a300340f0835701c9011e1df80af09f61364513402986ae2142006c001002a004400681b1008e00a4009866b0676078415b82f700a200cc24080b313e2184c18080d719b603ba019c109111611e41808531010e149406d8613116a2cb4019851e80a30144059805519aa26c202ac0510c42015445f87910602021a02acb6f158e2f9470c85e280a3042402a8ac4805300a402381e1015a098a014c011002a000402381e1015a018c084807500da004400a8001001a06c402381e1015a018c084833b0cd60144401862109ca126c3848df7005101b617b804680c7136c2988be511aa2c2c4f8861319e501464d88f970109011e00681b10002005400880471462264402880b301d101464fa89351462264433581090a62014439c88d5184a2cfc58582f9135a036c03686130c4222d40f789e300663ba4031406d926a042417c89ad0a62019c3ed85ed178a27ac0db89e301fa0602028c93504de0be44d683250ad5011e00a8011000206cc02380ad00a204241f18ead01ee235458587910082278a028c1b313ea19ac26d8531192a1492023c1b3002a27d400880010cd6264420381bd05e60d6c2688c9500531c6c36e8c52801b00440008015008e0034009861d05fa2b8c330805106023abc014405186760424180888b0a62012604381f8801b011c008861d002a00044fa893509ce01144c8805109ce278448180110c3a0424298800d0b8901160ff8044808f005400080110cc2011c17e828d055e012405682f700da01d631c84fb0942050c643406d9006126c3848235136220cc4f8404985fa0abc05682630212136c17e82af0c3a198419d80550a6212ac17b85251c120fb44dc8707074a0bac4d84047802227d40d9808f021202bc02289911d5a0c74085872318aa13142508201028603ea022c61d0cc2101c0de8363038d010631c84fb02861282000c04500820002022c001002a004402281b10186264451881b1018626441bc8ce716b201b44d6835b0952012403a8047021101d621f861303fe2a440518853032a2aec4f180350c661a8c04a820a80930de41ac874707ca032c024406d8362030c4844045800201b402281090d7a000400a893504aa264403a84a913e202644d680e30152271c15480b513c613ec01a80b782c60d1a05ac01109a2331c463880f117a2aec0d989e1033e0e6c1e283a91a7e175a054c34f064a05b413c409984aa242203ac93500020954150404580020114036c2ff00b501960d780bd078d011600a84db002218744f08903000224d40d9871b117a232445f88c71616315c55d8af1154a2dbc441825513220bcc4d6835b08e62a4400389e3006a00841ef89c70552285c3eb872d008a01d406d80b500da06ec054877d171e0b0c32f848b0132019205ac3b303822e2a054c1070d3a076c10b825f04d902660a9857b185d019641d88f100ca16cc0318177086d01b623984db0c3a1c6c45f82a90fae1cb445e8a17118a2034463888316de2a944648af11576315c04c81b7057e0a5c2978b6911de265c2f487f3017e113c12f8293099a0194036869300c615c41ae80c481330aa41618099024d01d61ac82bd0576145460e877c808b2d142818b7680432d7c63240078c3a0eac71481a5057e22e2000c00106020004003894b00420a740f04021800e252c25d8001002a004408481e11672011429980210362103c50c83ab0f2222fc55281a507da17f2010c109002a001c4a5800103c22ce426d84bb0022187438d88bf154a0bdc4e1852907d9001e00080150022001c01081b103c202a403a8171127218cc03e40a983c20da459c81c9053a00a449980870a721c8c34240a78a720cf439c4021836204240f0829f004201d40b889390c6601844364075881e22a4419825880430bdc59c8531053e06443838bc503ea309449888d5124a01ca003c001002a004432e861d004207840b88b39010e036c03381c910a22ee40148b61001203f429c872303ce018c00386850809)) (q (ReplayFast.packedGroup 6 0x22441d81031199009631f8334801b1a840704005800200143828011037a0cfc006866b0e3a21dc29c82ff0d0a0bcc0f083631206143438e8b9f11b2220c29c88cf161e055462b88470af22d2403789bf0ca609dc38787bf1bd22262006c00505fe06c401282ef011a0032012c3630002087400881bd0e0a0a840eb802513e212a421e871b07a6278c45f8633006a2a945b78a91171604241d28b42804f0bfc0e84005800a006a012cc950021006e0f08990802b19b41da4005800a004e000801110ee07845904005946227c40d88001043a00440de89f5000a244c0098109084611144f584d1182a021a009c001000a244c0088613037a1c1426d80870e36193c45e88bf118e2dbc4418b8f01060e944f18633006a00a422582f306b611cc26489f90a42271c1a88746801b0bfc4a54001802a00040068013004e006c4f889e308a6004433084e50c4227844818a59009a021c46488bf118e23140db81b916e62dbc441880d074217ac79a86c90d961b4418881090d2a08bc1188025126a05fc1f0893b1076024c07f812c804b37844c8401b802a004c01389e309ca0044310800d000206c40168a311322006c314802513ea19ac1a285390e7200cc46a870b167e26b42f681ef16f500960d8832f0c520c8c13d83b102e6204401886ed1ea211bc03c8a1f00b222d428c847d0719006e0d8801300220054000800d004e278c31084e50e0e00cc4fa8323004a193c0168935005e006a012c01300220004006802713c600b400a862109ca1c1c01989f5126a00bc084817f004a022c0b84025946226440d88935007e22443cd817101fa20440748091062e00240f38b77040a02ec012403f83620c8c03f834b0c4217ac1d282f9135a03f400485e116ee25ec0898741093a12dc50f402f9e0e0eac42e885916e62aac04185eb047608e4108402d83620054009802713c613940088621001a00040d9803313ea0c8c016827b0c520cbc1d88173102200c43768f5108de287c017851914ae26b455082f308fa2642016c1b1002a004c0068001064600b4084807f01e6264408c82f3135a0fe419284bf039900b600981b3004e278c0068001002a0044240802d1d5a00fc4d6835b095213fc28b403f93020c744f08011120614cc0ac8831112a0eac2728621055a00fc336865909a6028404b8051024204cc4cb824b110d014623a83b90e5a334a01fc3ab0a663cd46d688871122223c59f86fd08ea11dc0e287eb159631b4050803f05720c3c1848051023e040408381b9047e01a4088403f807e113421340518482047c187402d93220a84051819503ad009e009800d000200540088027001727c41ea89e11206002c028893480171c1c30e866109ce05fc2b38087117a232445f88c7118a06e40df8abb0f362a945b78883101a17ac54386c900aa0c14016800b0126208406f881f0fbe0be4032405581362d52028c04d1322278448180510c3a198429984db0ace021c45e88bf036e06e455d8aa51c26026c6f5848e809b19840de804986c6021a019c66b068a14e40fc40278026009c49a82ff132206c40248033011501260098027081900ce00980fd0619009e4f88013004e06cc0068001002a004430980330bce27d4084866b0a72136c2924033806a06c402a800d002a004c01381b10646011c084853300663ab44c0831d036600444f08903000226b4024807513d6018c3368659009a06e40df823b0bd20ef40d28b95026101360d88323004e004400a8001001a004c48189e103663ab418e89810066011c08489ad009201d44f580630c9e1d0432c866d08e60ab429980350c660134429885d10b22b7c5b98aab0e5a2e3c3ca83b304961e0c04b812e809b196433682ad0a66184c2488515034a02841d28029089611840a78505009a265c450821303ba1c543d687ff112a21fc30085ad0e4e12b416f406388e60ab429986131b5a0ebc03181b703720b34048827510a6217450b807680c7184c6d683b3075e0ab43be8887111e285c56f8acb0e5a12440314075864600d43198075010205940b3838a810320440ce805904d101260098ead130226b4084800d002a00cc19180110c2606cc01a863313c2240c000817700ea27ac040871b0a6622fc0248aa50921020623982ad0a660c8c30980350c6636b41d283af076600a42308087036e06e444282090dbe1b9c0ec8741029e0b3428c8275070e214c1b087fd038a285c16f80c1073d01d601a84f501f22d140648afc808f00d40d880b10c7213ec6e58163143e011a02ac0550011018e12589968093060c0bd8533090222fc45e864f0cda19643a08487074a17a41d9802908c2053c282883b132e077c0d44033806a131426d80850211009e0d88013132200d400081d700c63394111401b804e0422009c01b002a00340008011006601d456280490cd6004a024c4e50c420ce418080130a72012203ac0990067004400a80010036000e4f88003106622a200dc01500220784006800100661af43308301003602642e9894b014e0bdc46b8931101a214428883e906bd006e0f08033001a000400a89f100220144383861d0cc20ce40c2853309b6159c0f28087117a22fc46381b9037e2aec55288830036041c6ac849108ae16bc3c1815f0ca500ce00a801103c2003400081b100ea0204019866b15ad00ce4f880330212) (ReplayFast.packedGroup 6 0x400280030022042453e89e30a6e0d341f680171d59004e00080050e3a000c38280110026074400c830118aa0d044c840199e3e135c28640138022000c35e81510002001458e800b855e2642004c0050022000c39780450036198400087050d7a054438e8f4d021200240e8802509ce02cc6098c548013001400880030e5e011400d88510022000c330800500021c1435e81510e3a3d34084872f008a006c058831d00661f1c68a88d5098a2cfc251841b0599001600280130002000c35e81510e0a00443308009001610e4274871b13e2231440688bf16de22f455d800300021af40a880110cc20ffa005c3d50eba042427c8a548013000410e89f500061af41f780110cc200143828791118a203460f84690006000435e8151000a114c00886610e0a1e44462880d0d961a5c18886c9118e220c45e8b0f038a139410e890313c227d40098d3713020e8471a837714fe0982002c00b0026000410e80030d7a27d44f18005135a006421c802b021213dc2aa8ead0012049429685a48057000400186bd00220b6445e88bf16de00ac59681ef16fa00b653585dd04fe0f02015cabb0026000410e89f500061af40a887050022198434d8e7b087623b422189808033004c000821d135a27d400186bd02a21c141ad8ead0bce26040848b45005a132c0f3871b088622f2002c2d302e20b4c0098001043a27d44f1800b09fa00d400281090aaa02c44e64005800208744fa80131d5a26044f0800480170004009821d000600444fa89e31d5a002c69b40138002087400c89910056004c179802b0022000c0008705037a078c000821d13ea04244d6803181c63312015c0030d7a054400881bd0cc200043828c770f210066000821d0032264200ac0010e0a004400186bd02a21c6c462880d117e2dbc330869b010e1b3400a86ca800b00144f840198032000410e82f30056278c1388001043a27d4084855509ee28c407184a0805700641798001043a278c000821d04e200ac518802d8c5607bc240800300021af40a8870506b613f401a84cb0852082c38d83c306de382c45e402b802206f40018661010e132c28640198002087400180110cc226440de804916410016008800300020dcc1b38019000900a6000871d000600443e388d5167e198434d86111d8a0e5c65080158bd606fc1478418800b00440018611055a000439487110cc22bcc1b3881b11c223940ee87d70fda026a001c1b10052004400a80010e0a00ac052802d0602278c31080030e360d147a74003802200540008301000a0424001842101661b044f58319063a0a62015c029000600b4084802b0c4e034c4ea8128805700140168109002a0004014801100620d145ce823711aa135c1808129167e00ac4f54031800600b408484f704fa0012016c029005a00be1808b20805b00a4000801109c600543358005046e2c540434029800207444f880110c2600543358003000a00a4016804b021100b6008861300021c142408a7d13c6232c08a4029800a004400a866b0006000429b84fd006a0d144ef8bb117390056001800e801b02c41004003836200140168015001a0004084802500060742012c011068a000472788d9110614e4382871d0d0a0c0427382ab13c608dc6f684af13d5000e29c80010e0a0d14008871d0d0a179c00189e2801b0094002801500020874016810913ea00a44d68ead1302049400681ef1dd2204418b81f4801b240c4f0817f09ce000438280110c261c6c45e88c9118e23145878b73110631c471e802f001a278a017c0010e0a004427386130e36231c44188bf16de22f45878729120604240bf83d50c6600ac4f585791afa16c402f869308961bac327830501260ad408180bd08f61e92015c4ed00560b3425181b7074a2e3a015cead058a046c5a2402985f20096000821d000a0054084802d0e0a00444f089f503a23ab418e8981024a011c4f18791117a23140e28b0f0742009401489ad156a007a014c93d055a08a425c857504ca234a012c01100021c143c888c5074222fc5b788bd161e071448189e1005600944d6843d06b5009615683730452009425c40158002120453e802d09b6004400a89f5068a08dc4f84015802a00042408a7d1d5a001200ac001090229f40088705005a240c12489e30c6600a40bf8533013a0edc4f580d3000a0c741a58981002a0f340b88bff165a05bc082838e802b05fc00880010e0a120453e89e11206092429984db0c261c6c45e88c9117e231c0e2815716e62a9400a888304222d5417085af007a00ec38089b30efe1d4c0704029800a00042408a7d03a23ab4000848114fa00b40028981063a00042408a7d00221c14481824913c618cc01a89f100021ca42408a7d00221c144f089030492278c29984db0c261c6c45e88bf118e07140ab8b6f002a33844418133074a0ecc01482b9089608a4264835a805b00bc0168005021200c44f8403380021c14008831d173a23545858791119e2c3c02b803313c622a44e58bf707d900ce0598040806302cc14c80110c260004335831d19b608da017c001005a1c74008866b0e0a3d343098001090229f4590402d80020874002806d13e90016002801a80270bfc21c400580260014007c001043a0df2002c0050035003621e83a1001a0cb40008729161e071400887950f0e003c56f826508fe))) (q (q (ReplayFast.packedGroup 5 0x263a013c33d0981009600081d100060c041b4899080470004001821d13ea016c00cc0270001005e006801909f23e6400d8011002e000438e872f0e0a13e415b82fd13c6008c1f680e309aa03d462a8f111471005e0008003043a002c15b81d70002087401889f4801f233c55789f0801b06c40018017004a003420781e10006103c011400d802e13e40068f9903c10036012801709f2000c0d8829f001e18a40118b39001a0832007c0110002278c3108025135a240c00b84f9001e1c1438e802913d619d41e288bd117e2aec5b789790bfe0774350802b132202c400680d080570a9c665864d15bd00a600b84f90952007c1504025802e000c0d8829f0086005c001829d0362003c0f083ed09520f3c27c89e301c603d412e81eb004a18a4357860c804b00040088675118e203c45f8ac716de22f455d84d50c42240c4f084f90e0a1c741e2821f0bfe1a842838b2500d5005e0b881b1003218cc00081d10006005c17d807d0641005e0d8800f0002006400b82d30c6613dc23281d100060a7c4f089eb09ae2c8400087050e3a004430983d30e360fcc45e88bf074a2aec5878b6f171617ac32786570cd21bbc349830b0c021d540d0857f0436099a00bc4f70006005c59c841c803305c400081d11462006c180800316720b3400080371689005e518801a802b0014298800103621c140088a7d000600540e882ff13222ce40c880031672000453e8b59002a074439783eb0a62136c38e87050022278c17c89ad04b2124c0c080671e1e0174327831d0d46094c32583d8802b14c400087050006004400a80ab132100560018038800b04240008a7d000a004e001800b80b627d2002c1b100021c140088a7d05e6002c3c888bf154a00140018001002227d40e8850106f2244c04f86be800b004400087050f2222fc5528c6f075606c400180050c9e27d41ad891306b238dc0d2400b85e6000c0008a7d16b2136c0d88a310013004400189f513c626b41bc8913006a18cc3518a5704161a4c30981d904790016343801080070004002871d00061af40a8870500221984009801500120744274830103fa1c6c62a8521117e0c741a0834516de264405984a5059e0e940c34009802a0024414800a802b00140018001021229f4148400b800a0004008800b06820c64286401380120004009801703a200640178481000a000c35e815100021a6c0148015048a0d1405284d7050227aa00cc00103a2001438e872f00061af43828011021229f416c84e313c622fc62a8b6f04de00640b88b2d17fe07bc1c0802d019d006600080050e3a1c14008800318aa08bc02940178026002441480130012) (ReplayFast.packedGroup 4 0x8744fa400789f613bc5074005802a120400380050019001e0008015090229f4001800713ea0f6c7924007800e0054000848114fa004a003c00b05a600043828011001a136c30e871b117e2dbc552848114fa000c0e8835b000e278c01189c7036a0082005c0150002120453e8003001e002a00ac0010e3a12040068011002a1c140e1400d801a0424000800d14fa000c01389910072009c000800d14fa264400b801100060df428683df08e6132c66389c713f222f2013c0170002003453e80031af5005e00b800d021200043828a7d0006004401381b106fa1c7429f80ab0a7e264415080a3068601c2013c017001a0424008800114fa000c35e861d004e0adc12a800b07ce1c7429f82910cba0d344f18731090a233c2b889ba804f000400b800d02121c140088a7d000626440eb82a10146132c66388bf154a38a44f18035027601741a340178002003453e811d001a000453e8003002e00961ed89f4802f0034084800103a2138c3828a7d0006004429f8b3902e215040c8849303622d644f1814503fa119431988bd0c9e1bbc1038abb012900360018017001a009414e801a804b00d427b8003056e0bf40eb80e3016d008e1dd8b44801f0adc0eb400d8002005c27b800d0022008c38e8019004a009c3e3800f02e1009e013827d1ad2)) (q (ReplayFast.packedGroup 3 0x6605880031725005600c8014802f11241f781a6802b05c44c88003004a003400081d109ce1c14009800300221c74756831d1a2a31545a2860f16b20182009c005021200340018001002e004c17e8013003a0004005871d002a0b4c006801100062c8402481b714620d6c2688579087a0d544f1845d13e5007600982fd0016004432e8013056e0dac32780010e3a00341f5801500062c84309836314620a842bc843d027a278c34986a28037003458480008027004c00a82d3000a0424001801b053a01ea00dc013009e000200bc359051100560078001000604a40e880730035004e0028109000600744c8400b8002) (q (ReplayFast.packedGroup 2 0x29f4009800d043a14e40c28011067a393c46c888300361c74382868506020744003801e800700140848015001a00040088003001e0b4c00c89911642184c005872f002e271c1ad84d1087a06d44f98b590011002e00680010026002c728853906c6149a007c00f0039005e0068003002e000200ec0151322) (ReplayFast.packedGroup 0 0x1e4c00181e10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h84 h96 h113
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),Z4091,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u37 Z1875 37),(R Z2616 u49 49)⟩,⟨⟨Z386,Z3760,Z386,Z386⟩,Z1177,Z2117,Z2795⟩,⟨⟨Z602,Z3908,Z602,Z602⟩,(R u60 (R u28 Z1413 28) 60),(R Z2273 u124 124),(R u57 Z2928 57)⟩,⟨⟨Z772,Z4010,Z772,Z772⟩,Z1591,Z2401,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,Z4116,Z1058,Z1058⟩,(R u37 Z1910 37),(R u60 Z2661 60)⟩,⟨⟨Z458,Z3820,Z458,Z458⟩,Z1224,(R (R Z2166 u105 105) u122 122),Z2817⟩,⟨⟨Z658,Z3932,Z658,Z658⟩,Z1502,Z2329,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z814 1),Z4028,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3359⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3674,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1101,Z4135,Z1101,Z1101⟩,(R u37 (R u7 Z1974 7) 37),(R Z2722 u49 49)⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,Z1305,(R (R Z2220 u105 105) u123 123),Z2862⟩,⟨⟨Z690,Z3952,Z690,Z690⟩,Z1518,Z2349,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z884,Z4046,Z884,Z884⟩,(R (R Z1763 u66 66) u97 97),Z2472,Z3427⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3718,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z4154,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2049,Z2766⟩,⟨⟨Z573,Z3882,Z573,Z573⟩,Z1384,Z2238,Z2896⟩,⟨⟨(R u71 Z733 71),Z3971,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1553,Z2373,Z3257⟩,⟨⟨(R Z938 u20 20),(R Z4065 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1830,(R u121 (R u113 Z2532 113) 121),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3591,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4103,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u37 (R Z1888 u5 5) 37),(R u113 Z2636 113)⟩,⟨⟨(R u1 Z396 1),Z3776,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1191,Z2132,Z2801⟩,⟨⟨(R Z621 u5 5),Z3916,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1469,(R u37 Z2281 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,Z1597,Z2409,Z3325⟩⟩,⟨⟨⟨Z156,Z3645,Z156,Z156⟩,⟨Z1077,Z4120,Z1077,Z1077⟩,(R u101 Z1932 101),(R u84 Z2680 84)⟩,⟨⟨Z462,Z3825,Z462,Z462⟩,(R u57 Z1242 57),Z2170,Z2834⟩,⟨⟨Z670,Z3938,Z670,Z670⟩,Z1506,Z2335,(R u57 Z3118 57)⟩,⟨⟨(R Z833 u49 49),Z4033,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1724,Z2453,Z3385⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3691,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1112,Z4140,Z1112,Z1112⟩,(R u101 (R u71 Z2000 71) 101),(R u113 (R u101 Z2738 101) 113)⟩,⟨⟨Z526,Z3864,Z526,Z526⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2225,Z2871⟩,⟨⟨Z698,Z3956,Z698,Z698⟩,Z1532,Z2358,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u84 Z892 84),Z4051,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1788,Z2477,Z3443⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3724,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z4160,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2056,Z2770⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u60 Z2243 60),Z2903⟩,⟨⟨(R u71 Z742 71),Z3975,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1557,Z2377,(R Z3262 u123 123)⟩,⟨⟨(R u84 Z947 84),(R Z4070 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1844,Z2560,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z4107,Z1025,Z1025⟩,(R u101 Z1895 101),Z2648⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,Z1202,(R Z2141 u58 58),Z2805⟩,⟨⟨Z641,Z3922,Z641,Z641⟩,Z1473,(R u37 Z2290 37),(R u57 Z3012 57)⟩,⟨⟨Z791,(R Z4019 u96 96),Z791,Z791⟩,(R u28 Z1607 28),Z2415,Z3331⟩⟩,⟨⟨⟨Z185,Z3653,Z185,Z185⟩,⟨Z1088,Z4125,Z1088,Z1088⟩,(R u101 Z1937 101),(R u84 Z2689 84)⟩,⟨⟨Z482,Z3829,Z482,Z482⟩,(R u57 Z1251 57),Z2193,Z2841⟩,⟨⟨Z676,Z3943,Z676,Z676⟩,Z1510,Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z849 65),Z4038,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1730,(R Z2460 u64 64),Z3397⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3703,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z4145,Z1123,Z1123⟩,Z2026,Z2754⟩,⟨⟨(R Z545 u73 73),Z3874,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R Z1340 u92 92) u122 122),(R u60 Z2229 60),(R Z2885 u64 64)⟩,⟨⟨Z704,Z3962,Z704,Z704⟩,Z1536,Z2365,Z3226⟩,⟨⟨(R u84 Z903 84),Z4056,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1814 u97 97),Z2485,Z3458⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3746,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z4167,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2060,Z2781⟩,⟨⟨Z587,Z3898,Z587,Z587⟩,(R u28 Z1397 28),Z2254,Z2909⟩,⟨⟨(R u71 Z749 71),Z3999,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1563,Z2382,Z3298⟩,⟨⟨Z958,(R Z4074 u96 96),Z958,Z958⟩,Z1861,(R (R Z2565 u49 49) u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u5 5),Z4112,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1906 37),Z2653⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,Z1212,Z2156,Z2810⟩,⟨⟨Z652,Z3926,Z652,Z652⟩,(R (R Z1498 u89 89) u125 125),(R u101 Z2304 101),(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z802,Z4024,Z802,Z802⟩,(R u28 Z1617 28),Z2430,Z3338⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,⟨Z1094,Z4131,Z1094,Z1094⟩,(R u101 Z1941 101),(R u37 Z2703 37)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3837,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u28 Z1291 28),Z2205,Z2856⟩,⟨⟨Z683,Z3948,Z683,Z683⟩,Z1514,Z2345,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z871,Z4042,Z871,Z871⟩,Z1749,Z2464,Z3413⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3712,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,Z4149,Z1127,Z1127⟩,Z2033,Z2760⟩,⟨⟨(R u28 Z552 28),Z3878,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1346 28),Z2234,Z2889⟩,⟨⟨(R u7 Z720 7),Z3966,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1546,Z2369,(R Z3234 u64 64)⟩,⟨⟨Z917,Z4060,Z917,Z917⟩,Z1820,(R u121 (R u113 Z2519 113) 121),Z3479⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3756,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z2790⟩,⟨⟨(R Z597 u92 92),Z3904,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u60 (R u28 Z1404 28) 60),Z2262,(R u57 Z2921 57)⟩,⟨⟨Z761,Z4005,Z761,Z761⟩,Z1571,Z2388,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u84 Z1000 84),Z4079,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1868,Z2594,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1012 84),Z4095,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u37 Z1879 37),(R Z2618 u49 49)⟩,⟨⟨(R u1 Z389 1),Z3762,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,Z2119,Z2796⟩,⟨⟨Z605,(R Z3909 u96 96),Z605,Z605⟩,(R u28 (R Z1415 u20 20) 28),(R Z2275 u124 124),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z773,Z4011,Z773,Z773⟩,Z1592,Z2404,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u69 69),Z4117,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 Z1912 37),(R u60 Z2664 60)⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,(R u84 Z1227 84),(R (R Z2167 u105 105) u122 122),Z2824⟩,⟨⟨Z659,Z3935,Z659,Z659⟩,Z1503,Z2330,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z817 1),Z4029,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2444,Z3380⟩⟩,⟨⟨⟨Z287,Z3675,Z287,Z287⟩,⟨Z1102,Z4136,Z1102,Z1102⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2729 101)⟩,⟨⟨Z514,Z3861,Z514,Z514⟩,(R Z1313 u58 58),(R (R Z2222 u105 105) u123 123),Z2863⟩,⟨⟨Z694,Z3953,Z694,Z694⟩,Z1519,Z2353,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z885 u20 20),Z4048,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1765,Z2473,Z3428⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3719,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),Z4156,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2051,Z2767⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,(R (R Z1388 u89 89) u92 92),(R u60 Z2239 60),Z2897⟩,⟨⟨(R u71 Z736 71),Z3972,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1554,Z2374,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z940 u20 20),(R Z4067 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1839,(R u113 (R Z2537 u97 97) 113),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4104,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 Z1889 101),Z2639⟩,⟨⟨(R u1 Z398 1),Z3778,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,Z2135,Z2802⟩,⟨⟨(R Z625 u5 5),Z3919,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1470,(R u37 Z2284 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z779,Z4016,Z779,Z779⟩,Z1598,Z2411,Z3326⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1081,Z4121,Z1081,Z1081⟩,(R u101 Z1933 101),(R u84 Z2683 84)⟩,⟨⟨Z464,Z3826,Z464,Z464⟩,(R u57 Z1245 57),Z2175,Z2836⟩,⟨⟨Z671,Z3939,Z671,Z671⟩,Z1507,Z2336,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z840 65),Z4034,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1726,(R Z2456 u64 64),Z3386⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3696,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1116,Z4141,Z1116,Z1116⟩,Z2011,(R u101 Z2742 101)⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u60 Z2226 60),(R Z2880 u64 64)⟩,⟨⟨Z700,Z3958,Z700,Z700⟩,Z1533,Z2359,(R Z3210 u122 122)⟩,⟨⟨(R u84 Z894 84),Z4053,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1791,Z2482,Z3449⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3733,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z4161,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2057,Z2771⟩,⟨⟨Z581,Z3895,Z581,Z581⟩,(R (R Z1392 u92 92) u123 123),Z2250,Z2906⟩,⟨⟨(R u71 Z745 71),Z3976,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1559,Z2378,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u84 Z948 84),(R Z4071 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1854,(R (R Z2562 u49 49) u58 58),Z3534⟩⟩⟩,⟨⟨⟨⟨Z61,Z3614,Z61,Z61⟩,⟨Z1028,Z4108,Z1028,Z1028⟩,(R u101 Z1896 101),(R u60 Z2649 60)⟩,⟨⟨Z441,Z3784,Z441,Z441⟩,(R Z1203 u20 20),(R Z2142 u58 58),Z2806⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3923,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R Z1495 u89 89) u125 125),(R u37 Z2291 37),(R u57 Z3013 57)⟩,⟨⟨Z795,Z4020,Z795,Z795⟩,Z1609,Z2418,Z3333⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3656,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1089,Z4128,Z1089,Z1089⟩,(R u101 Z1938 101),(R u84 Z2692 84)⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,(R u57 Z1253 57),Z2194,Z2847⟩,⟨⟨Z677,Z3944,Z677,Z677⟩,Z1511,Z2342,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4039,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1732,(R Z2461 u64 64),Z3403⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3707,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z4146,Z1124,Z1124⟩,Z2028,Z2755⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,Z1341,Z2230,Z2886⟩,⟨⟨(R u7 Z710 7),Z3963,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1543,Z2366,Z3231⟩,⟨⟨(R u84 Z905 84),Z4057,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1817 u97 97),Z2486,Z3469⟩⟩,⟨⟨⟨Z360,Z3752,Z360,Z360⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2783⟩,⟨⟨(R Z593 u92 92),Z3901,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u60 (R u28 Z1398 28) 60),Z2256,Z2910⟩,⟨⟨(R u71 Z751 71),Z4000,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1566,Z2383,Z3304⟩,⟨⟨Z969,(R Z4075 u96 96),Z969,Z969⟩,Z1865,(R Z2567 u58 58),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,Z4113,Z1050,Z1050⟩,(R u37 Z1907 37),(R u60 Z2655 60)⟩,⟨⟨Z451,Z3791,Z451,Z451⟩,(R u84 Z1215 84),Z2161,Z2811⟩,⟨⟨Z653,Z3927,Z653,Z653⟩,(R (R Z1499 u89 89) u125 125),(R u101 Z2311 101),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R Z805 u96 96),Z4025,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u28 Z1618 28),Z2432,Z3339⟩⟩,⟨⟨⟨Z261,Z3665,Z261,Z261⟩,⟨Z1095,Z4132,Z1095,Z1095⟩,(R u37 (R u7 Z1962 7) 37),(R u37 Z2710 37)⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,(R u28 Z1299 28),(R (R Z2217 u105 105) u123 123),Z2858⟩,⟨⟨Z685,Z3949,Z685,Z685⟩,Z1515,Z2346,Z3199⟩,⟨⟨Z873,Z4043,Z873,Z873⟩,Z1752,Z2465,Z3415⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3713,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,Z4151,Z1128,Z1128⟩,Z2034,Z2762⟩,⟨⟨(R u28 Z554 28),Z3879,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u28 Z1347 28),(R u60 Z2235 60),Z2890⟩,⟨⟨(R u7 Z722 7),Z3968,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1547 u96 96),Z2370,(R Z3235 u64 64)⟩,⟨⟨Z930,Z4061,Z930,Z930⟩,Z1822,(R u121 (R u113 Z2523 113) 121),Z3488⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3757,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z2792⟩,⟨⟨(R Z598 u92 92),Z3905,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1406 28),Z2264,(R u57 Z2922 57)⟩,⟨⟨Z762,Z4007,Z762,Z762⟩,Z1572,Z2389,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u84 Z1002 84),Z4085,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1869,Z2600,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3586,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4099,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u37 Z1880 37),(R Z2620 u49 49)⟩,⟨⟨(R u1 Z392 1),Z3763,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1184,Z2124,Z2799⟩,⟨⟨Z609,(R Z3910 u96 96),Z609,Z609⟩,Z1447,Z2276,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z774,Z4012,Z774,Z774⟩,Z1594,Z2406,Z3322⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R Z1075 u69 69),Z4118,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1913 37),(R u84 Z2677 84)⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,(R Z1232 u96 96),(R (R Z2168 u105 105) u122 122),Z2829⟩,⟨⟨Z664,Z3936,Z664,Z664⟩,Z1504,Z2332,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z823 1),Z4030,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1712,Z2446,Z3382⟩⟩,⟨⟨⟨Z289,Z3689,Z289,Z289⟩,⟨Z1108,Z4138,Z1108,Z1108⟩,(R u101 (R u71 Z1997 71) 101),(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨Z515,Z3862,Z515,Z515⟩,Z1331,Z2223,Z2865⟩,⟨⟨Z696,Z3954,Z696,Z696⟩,Z1520,Z2354,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z887 u20 20),Z4049,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1773,Z2475,Z3433⟩⟩,⟨⟨⟨Z334,Z3721,Z334,Z334⟩,⟨(R u7 Z1145 7),Z4157,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2054,Z2768⟩,⟨⟨Z576,Z3884,Z576,Z576⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u60 Z2240 60),Z2900⟩,⟨⟨(R u71 Z739 71),Z3973,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1555,Z2375,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z941 u20 20),(R Z4068 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,Z1842,Z2541,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4105,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u101 Z1891 101),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z404 1),Z3780,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1197,(R Z2138 u58 58),Z2803⟩,⟨⟨Z628,Z3920,Z628,Z628⟩,Z1471,(R u37 Z2285 37),(R u57 Z3010 57)⟩,⟨⟨Z785,Z4017,Z785,Z785⟩,(R Z1600 u96 96),Z2412,Z3327⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1083,Z4123,Z1083,Z1083⟩,(R u101 Z1934 101),Z2685⟩,⟨⟨Z478,Z3827,Z478,Z478⟩,(R u57 Z1248 57),Z2188,Z2837⟩,⟨⟨Z673,Z3941,Z673,Z673⟩,Z1508,Z2339,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z843 65),(R Z4035 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1728,Z2457,Z3388⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3699,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1117,Z4142,Z1117,Z1117⟩,Z2022,(R u113 (R u101 Z2745 101) 113)⟩,⟨⟨Z538,Z3868,Z538,Z538⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2227,(R Z2881 u64 64)⟩,⟨⟨Z701,Z3959,Z701,Z701⟩,Z1534,Z2361,Z3211⟩,⟨⟨Z895,Z4054,Z895,Z895⟩,Z1799,Z2483,Z3452⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3743,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1151,Z4163,Z1151,Z1151⟩,Z2058,Z2772⟩,⟨⟨Z583,Z3896,Z583,Z583⟩,(R (R Z1393 u89 89) u123 123),Z2251,Z2907⟩,⟨⟨(R u71 Z746 71),Z3978,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1560,Z2380,Z3292⟩,⟨⟨(R u84 Z950 84),(R Z4072 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1856,(R (R Z2563 u49 49) u58 58),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4109,Z1032,Z1032⟩,(R u101 Z1901 101),Z2650⟩,⟨⟨Z444,Z3786,Z444,Z444⟩,(R Z1205 u20 20),(R Z2143 u58 58),Z2807⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3924,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1496 u89 89) u125 125),(R u37 Z2294 37),(R u57 Z3014 57)⟩,⟨⟨Z797,Z4022,Z797,Z797⟩,(R u28 Z1611 28),Z2420,Z3336⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3658,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1091,Z4129,Z1091,Z1091⟩,(R u101 Z1939 101),(R Z2694 u124 124)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3833,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1254 57),Z2195,Z2850⟩,⟨⟨Z678,(R Z3945 u96 96),Z678,Z678⟩,Z1512,Z2343,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4040,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1734,Z2462,Z3405⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3708,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1125,Z4147,Z1125,Z1125⟩,Z2029,Z2757⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,(R u28 Z1342 28),(R u60 Z2231 60),Z2887⟩,⟨⟨(R u7 Z713 7),Z3964,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1544,Z2367,(R Z3232 u64 64)⟩,⟨⟨Z908,Z4058,Z908,Z908⟩,Z1818,Z2487,Z3470⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3753,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2784⟩,⟨⟨(R Z595 u92 92),Z3902,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1400 28),Z2258,Z2911⟩,⟨⟨Z754,Z4001,Z754,Z754⟩,Z1568,Z2385,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u84 Z997 84),(R Z4077 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1866,(R u113 Z2568 113),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z4114,Z1051,Z1051⟩,(R u37 Z1908 37),(R u60 Z2658 60)⟩,⟨⟨Z453,Z3801,Z453,Z453⟩,(R u84 Z1220 84),(R (R Z2164 u105 105) u122 122),Z2813⟩,⟨⟨Z656,Z3928,Z656,Z656⟩,Z1500,(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨⟨(R Z808 u96 96),Z4026,(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1630 u64 64),Z2434,Z3352⟩⟩,⟨⟨⟨Z264,Z3666,Z264,Z264⟩,⟨Z1097,Z4133,Z1097,Z1097⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2714 37)⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,(R u28 Z1300 28),(R Z2218 u105 105),Z2859⟩,⟨⟨Z687,Z3950,Z687,Z687⟩,Z1516,Z2347,Z3200⟩,⟨⟨Z882,Z4044,Z882,Z882⟩,(R (R Z1760 u66 66) u97 97),Z2467,Z3424⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3715,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z4152,Z1129,Z1129⟩,Z2035,Z2764⟩,⟨⟨(R u28 Z558 28),Z3880,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1349 28),Z2236,Z2894⟩,⟨⟨(R u7 Z723 7),Z3969,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1549 u96 96),Z2371,(R Z3236 u64 64)⟩,⟨⟨Z932,Z4063,Z932,Z932⟩,Z1824,(R u121 (R u113 Z2525 113) 121),Z3495⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3758,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1174 71),(R u57 Z2083 57),Z2793⟩,⟨⟨Z599,Z3906,Z599,Z599⟩,(R u60 (R u28 Z1407 28) 60),Z2267,(R u57 Z2924 57)⟩,⟨⟨Z768,Z4008,Z768,Z768⟩,Z1574,Z2392,Z3317⟩,⟨⟨(R u84 Z1006 84),Z4087,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z1870,Z2601,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4101,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u37 Z1885 37),(R u113 Z2633 113)⟩,⟨⟨(R u1 Z395 1),Z3775,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1186,Z2126,Z2800⟩,⟨⟨Z618,Z3915,Z618,Z618⟩,Z1468,(R u37 Z2278 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z777,Z4013,Z777,Z777⟩,Z1595,Z2408,Z3324⟩⟩,⟨⟨⟨Z154,Z3642,Z154,Z154⟩,⟨Z1076,Z4119,Z1076,Z1076⟩,Z1931,Z2679⟩,⟨⟨Z461,Z3824,Z461,Z461⟩,(R u57 Z1239 57),(R Z2169 u122 122),Z2830⟩,⟨⟨Z668,Z3937,Z668,Z668⟩,Z1505,Z2333,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z825 1),Z4032,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1723,Z2450,Z3384⟩⟩,⟨⟨⟨Z293,Z3690,Z293,Z293⟩,⟨Z1109,Z4139,Z1109,Z1109⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2736 101)⟩,⟨⟨Z525,Z3863,Z525,Z525⟩,(R (R Z1335 u89 89) u92 92),Z2224,Z2869⟩,⟨⟨Z697,Z3955,Z697,Z697⟩,Z1531,Z2356,(R Z3208 u125 125)⟩,⟨⟨(R u84 Z891 84),(R Z4050 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1787,Z2476,Z3439⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z4158,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2055,Z2769⟩,⟨⟨Z577,Z3885,Z577,Z577⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u60 Z2242 60),Z2901⟩,⟨⟨(R u71 Z740 71),Z3974,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1556,Z2376,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u84 Z945 84),(R Z4069 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1843,Z2557,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3610,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z4106,Z1023,Z1023⟩,(R u101 Z1892 101),Z2647⟩,⟨⟨Z410,Z3782,Z410,Z410⟩,Z1198,(R Z2140 u58 58),Z2804⟩,⟨⟨Z635,Z3921,Z635,Z635⟩,Z1472,(R u37 Z2287 37),(R u57 Z3011 57)⟩,⟨⟨Z788,Z4018,Z788,Z788⟩,(R Z1603 u96 96),Z2414,Z3328⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3652,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1087,Z4124,Z1087,Z1087⟩,(R u101 Z1936 101),(R u84 Z2686 84)⟩,⟨⟨Z479,Z3828,Z479,Z479⟩,(R u57 Z1250 57),Z2191,Z2839⟩,⟨⟨Z675,Z3942,Z675,Z675⟩,Z1509,Z2340,Z3158⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4036,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1729,(R Z2458 u64 64),Z3390⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3701,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z4143,Z1121,Z1121⟩,Z2025,Z2753⟩,⟨⟨(R Z541 u73 73),Z3873,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1339 u89 89) u122 122),Z2228,(R Z2884 u64 64)⟩,⟨⟨Z702,Z3961,Z702,Z702⟩,Z1535,Z2362,Z3225⟩,⟨⟨(R u84 Z901 84),Z4055,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1813 u97 97),Z2484,Z3454⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3745,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z4164,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2059,Z2780⟩,⟨⟨Z585,Z3897,Z585,Z585⟩,(R u28 Z1395 28),Z2253,Z2908⟩,⟨⟨(R u71 Z748 71),Z3979,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1562,Z2381,Z3293⟩,⟨⟨(R u84 Z952 84),(R Z4073 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1859,(R Z2564 u49 49),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4110,Z1034,Z1034⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u60 Z2652 60)⟩,⟨⟨Z447,Z3787,Z447,Z447⟩,(R u84 Z1209 84),Z2154,Z2808⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3925,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1497 u125 125),Z2299,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z799,Z4023,Z799,Z799⟩,(R u28 Z1612 28),Z2427,Z3337⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3661,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1092,Z4130,Z1092,Z1092⟩,(R u101 Z1940 101),Z2700⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3835,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1288,Z2203,Z2855⟩,⟨⟨Z681,Z3946,Z681,Z681⟩,Z1513,Z2344,(R Z3183 u58 58)⟩,⟨⟨Z864,Z4041,Z864,Z864⟩,Z1735,Z2463,Z3410⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3710,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,Z4148,Z1126,Z1126⟩,Z2031,Z2758⟩,⟨⟨(R u28 Z549 28),Z3877,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1343 28),(R u60 Z2233 60),Z2888⟩,⟨⟨(R u7 Z714 7),(R Z3965 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1545,Z2368,(R Z3233 u64 64)⟩,⟨⟨(R Z915 u66 66),Z4059,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1819,(R u121 (R u113 Z2516 113) 121),Z3477⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3754,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2788⟩,⟨⟨(R Z596 u92 92),Z3903,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u60 (R u28 Z1401 28) 60),Z2260,(R u57 Z2919 57)⟩,⟨⟨Z758,(R Z4002 u96 96),Z758,Z758⟩,Z1569,Z2386,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z4078 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1867,(R Z2593 u122 122),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z4115,Z1054,Z1054⟩,(R u37 Z1909 37),Z2659⟩,⟨⟨Z456,Z3805,Z456,Z456⟩,(R u84 Z1221 84),(R Z2165 u105 105),Z2815⟩,⟨⟨Z657,Z3930,Z657,Z657⟩,Z1501,(R (R Z2325 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨⟨Z811,Z4027,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3357⟩⟩,⟨⟨⟨Z267,Z3670,Z267,Z267⟩,⟨Z1100,Z4134,Z1100,Z1100⟩,(R u37 (R u7 Z1973 7) 37),(R u37 Z2716 37)⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,(R u28 Z1302 28),(R (R Z2219 u105 105) u123 123),Z2860⟩,⟨⟨Z688,Z3951,Z688,Z688⟩,Z1517,Z2348,Z3204⟩,⟨⟨Z883,Z4045,Z883,Z883⟩,(R (R Z1761 u66 66) u97 97),Z2470,Z3425⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3716,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z4153,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2048,Z2765⟩,⟨⟨Z568,Z3881,Z568,Z568⟩,Z1367,(R u60 Z2237 60),Z2895⟩,⟨⟨(R u7 Z725 7),Z3970,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1550 u96 96),Z2372,Z3247⟩,⟨⟨Z935,Z4064,Z935,Z935⟩,Z1825,(R u121 (R u113 Z2529 113) 121),Z3498⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3759,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1175 71),Z2086,Z2794⟩,⟨⟨Z600,Z3907,Z600,Z600⟩,(R u60 (R u28 Z1410 28) 60),(R Z2270 u124 124),(R u57 Z2925 57)⟩,⟨⟨Z771,Z4009,Z771,Z771⟩,Z1590,Z2394,Z3318⟩,⟨⟨(R u84 Z1008 84),Z4089,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u37 Z1873 37),(R Z2615 u49 49),Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
