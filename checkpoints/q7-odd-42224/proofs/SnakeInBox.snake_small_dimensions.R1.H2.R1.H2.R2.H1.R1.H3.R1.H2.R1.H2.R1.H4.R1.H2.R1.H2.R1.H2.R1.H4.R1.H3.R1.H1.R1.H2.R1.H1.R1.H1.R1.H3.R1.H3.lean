import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13892943916) (lf 286739) (lf 286739)) (lf 1324083581831888902) (lf 6241787981) (lf 8389615675)) (node (node (lf 1433759) (lf 14362001475) (lf 1433759) (lf 1433759)) (lf 4362477613) (lf 1108007568553853078) (lf 3211535)) (node (lf 118209782161559) (lf 101716973658265) (lf 140202699579551) (lf 3490135)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 8389500973) (lf 1867911))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 828759099802173604) (lf 909391) (lf 208915598884972)) (node (node (lf 1812127763) (lf 1867976) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14967070931) (lf 3178785)) (node (lf 88520954912905) (lf 12550774941) (lf 123709890896033) (lf 3441009)) (node (lf 87046200935750735069642768) (lf 17248559265) (lf 13503584176538449985582) (lf 10201194520))) (node (node (node (lf 92918464454789) (lf 15302311990) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064422562) (lf 14430150867) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 15302557780) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 120409073868947) (lf 1135012671294636188) (lf 125909316706469) (lf 3506557)) (node (lf 8265006124671624773776) (lf 125908377247941) (lf 2023669) (lf 10469629980))) (node (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (lf 7449468971) (lf 990909030104334484) (lf 141304291655872)) (node (node (lf 117108525670533) (lf 16913318012) (lf 117108525670533) (lf 117108525670533)) (lf 105015642841239) (lf 8265136760400524181660) (lf 3375425)) (node (lf 14832345229) (lf 106115691405495) (lf 1925227) (lf 12214255623)) (node (lf 99517145063587) (lf 114362699792520) (lf 16980549861) (lf 1695912)))) (node (node (node (node (lf 1335429) (lf 15302230060) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 100344827939109294114897932) (lf 17114833147)) (node (node (lf 3288473613) (lf 1867843) (lf 3288473613) (lf 3288473613)) (lf 106114751783085) (lf 794711) (lf 3178773)) (node (lf 7895918115861830975622) (lf 11585104751532957909034) (lf 1843297) (lf 3277151)) (node (lf 14966841503) (lf 1441187619047604256) (lf 130307900350637) (lf 16912539772))) (node (node (node (lf 11074183301) (lf 15436513332) (lf 11074183301) (lf 11074183301)) (lf 828759099802157192) (lf 1958095) (lf 16980599021)) (node (node (lf 14161191059) (lf 14227767375) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 16846119067) (lf 3227941)) (node (lf 828750302635278484) (lf 12953493661) (lf 1153045214564941984) (lf 3359091)) (node (lf 123705863954585) (lf 811075) (lf 140203773452463) (lf 123155503644696))) (node (node (node (lf 110512261111941) (lf 105565599039546) (lf 110512261111941) (lf 110512261111941)) (lf 11068532859376786292748) (lf 14430134419) (lf 140203773386943)) (node (node (lf 83418980732527781374738436) (lf 123159664394326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416622741) (lf 139103053766869) (lf 3522869)) (node (lf 1286173) (lf 35738356244511) (lf 1062975421309026468) (lf 3408255)) (node (lf 2886000675) (lf 8412670172895966150788) (lf 2007219) (lf 123155772080156))) (node (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 1098999269653250196) (lf 3227907)) (node (lf 7822230220957683957892) (lf 9076653869361651925142) (lf 9298167940976408625308) (lf 3506497)) (node (lf 2214846487) (lf 106115691372719) (lf 15906726115) (lf 1597575)) (node (lf 99517413531813) (lf 745551) (lf 16443547829) (lf 1867944)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 14832738501) (lf 17114816747)) (node (node (lf 11879456905) (lf 16912449603) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 794649) (lf 3293463)) (node (lf 18143619768341) (lf 9224227823600260169882) (lf 12986944728738600452128) (lf 3490145)) (node (lf 35736342749209) (lf 175926222913568) (lf 130307497500845) (lf 94568200896536))) (node (node (node (lf 188423) (lf 105565330604086) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 12396644407632502292496) (lf 16980549853)) (node (node (lf 12013756563) (lf 1867855) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 68725718605909) (lf 3195179)) (node (lf 1269787) (lf 16980123805) (lf 1859683) (lf 3449251)) (node (lf 123705863938201) (lf 1859779) (lf 909393) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 13893058618) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 6241820755) (lf 9445881521099197104318)) (node (node (lf 117108525670547) (lf 139652339056726) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 123709890928797) (lf 3473719)) (node (lf 10478164982626875818004) (lf 69823350956087) (lf 131407143526599) (lf 10200743943)) (node (lf 12013854883) (lf 8486466157489704943750) (lf 2023603) (lf 12080971828))) (node (node (node (lf 647199) (lf 15436611648) (lf 647199) (lf 647199)) (lf 12819226791) (lf 12617996332616565440534) (lf 3318163)) (node (lf 47832447049751) (lf 106115288719541) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 6375596059) (lf 140200686117023) (lf 16846282987) (lf 1695879)) (node (lf 125906229469349) (lf 1679555) (lf 17114783927) (lf 98967589650476)))) (node (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (lf 92919941079177) (lf 14832738445) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 1695944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 6376087579) (lf 3244315)) (node (lf 10330320810210796666888) (lf 16980123835) (lf 141302345490641) (lf 3244399)) (node (lf 53330676293661) (lf 106115691389105) (lf 1135037413930401964) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 123709085524113) (lf 1720444884832075870)) (node (node (lf 29139004465171) (lf 17046683727) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3440941)) (node (lf 10404368998033204142098) (lf 16979959965) (lf 15369789603) (lf 3391869)) (node (lf 123705863905425) (lf 112713432342661) (lf 1007699) (lf 100066027552796))) (node (node (node (lf 24740957888517) (lf 15302344762) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 117112149942421) (lf 141304359002305)) (node (node (lf 117108525703317) (lf 139653010145376) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973036613654) (lf 139103053717709) (lf 3440955)) (node (lf 14832345243) (lf 69823216705583) (lf 1071983720075411622) (lf 1376391)) (node (lf 29140078338083) (lf 114362699792580) (lf 1859795) (lf 1376323))) (node (node (node (lf 1302673) (lf 1638595) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 1108007568553951430) (lf 3514795)) (node (lf 100615582834835) (lf 106115288719513) (lf 123710025162911) (lf 3490125)) (node (lf 10805829783) (lf 140200551866543) (lf 1941613) (lf 14362402902)) (node (lf 125906229436549) (lf 1794243) (lf 2056315) (lf 11543273516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116559775957036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 5167947789) (lf 8523833451)) (node (node (lf 927837191354318982) (lf 14362894422) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 9076798001593970114710) (lf 3244303)) (node (lf 118209782145171) (lf 106115288604825) (lf 8265145767599913156766) (lf 3342681)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 7315497005) (lf 1884167))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 1712335) (lf 208915598884956)) (node (node (lf 10134659219) (lf 1884360) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 16846151899) (lf 3244321)) (node (lf 101715094446217) (lf 16980074669) (lf 141302345474209) (lf 3457393)) (node (lf 88521357631641) (lf 9445602264933327044768) (lf 140203773485287) (lf 13892780056))) (node (node (node (lf 110510650499205) (lf 15436529718) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 14698586323) (lf 141304358887615)) (node (node (lf 29139004465157) (lf 15436775508) (lf 29139004465157) (lf 29139004465157)) (lf 1387137825643986964) (lf 123709890978005) (lf 3424565)) (node (lf 837756402579759250) (lf 1564735) (lf 130307497435301) (lf 3539325)) (node (lf 1335331) (lf 125908377182341) (lf 2056437) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 13423345728) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 1098999269653364884) (lf 141304157438144)) (node (node (lf 117110136348821) (lf 17047535742) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 9298167940976811344028) (lf 3408193)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 7315742763) (lf 12214919222)) (node (lf 125905424130211) (lf 114362699776136) (lf 16980549845) (lf 14228455508)))) (node (node (node (node (lf 1597573) (lf 15436447788) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 14027432133) (lf 16980599019)) (node (node (lf 3288604689) (lf 1867971) (lf 3288604689) (lf 3288604689)) (lf 106114751783081) (lf 712729) (lf 3227925)) (node (lf 7896026205551489900678) (lf 11585104751532957909018) (lf 6510338141) (lf 3293535)) (node (lf 8191210140627843104918) (lf 175926223028272) (lf 139104127639725) (lf 17046757502))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1712209) (lf 141304224653533)) (node (node (lf 10403111059) (lf 14228774996) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 9224371956933029675162) (lf 3211559)) (node (lf 828746454143238280) (lf 16980123829) (lf 9445746397716005126304) (lf 3424627)) (node (lf 123708011454623) (lf 1614019) (lf 1076488969238724782) (lf 15302066200))) (node (node (node (lf 92919001391241) (lf 13087752250) (lf 92919001391241) (lf 92919001391241)) (lf 11068532859376786243596) (lf 14698569875) (lf 9445881521099734106334)) (node (node (lf 86321931657363) (lf 15302574166) (lf 86321931657363) (lf 86321931657363)) (lf 12148056213) (lf 121510733455517) (lf 3359031)) (node (lf 51129505521691) (lf 69823350956091) (lf 1099004218327990436) (lf 3441023)) (node (lf 11208532131) (lf 127008023060679) (lf 2056439) (lf 15302098972))) (node (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 1761367) (lf 3252619)) (node (lf 1237015) (lf 9076626847213796245654) (lf 1826911) (lf 3522881)) (node (lf 4228128799) (lf 106115691372703) (lf 16846266603) (lf 1638407)) (node (lf 95119098552453) (lf 876623) (lf 16443416757) (lf 1884328)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 15906480325) (lf 17114816731)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 1549291054145634328) (lf 3408153)) (node (lf 1677910037) (lf 12953542837) (lf 123710025212113) (lf 3514795)) (node (lf 53330676293663) (lf 12953575609) (lf 139104127393965) (lf 98966247473176))) (node (node (node (lf 319495) (lf 12214362166) (lf 319495) (lf 319495)) (lf 10994736881380318601250) (lf 123709085556937) (lf 16980484317)) (node (node (lf 7748434236364146507923) (lf 1867983) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 68725718605853) (lf 3244331)) (node (lf 32437673631771) (lf 12148121757) (lf 1594332548849745954) (lf 3187075)) (node (lf 123705863938193) (lf 1613893) (lf 909361) (lf 11275567132))) (node (node (node (lf 6198790635083801870468) (lf 116560715481146) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 5704933397) (lf 9445881518900173848766)) (node (node (lf 117110136283283) (lf 15302656096) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036711974) (lf 139103322218701) (lf 3522871)) (node (lf 10478164982626875768844) (lf 69823350956079) (lf 131407143297191) (lf 10201653272)) (node (lf 12013887651) (lf 114912455614661) (lf 2056419) (lf 12215189558))) (node (node (node (lf 647215) (lf 138551351017536) (lf 647215) (lf 647215)) (lf 16040452263) (lf 122609976631495) (lf 3326211)) (node (lf 84023517438318590189256710) (lf 101717107974313) (lf 123710025195735) (lf 3260747)) (node (lf 6375596055) (lf 105015911309487) (lf 16040943787) (lf 14227767303)) (node (lf 125905424130181) (lf 1794253) (lf 16577781975) (lf 100067101294636)))) (node (node (node (node (lf 2483200005) (lf 13423247412) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 663631) (lf 9372081034554964132026)) (node (node (lf 1204243) (lf 14228717652) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 14967087323) (lf 3293467)) (node (lf 88520954929301) (lf 12550840493) (lf 123710025113761) (lf 3285391)) (node (lf 35736342700049) (lf 141300197744825) (lf 1957999) (lf 10201096216))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 1008921229322191048) (lf 1720444884832075838)) (node (node (lf 46732801122323) (lf 17047347326) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 68725718556749) (lf 3457325)) (node (lf 102815008792731) (lf 864793395117523100) (lf 15772475619) (lf 3416479)) (node (lf 123708011454617) (lf 125908377215173) (lf 1007667) (lf 105563585773596))) (node (node (node (lf 42334217805837) (lf 15436562490) (lf 42334217805837) (lf 42334217805837)) (lf 4228259887) (lf 121510330671253) (lf 141304358772929)) (node (node (lf 99516071190661) (lf 1884388) (lf 99516071190661) (lf 99516071190661)) (lf 105015777091735) (lf 121510330736797) (lf 3522875)) (node (lf 10805813397) (lf 69823216705567) (lf 1108012517094375590) (lf 11543085063)) (node (lf 29140078338053) (lf 936859236700815496) (lf 1859763) (lf 1597608))) (node (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 3288719405) (lf 999917328870719638) (lf 3547567)) (node (lf 118207768879251) (lf 101717107875993) (lf 140202833862815) (lf 3244369)) (node (lf 12819112095) (lf 140200551866527) (lf 8389501035) (lf 15033171975)) (node (lf 6641602578041397330052) (lf 1925315) (lf 8523849851) (lf 13087637548))))) (node (node (node (node (node (lf 1106053) (lf 117659287601196) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 7315628109) (lf 8523833435)) (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (lf 4362477585) (lf 712789) (lf 3260687)) (node (lf 118209782210711) (lf 864792845495992472) (lf 9371954918371161129118) (lf 3277149)) (node (lf 12819095703) (lf 1581121) (lf 68726792233005) (lf 1884295))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 828755251310133384) (lf 1695943) (lf 208915598770268)) (node (node (lf 10403094675) (lf 16913072252) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 14967070875) (lf 3277089)) (node (lf 6789122479188201341064) (lf 16980074653) (lf 1153045214564942032) (lf 3482023)) (node (lf 123705863954589) (lf 565315) (lf 131407411994799) (lf 116558433779736))) (node (node (node (lf 92919001325701) (lf 138550679928886) (lf 92919001325701) (lf 92919001325701)) (lf 59926672416811) (lf 14295916691) (lf 141304358756543)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 169328347742228) (lf 139103322218715) (lf 3473717)) (node (lf 981871590655615122) (lf 35738356244535) (lf 1099008066820260036) (lf 3359103)) (node (lf 2617548835) (lf 7822338331541218279556) (lf 2007267) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 12885549120) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1098995421161226388) (lf 3162371)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 7010591510958326464662) (lf 9298167940976811278492) (lf 3440961)) (node (lf 1302559) (lf 106115691405471) (lf 7449960491) (lf 12483354682)) (node (lf 125905692565667) (lf 647245) (lf 16980549813) (lf 14362673238)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 14832771277) (lf 16980599003)) (node (node (lf 5436088337) (lf 1884227) (lf 5436088337) (lf 5436088337)) (lf 106114751766697) (lf 794709) (lf 3211543)) (node (lf 7896026205551422750854) (lf 12819325107) (lf 6510338081) (lf 3318163)) (node (lf 1318945) (lf 175926223028256) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 6510223437) (lf 17249050861)) (node (node (lf 12013723795) (lf 14362001487) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 1810525) (lf 3227943)) (node (lf 828750302635278472) (lf 12953428125) (lf 1153045214564843680) (lf 3539315)) (node (lf 88521223381137) (lf 1630403) (lf 1144045712696787118) (lf 15436283928))) (node (node (node (lf 110511187435657) (lf 13423296570) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 8043744303020015894674) (lf 9445881521099734106302)) (node (node (lf 99516071190675) (lf 15436791894) (lf 99516071190675) (lf 99516071190675)) (lf 16443154581) (lf 123709890928845) (lf 3408183)) (node (lf 51129237069845) (lf 35738356211759) (lf 9003074083391570215076) (lf 3506559)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 2023651) (lf 15436316700))) (node (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (lf 12819226795) (lf 6376054867) (lf 3285391)) (node (lf 47832447000599) (lf 9076653869361651826838) (lf 69825498701911) (lf 3547567)) (node (lf 6375612447) (lf 140200686117047) (lf 15906726059) (lf 1638535)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 17114783975) (lf 16912810108)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (lf 8486322024707362447494) (lf 13758931085) (lf 17114816699)) (node (node (lf 11879587985) (lf 17047249022) (lf 11879587985) (lf 11879587985)) (lf 797232803100295312) (lf 1794139) (lf 3522841)) (node (lf 2214797335) (lf 12953542829) (lf 141302345490653) (lf 3309923)) (node (lf 35736342732825) (lf 12953575601) (lf 1135037413930598604) (lf 100065759117336))) (node (node (node (lf 1122439) (lf 13087719478) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 114912724066449) (lf 9445872513900345131228)) (node (node (lf 1220629) (lf 1884239) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 68725987057749) (lf 3309867)) (node (lf 32437539397651) (lf 16980025517) (lf 15504023779) (lf 3219847)) (node (lf 123708011454621) (lf 117111747322053) (lf 892977) (lf 94568469331996))) (node (node (node (lf 7379382255801213173892) (lf 117660227125306) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707655931444491223180) (lf 6241820693) (lf 9408965512754617893054)) (node (node (lf 86321931657349) (lf 15436873824) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036711958) (lf 123709890863261) (lf 3359035)) (node (lf 10805813403) (lf 69823350956063) (lf 1108016365720846534) (lf 10470088732)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 2056403) (lf 12483625018))) (node (node (node (lf 9961593105864873607174) (lf 139650862661696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 122609976631447) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 101717107974297) (lf 140202833862875) (lf 3293515)) (node (lf 6375858207) (lf 105015911309471) (lf 16846250155) (lf 14228185172)) (node (lf 125906229502117) (lf 1925325) (lf 16577781943) (lf 102266124582956)))) (node (node (node (node (lf 4630814725) (lf 12080242740) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 647239) (lf 2072701)) (node (node (lf 1543675923) (lf 14362935382) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 14832853203) (lf 3326235)) (node (lf 101715094462613) (lf 12550840477) (lf 141302345490593) (lf 3309935)) (node (lf 53330676293657) (lf 12953526433) (lf 8523735147) (lf 13087473688))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 941365585509941392) (lf 1720444884831944766)) (node (node (lf 29139004497941) (lf 117661971955796) (lf 29139004497941) (lf 29139004497941)) (lf 169328347856932) (lf 68725718556701) (lf 3522861)) (node (lf 102814874558611) (lf 1135012671697289372) (lf 15504007331) (lf 3441021)) (node (lf 123708011454609) (lf 117111478853765) (lf 679987) (lf 13087506460))) (node (node (node (lf 9887797112474236461060) (lf 138550948364346) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3154468903) (lf 134705007206549) (lf 141304224555201)) (node (node (lf 117108257235077) (lf 16913301628) (lf 117108257235077) (lf 117108257235077)) (lf 101717107859607) (lf 139103053717661) (lf 3277119)) (node (lf 14832378013) (lf 69823216672815) (lf 1108016365720617126) (lf 11543830572)) (node (lf 1315075282931302404) (lf 936859236700815496) (lf 1728691) (lf 1638568))) (node (node (node (lf 1302663) (lf 14227767363) (lf 1302663) (lf 1302663)) (lf 4362477615) (lf 1108007568553951382) (lf 3244301)) (node (lf 100615985504407) (lf 106115288703145) (lf 140202699612375) (lf 3424597)) (node (lf 14966595743) (lf 140200551833775) (lf 68726792478765) (lf 15033491552)) (node (lf 8412526040113556504708) (lf 1925339) (lf 8389615723) (lf 13423181868))))) (node (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 6241755149) (lf 8523833403)) (node (node (lf 2214731789) (lf 15033983072) (lf 2214731789) (lf 2214731789)) (lf 97318524526761) (lf 5839167513) (lf 3326223)) (node (lf 6715326495144419672198) (lf 1531963) (lf 9371950412022486253726) (lf 3211615)) (node (lf 14966579351) (lf 35738356162593) (lf 139104127639781) (lf 16912449543))) (node (node (node (lf 13221601413) (lf 15302295604) (lf 13221601413) (lf 13221601413)) (lf 828759099802173576) (lf 1827023) (lf 139105067180253)) (node (node (lf 12013707411) (lf 17047289982) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 14698569883) (lf 3178789)) (node (lf 720660063086346376) (lf 12953493677) (lf 1013431976714698912) (lf 3539313)) (node (lf 106113677910169) (lf 680003) (lf 140203773485231) (lf 117657945423896))) (node (node (node (lf 110511187370117) (lf 139650191573046) (lf 110511187370117) (lf 110511187370117)) (lf 11068532859376786292772) (lf 14698602707) (lf 140204310257855)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 12148170901) (lf 123709890977949) (lf 3506485)) (node (lf 981886983952621714) (lf 35738356244527) (lf 1099008066820260004) (lf 3383707)) (node (lf 2885984291) (lf 8412634141899923931268) (lf 2007251) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 13893107776) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 9003002017000365523092) (lf 3195139)) (node (lf 6641530511650192507012) (lf 9076653869361651925158) (lf 9298154428528259072156) (lf 3473729)) (node (lf 2214846491) (lf 140200686117051) (lf 16040960235) (lf 12886007872)) (node (lf 125906229436579) (lf 876621) (lf 16443547861) (lf 15033761888)))) (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 15906513101) (lf 16980598971)) (node (node (lf 10805715081) (lf 1884355) (lf 10805715081) (lf 10805715081)) (lf 97318390276241) (lf 696345) (lf 3277079)) (node (lf 1253401) (lf 12819325099) (lf 6510321697) (lf 3342687)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 139104127590573) (lf 11275534360))) (node (node (node (lf 7231862348606289805445) (lf 102266795671606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831877675) (lf 5436448785) (lf 16980549869)) (node (node (lf 14161207443) (lf 15033172047) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 68725987057755) (lf 3309863)) (node (lf 828750302635262088) (lf 16980123821) (lf 1153045214430625952) (lf 3252619)) (node (lf 106113677893785) (lf 1728707) (lf 909421) (lf 138548666662936))) (node (node (node (lf 110512261177481) (lf 12482895930) (lf 110512261177481) (lf 110512261177481)) (lf 11611234469) (lf 1744981) (lf 9445881521099733975230)) (node (node (lf 117108257235091) (lf 138552827412566) (lf 117108257235091) (lf 117108257235091)) (lf 9002839869819446395028) (lf 139103322218709) (lf 3424567)) (node (lf 18143888187405) (lf 35738356211743) (lf 1099008066820014244) (lf 3539327)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 2023635) (lf 11544100908))) (node (node (node (lf 647185) (lf 15302393920) (lf 647185) (lf 647185)) (lf 16040452267) (lf 6376054807) (lf 3293443)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 69825498701855) (lf 3195211)) (node (lf 2080595991) (lf 140200686117039) (lf 16040943843) (lf 1105999)) (node (lf 99517145063557) (lf 1695949) (lf 17114783959) (lf 17047027838)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 15906611405) (lf 16846250171)) (node (node (lf 14027071633) (lf 1638479) (lf 14027071633) (lf 14027071633)) (lf 864788446912544912) (lf 6241869851) (lf 3195163)) (node (lf 2214797333) (lf 12953542813) (lf 123710025212065) (lf 3342691)) (node (lf 35736342732817) (lf 12953575585) (lf 1067481769849749676) (lf 102264782405656))) (node (node (node (lf 1237127) (lf 13423263798) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 123709085556881) (lf 2089087)) (node (node (lf 29138736029715) (lf 16912449615) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 68725987057741) (lf 3391789)) (node (lf 50031738724379) (lf 16980025501) (lf 15772459235) (lf 3375485)) (node (lf 106113677861009) (lf 125907840344261) (lf 1657385143260282928) (lf 98966515908636))) (node (node (node (lf 7379454313395251101828) (lf 123157785346106) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 12544200348022960848916) (lf 141304359002337)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 139103322218653) (lf 3391803)) (node (lf 10537361557) (lf 69823216705591) (lf 1108016365720846502) (lf 1376263)) (node (lf 1351717) (lf 114912455598217) (lf 2056371) (lf 12886278208))) (node (node (node (lf 1187975) (lf 1638467) (lf 1187975) (lf 1187975)) (lf 1450033) (lf 122609976533143) (lf 3449251)) (node (lf 87421443301523) (lf 106115288719529) (lf 140202833862871) (lf 3342667)) (node (lf 10805829787) (lf 140200551866551) (lf 9224444023324234498218) (lf 14362001415)) (node (lf 125905692565637) (lf 1794255) (lf 16577650871) (lf 105564659515436)))) (node (node (node (node (lf 10000343173) (lf 13893009460) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 778319) (lf 1711436586065690716)) (node (node (lf 1812111379) (lf 15034024032) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 16846135515) (lf 3522845)) (node (lf 88520954929289) (lf 16980074677) (lf 141302345474257) (lf 3408241)) (node (lf 53330676293649) (lf 12953460897) (lf 8523735087) (lf 13423018008))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430763) (lf 1008921229322190992) (lf 1720444884026638398)) (node (node (lf 29138736029701) (lf 123159530176596) (lf 29138736029701) (lf 29138736029701)) (lf 169328347856916) (lf 68725718491165) (lf 3375413)) (node (lf 120409073885339) (lf 1135009372759752860) (lf 15772442787) (lf 3473789)) (node (lf 7084274890716363292816) (lf 125907571875973) (lf 1666398938913718322) (lf 13423050780))) (node (node (node (lf 86321394720901) (lf 139650460008506) (lf 86321394720901) (lf 86321394720901)) (lf 4228243499) (lf 1098999269653364932) (lf 141304291885248)) (node (node (lf 117110136316053) (lf 17047519358) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841255) (lf 9298167940976811344076) (lf 3350935)) (node (lf 14832345237) (lf 96111964126363120197550110) (lf 9076870067985174806694) (lf 12080701492)) (node (lf 95119098552483) (lf 110514207752328) (lf 9224480056518695862450) (lf 1376335))) (node (node (node (lf 1433735) (lf 14228676692) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 1108003719927611542) (lf 3162383)) (node (lf 118208171548823) (lf 106115288703129) (lf 140202699612319) (lf 3490133)) (node (lf 10671579287) (lf 140200551833759) (lf 8389501005) (lf 1867783)) (node (lf 1368103) (lf 1053962173398220994) (lf 8389615707) (lf 11543371820))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c1734a6380a206bc09789cf01aa032c00b4a6180a20f7a1c4c34505460e244898a5a94bf0f2c3e585550a760ffa52ec29b0579253e102894e94b703b416a469585220a24041467b8cf61a5252cc68100e9295e1a183a294ab08341734a5382060baa378c6f107d929460ca838c949f040423f41478156051a526c2810721292e08082e89493040417d82e893af0edc2a248bb8c12225445d89d71492163446f4a498c12237c30488951176275c52483b7114d29262e985c30a89291e2c685468e0b081417346f38e0a19b61f6866d0de529162ea85c3076a117a0a3c17f028d24262f085d30a6e242431a4a43877e152a520c535143128fe50881f3044a151c2a5841300460f12492c1a9124928f608082eb025204b400f893c9477040417549f18a6a27c251cc2810b0228da4eac60106ae27543104a378c020d1451ac6211467246c1c54a31806200cc16b4a2f8bea17dc4618a2d890a233248ac29b122928ae0ce89490c41288e2648a22945306dc14983030745289e0f982248d13000c06486650e661a22512c3c108bd288e22184668f871f0c3df4a118bce07cc1e1854a8f8728443e149898bc2182429a85a30b0e155c32685770a8e081c105836703da08ea3e1c7c90f9a26243e187c68f9713cc22384788f8717cc1e587c30f7a1d543e587b30a6a156c103820b14461f14247878d00a20f841ef8439077e020c00b84f9089211e2511c441125e179c1dd845f0a260f624c4c7cd0f7a1d5424584850f1a1f143e587b30a6a179c1dd898903e6152a510c0fd0105287e1a8838a925b24b436a4a1d9242281a50dc44308bd28660f18546942f14dc2a24a15841a156a508c7bf0f9a123424884890f8a1e3450887c6942703742324a1188821ef43aa83cb0be626a407d8a0f002e14f42ad82070f65283e02383bd07bd11de23b83da941b04041e5847e94170a7415e4a098e6a199a503c5fb0c412816490862094071cc439e49a3879626a42ec855a8dff181c18446fd8b7618f2363c1af036221b233cc7310df919de36186c70cee19e439e86ff134528061ab82d493ff00dc07c80fd002e020c10281df050e087a4fec9a90fd527ee2dd862293f30eec2a249f78bc21eaa241c3cb090527d629c85468ddf1bbc1f649f385460d1418549f1879617cc2ad49ef83e20b3a4f6c5f105d127ae1bc837b010527a632b89e789ee17bc327493d856224f24f2c0d913c713742f189e18882118a1b2c1b1024d0d8e1b1836493bf13b431e415782ae0c424eec37705d1276e2ec846293b310cc29749d78c1618341ff49d58c7a274e4a2873693a30dbc1b88082939f089c0e58228939b0d8417449cb8412020a4e4c1b10259271e0f18224938b14d42a249c38b1e151a4e0c39112f20b124dfc3bb0a6a152a4dec58f0f5526ee292852f02fa06fa4dcc5f106fe0ba24dbc413082218d24dac20d044926ce3048634936317b432749af93160f7c1f083b7087d26b62fb847c9357185418849a9879617cc23f49898776179c4c481e3002e269e067844508c926262f38988934b180431149a388ae16e4311473f84961cfc31049a1840e21c24cfc5e70776152a4cec20505620baa160c29b0581266e1b685f10c99266600b899787560eb41ef436586ca020a4c7c209131e0da44cac5d105d9264e10282b105c9099e133899182f6020a4c7c36905c926361458209044d262e211842507c11a7e33d869e8e7f1cfc35dc7250d7526261dd89690a95261e145808283fb08a411381cb03f91a4622184628ce319c434843c987c20f7c20583c892d3179c2ec853912d211924c2c3cb07c1260e2f7847c9303179c2a3497f8796156a4bec68d0e6a1a5a35bc73b0d6d1ae636187310d7125ee0f6822292f323ec3714977819e04aa4bac7350d6125ce0f4880892e30c04181881492df0eec1ef487f90fe005a4b6c81b03e222824b5c7751156020a4b4c0cf002d259e4258765002d259643781bb11a5258e0dd812c92c31f5c0dd87e692bf037c095495d85fe0c043eb495b860207c411249598e8a18ea4abc183028925561ab863c92a701d41f686810e6a1bba4a8c3fd09c9253e17382eb030a04224a6c4d108c5252e26784629293246c1c8491586a224541c547118e261c424a3c44108fd24de49b87448da719ec36949458e8e1d124a1c5350aad25060bf80ab020d24fe2758638927b0acc00b493b888211f23a5c74b0d9f1cc43674939854e0834173855b0aba14ec13a85ac926f1d1c370493589aa131c1ff493389162272498c67b0d9124be22084788d831b0439d8692925b1d1c39b492b819e11142314929897a188a493c1d7045124960dc80828d0f1ca42df467580ea19d4343492380961e7a10bc1cf042d09161848621048a0e2a490c8ff0e79247e14e82be923b0e3448dc6e312331cec39c49178896177a48ac2d312271b84488c7470d95243e00180750cce1cd4340466b800619a63358668921b0a6c15f46eb8cf61baa485c36d06ee0cea484c4c509a60ffa483c07900f60e02482c00307da19a439786f09207133c31a490187fa139a47fc6770d8523f6300862091f71cec36048f98c22184c1ff48f78366069404143fb87f6005a47ac89f11e7122444e48f1891212443d348ef917a122445f48ed8912227445e88eb8776117a474c83d091220fa473c2810715) (q (ReplayFast.packedGroup 6 0x12142408aae956b18740ba82bb060601440978963014603a4559c1eb0451120639b87470d961d143f287d50fde1fac3f48601140203ac36e447b88f6173c24043638c3a113c1f789d106c62abc3a186ed0d921f0c06282bf123e0a6c4174aaf895a269442f8aa18bf6188a52fc5f314bd0fde2f983cb09010fbe1f783f709cd0e6e0ba8439009a0264550806300c2126c296839b12c604bc05180e88e371c6c5574ab185261f3a557c161091a201a38dc61d089e2a7c19684e28d0b1c6c3424aad891a123c3d444e9891a13a2276c85710be13b442a4aa7891e1ec43ca8aa38bf60a6c5474aa18132106403184e6953f24f43eb4a2981f611f22a4c1ed0a6a152249ec76710ce21842468485091e21b4435879900a224f443842c390f21db44e7822903ae0b0c4504a038822105c2a442c383e60b0c00b80b50e71272e17482e701fa272a39cc0f9024915862fd8a0286bb0d8419f4175835e06ec271416182c2123c25681751146160431287430dda1b2439b87470d96121424688a710c61e7c3b688790ed621dc44e889f03761f741818521106e0a6c52e82bf03b6076405a80bb000604a433380eb0e6a0b5416b86ab06ba0802290c5f30a41137e1a1859b0c7505d624281750c3a113c2b0848d119217cc1e5873909be26be24e849b08f1261610689f10f55158624688d482eb0584247856102ea21c424781610ac205d43eb80510ece219c430893d127f1214435493d8be60f2c3e5873907c2297c1ff85130872169455384808ac312b42c086250e6e1d1c3a286cb0f3a1ec43d185fb0f1e12143d387ad0be60f2c49e873901d6158452f493d8f461e742f983cb0f961ce452f83ff0ade156c0ff820d14e21e5239cc411081a0f6236ec5f3079614d42aa856189020d7e2cd893e82eb113c0ba84850376090c30e82bb0fca0144181812f025a028c1af890101d200ac01483e3081a16642a788ca86bf01440dd830304f7057c09741758ac20d7c13d81748ac31f84028898a86bf00dc01a896306061d6213dc7db00a2265a0bac1bb095a160431287430dda1b2439c873b0e3e1cdc3a3874502c20aec2b08051060604bc05a890d060601444b18101037604bc2c0861d108e1d8441c85fb127a18e431d817504f616dc421842b130909ee121828304f601d40af8685067e1c6c18386dd06bd24f62cd88430be60f2c52f841107bd24d61b58369010515860dd84ad0b0218943a186ed0d9215843e985f705f204040968129008e02d449e891f05d20d843ea4561895a160431287430dda1b2439b87470e521b2c14d8a3114ba0afc0ed81d90fde1f6422980c50176000c2fd89350ce616fc2b086df0e2e14ca0b0c48f135e14240b08a290fc21e3c3ed875912c212143ee87e511f3196c2f784f70a5a103421c88f915452a6624288ca926b1f6c49a87b2947b0eac1d683d8945305843eb4517891e1e3a0b0c9af091e090c30e82bb02c217c451e8a290f3a1e643a987a306da0bdc28b8a990c9d145e28b84fb0746261e149898694530bec55081bb06da28a41d1828b1552144c54f4aa98be2194432784290bae15c4173820d0b552a961be837f01052a863b3886710c20bec2f8824310de21c44318535041a298c0288a910aae089c4928649052e2a6e21c852c947b196c51e8798952f04040964a3d85f61d9c43388610be221bc4388535041a298c32185568a43083451e4161935e123c0b0865b0a3e2a6c3cc416182c210344d785130a42108c2478243089e187415d8485154a2aa44358779113a0c0c0288439025e2a5c4e8828b02be2a82554c40d0a2614842118243095a187415d85ef155221843b3883110c623e42c0829b00a210e4327864b0c4a09d43a180830dda03fc3648127155702d415f4aa98a420c0c554804b145204bc1b3815f067d2aa6181840d0a42108c54b843d051601444b18037154f03fc0414aa588461e743cc87530f3e1e9c47c84390bde2a8e4e8864e82c326bc24784ad02c21e643ca8581053618943a184850dda1e9c36484f7057e14b406281b50f8505864d78243153606ec0b0829305162a72550c651067e240430a89b1936216aa54fc52d084e13ec0418037006a04b254ec4850a5a109c27b84fb0ef2020a54dc48510c621ac43880511309058630e82bb03760c0c1d18367067e05843298a97084e14b2329c04b0131194632985cb0ca12a6630a88f909aa0cfa54bc30307460d9c1b78371067e020c0af8a9692030fd44804a97806e00d40924a9586ce0e8a4d7c48d135d153e2a785c50a912a4e02882249523082c2d48556935f123c43689af0f5113a624288c889c713a41f984e294c7083429a82e705da156c49e8101079a289e0248a26935f1df4443844f0c3a121444f88c911aa0f2c3f388d3060601441f089af081a0a4c53184e8951f280c15f4a8d81d611f2501c6c31406188a545c573047908d611a81d49513013c1134a158b82171450a4a878bf618f2542c20d150701441134a818b8217142aa4a7f8bda14f42ef498f85ee263a53ec47f0902111c2824a7b8c0229e625c862294d729ac23e46f78dee0fb253bc44108c91b0615f86c1023129d652d8a7392260e32538c29b05ad29be2e7845e94db13242554a6b8bba0ba2534c4d108c1264617582e904e22642533c5eb059e11a62ee846488c311842e3846894cb) (ReplayFast.packedGroup 6 0x19bc00146738ce6000a3a3c2f312711d1617d89ca8e67002c51f47298bda262238bc3b112d10f264cb83c88db7123447646d587622422365c5f313451b262f68a908d8f110c53646c385462802358c2f713191a9e028895a840300cc1004533875214ca2d0c4210b4113c620f84f08863106c21840f5806203d2079c03101e510661bb84188d33179c4df46858bc6288a1e2c3ab0789015e01a805680a700d40294055806a015221ec423087910fe211843e8877108c21d4109806e0422086c0370219041e01b8106821700dc085421784d6085a10ac039042916ae21485aa842700e410944e989d223ba282c4270a0911361d7844c878f0eac1e345ad885216b2283c4270a0d140e213850287a30eb41e843cd875a0f321e7c3ad079d14861378a8a858700dc4a0406780ce00942908685058519fe21c80828587123424287c3097a2ae4161885110ae215434b885f0bf60e6414c829b105e17dc17c810105d204b433f804b12691a5e32d868789ee14a2342c31500cd1a062f983cb0aa919a61e58a608ccf1a1403a4665800628243464399897a0e62291c59b0ca914861968066883317c430a865487df199c001439b8e8e16bc4ac435d8082087a13dc6d70e761d22133c6ed0db509563a386d482eb0254133406780ce05d210dc10305d1058600181dd0cca1ccc353406782c2212403387bb097a2ae2033c48d10da019c3eb82fb109505860b08067055e1d9c433893d091a1214436886b0372040410d899082c3019c49e82af004a1874242886b02020584174821b85f61f5a0b0c48d10da1d9c433837706e60dd432f81610105019e41880670f76031414d82bf0d861cc439e84bd0c4a19dc2bc83b310de153c0f687d680cf019c0bac48f0f31019e4188067064221240ba848d0d8d05d6242886310d605d44d287430dda1b2448f87d7016a21bc4388051025e086c4f8417590c6180422a891f0d861cc439e86210fae15e44378871051e15241db8254828f1d1c343406785360c84424848d10da05d40a38067090a218c4358255134a1cdc3a187470dda1b2c364891f0fae02d4437887100a20d944f880eb03fe0b5a12ac48510d6218c246886d0c020a6c3b3886710c21154228891f0d7e1b0c3a387310e521cf42df86210a621f5c2bc886f10e207b452f89f1079617cc2a382730b8e2afc0414241800614cc33986df0e2d051e424848d0d8e21b4012848510c621ac12089a50e861bb4364891f0fae02d4438805102c60d941e585f30f96051a120c48510d6218c424860105361154228891f0d7e1b0c3a387310e521cf42df86210a621f5c2bc886f10e207b42a389f107960954540820b040e15cc1204175891a1b1c436806310c610e4026809882c314bc21c886282bf04e400186690d31018621c8526804b0584030848f0f22058413d80610fee057c30e82bb067e0abc0b0827b00c21fdc01281750f9e1fdc17c88010eba0a4c1ae89ca82eb20043ae8ab1126900960af861d089e138c400875d057605d428f85230f9e0d741b182f7004a24d44e582af067d0d762fa880a804b012c329812f08320094035417582be113c30e82bb06c605d417c835d0745057e1b184ad02920fbc400875d089e18740ba82f902be04bc3e7805107350fbe400875d0ffe1d6c1a1836d06c224d440787f5010a17ec14e89a50e6e1d1c36a87450dfe0c2c31d8a870aca09840b8849900ea1a0439a86970d6204e4000823080c309ec25685211202018414683ee947b121424787a693ff17dc08282e89393127c24d864e80c301842568315058526c649082c487df0c5433f42c39572123c3cb40618c3a113c1f784e302ea0be416183a30a3e145403084850fca17dc0808a6a8cff2ae43ea406185f20aec22789b100c20be41cd8051147a258c1f18229005a27fa1cdc8a3114221e433f40618096194c096812f00c203e407442c38576113c30e817505f226c41f784e3126a0e6c16187dc9363003401b8005006a03a409242c386c20db417c861d089e05d427182bb00960e6c55787430dda1b24426829d058524f62fb893e92031f5c49e88628a430cb429048f980a204ba425c48510c621ac028810113911486425852106422122290c4ad134a1d0c37686c9123e03043cc81b10ece218413d84850fae21c443582fb0a41212e196848d10d919fe2fa8a6284f7058413d87fd0cfe09ec2568315109a0cb455c4765828e049a240c48100e91c6e246889e8d43166c2af467f84f6218a240c67f0e661a82144c5f3128509ee0b08a9f0e3609ec1448363891e1e42144c4ad065a2ae4247879505361e5c242848f0f4e1e340628399154e17e432d836713cd09ee256844f0c3a05d414487fb0eba20043f9829b04f61ed41cc84850bf6201447c880e84f71874227817504f61f3a148c5a30c9909ee181805104f50a2630e844f02ea12b455a828d0fc20cb455c82890fa61d94242884b09010a2655a8291065a0d8c30e844f120212b40ba828d0fc20a244d88a8f0fa526c632d8615153a144c4d88650951f0a6c3f785fb0f660e660628a8e86c70e6455d8362958303fc27c847a957f13e423c4abd884e108c2964abb806e00d44b14ab58c3a113c0ba84ad065a0fbc18a8485156a1f4c2408ab90eca212a55cc9a50e861bb436487c3156f031448f484b909623e442a44818536))) (q (q (ReplayFast.packedGroup 6 0x1d2481c5e312052db627b85ef08f12dae29a8b698bc21512571cae3041a1f525b3c21907b92d96571885496c714d44f88aed0d012cbe24d89c9165e192a5b0c3cb160527e62f389f896bf17f42be862094b706741c84959850a15fc4ac49bf89ee11e423d85d50892041c0c2864e88e30f2c4df40ed81da296c2de847096bb038c4a649db8ab615540ff859b13b615725adc0d908c12d662578b578bfe188a58fc38b07222c7c1a6819f12a52d56256846296a70b1415e80bf0ff52d4652c807507de1fec05b82be969f0eec34c846103ae02d41624b4b86a60d544a9457b8af62d2a5a6c27d12b2254c5a5c5fd0c412d2600f80290449190e321827507052d1e2208818968b12b43114b43940e0d4448e4b41856217d410782ee878b14e42a585470b1a0f1259fc47f08f2061c0518106967b25e450f4a7d88f611fc53e85dd031227fa599cb330a892cee220845e96730374232802302552cde2648462966b0ef45094b33805a0f121c7c38f1663244c3b74b2f86de16aa447c88f05ad2cb613a85aa9657051c35f4b29814e177a4b3c0d301ca259a590c4110a9d299e1678a67055a0aac5904b278a6a156a592c0eb09d62182591c5dd08c52c861e183aa963f0d3c58ec19307192c6e13882730c992c661358b18962f031458b4b19839e08f258bc35111252c5614d835105a9273615789cc962705e40834b1189a203642314b0f88c600ac1e34b0d815a043233fc5290a5e13ec33f4b0b898613d42944b098eea10444ad4b07817a0afa510c2f9126a0b9c174821114412c1615382f505d52c0e2fb8101128d2c0611c81d495ff0ac415983aa95fb179c1dd8af70a952bee2f78af989ee24ba57bc5c50bb2119257ac9490c492bce2d3864c95e3188449082bc95df24844d24aed84e6084a34ec30b01420c24185856302721a7437b4aeb83f21c02574c103089226a2573c44b055a177a572c89f07962322571c85913e2213256fc34915be0e32570c60112512b7e0b3830a95bb17d429e820f0aad2b6e1ab863a95b3066c1c846f38b3a18ea260c6f3098127b61b689ec95af05bc1854ad5897615fc30f4ad3855a1cba518ca310ec12b4629a8546959f22c4444877f12a52b364a286eb0c7616cc1c54acb888e177a241c5f309052b2629c854c80cb01940174ac7833a0e323b4c8ab0ed12636306860b0f46002c4c64ac58d6608ca4c6c7a30c1618344c64ac3853a0c2a55fc19907192a7e1d783b10bbd288e2f98a2282e7181c0b98a9e9573181c2778a9e956b181c1ac859f0c752a9e3f08aa69563166c2ab46a183fe1a82557c34b0c792a9e005801500261c2a49bc93707192a7e1ad863c953b04c427584aa951f25e415e476980161da2500c34b14a1219e4338a009517247c1a589790719298e531847e941316342c3881e93bf181c1a589de903f207c5044a8185ce0bac0c28a6d81460422535c19d032a1f22531c1050a0a11e2530c0af0bbd297e0fc8a42947f15542ad82730b59288e1e5853513e2155413985ad0426159c0e585469357002c4d54a09802a004c005872a94030054009800b0e59276e3a5863a9397030415f49bf88f611fc32085d90aa91ad607586c28007159400186b5046113b627686fc9357004c00a870092fb04e44be80f293470f2c2aa89978bb211e24c6c01500261cc23b4c0150ed126262a5854708260f124b4c0790529243e2f685a30aa905fe3ef87d9121d02ae0bf80ab0219256e2e185d508c5048e11181230441256613e857b12a525060ff82d701d60876093821d025124f633a870e9273168c29d8576921317144ed4901888613d444548ef8e62122c39248ed907e12443ca48eb802e1244398489591e2232424587a891270a6c3b782bf111f23ec366488b8c3212aa443c8d911071224468487f92661e7a43dc89f10f312443cf486188f611f42f983ce90bf179c428c5370bbd212e1578377135511de23b8526906b0adc15a83f89033179c47547fb853e0a8433547db882e104c23347bd8bce15323cec6250c4212cc25f85fd0de11dd62e185d508c91dc62e485dd08cd1dbe14d82d48abb0a6c16945598ab217342ae414182820fe23b4c0130e751d561d584668e8f17d43a340178efa005a39ac7890e691cc63a987308e5f1d8c397472d8ece1cb2395c75f0e551cee3ba887e8e4b1de439247238f0a1c8a38ac7550e291c4e3c087128e1b1e2c386470b8eb21c2a380c75d0e011be63b686f88d8f183436343ff8ee20ffa36fc76f0dbd0eb601d83ac842f00e410b43d1884a0f421e6c42507990f3e21283ce87ff1da41ff4015802a0ffa005c00b07fd004e00983fe802f221c00b47359126005a398c79d002d1cbe41a80168e5b218400b472b9032005a392c883002d1c8e44780168e2b1ef400b47139116005a386c895002d1c2e3ed80168e031fec00b46f990f2005a36fc87b002d0fe61fc8016875b0eb400b43af875e005a1f8c3f1002d0eae1d5801687630ec400b46738dbe19ca34ec6df0d390fb638683ec80071c34001469b8e1a1a6a377c70d0e151ab639786ac8d531cbc354468b8e5e1a2a376c7350ddd0fbe39a83ee8d7b1bb435e466f8e6219ba36bc73b0dad102638984088deb1c4c38046838e4a1c8a2dfc72d0b7d19be39585be8a671c5429944098df210221f6c6f507d901d634180748007) (ReplayFast.packedGroup 6 0x10961e5842498a317842698c5098c3002c00980150e49317e009800b002a005a62ec00b03f50f764f88039079614d42238449075e1da41df8a53081e152c01083dc98b70f0c1e08c5987fe315e009801507553156009801500161c8a629c5e709b231462c689b2989f14e42ef4c4d878216442a749dd855e2772625c6570bc613dc22084cf1296260c61785290146056c0734c49899e2d1a623c0a301cd31161de84609887185461f4c41802a1be261fc2af0bbd30f61de80e108c130ee0b28504987300dc01d847e986f00dc01c82e4986b14d40f6854a986702c42554c078396084a52dc28114b515d62ba81d497f713445a344238846301a214c4230851261e211898697b7108c5fd4bd388462f6a176c42305d92dee2118b7a96ff108c5bf4b7988462de25d5c42317a52e5e2118baa94fb108c53e4a2188462882005c4230015004e21180128d2b108c34a40158846005249ac423126905d62118174954b108c55249eb884627aa4e8c42313a11d1621187449323108c4c846d588461b52492c42312491d1e21187468107108c04148f7884623da21ac04907722e5a021c043077210d41f14c319702088250ac3cb142930be22f802b08c530b629a8b810e662f42615c00d000a039a614c4a30bbd15862b082bc984f131c223813e984b179c2314c23877e0eaa16ec9f105ba0fda547ca8f072130861dd8460983f232c2c78804983b0d2c1c64c1b855e0baa513c53d0bb20f2c4d4892f144e00dc24d8a6694930a04459c345071522662fb82af1491067e0cf82850721108e21188b28fc316d41c544238fc2108c44c4c198afe189260bc57f097e189260ac5810c412fce5f982c49827079c0fc8c11888a0eba607c1cf04252fd607c82ea949717dc52549bf8b9a07524c5c345157d22ae4cb855e8ceb067c33a47a385462fd2212c5ef137d108e2128423131601443d1848f11552e461808b90981b0a6c1a882d2915722ac1dd83d8871306541c44c0b943e246c5034c098dae1b32603cbc3179e020a602c9791219300e29e820f0bea156a600c5f5041e2d0408e82e6846b081c11a4bff89a2149a5fec55707a12fee2c4859100292fe64fc889e97ef02f40ca89c097eb0d5c16949fb91f624644fd82be92a30fd44a84bf381861fea5f8c3c30ee12b4e1558ad2945313dc347c449145103d6333868f01e92fbe25b862497db2f0c17381d504da0e0a30dca9f07f60fe430d4bcd85f20ba2240c481034108d615a853d03be08d2558c1ff15612e5630b856d062104fe09f888a95ef179c57b8544972727e41dd8af6969b22ec2f184c90c692af63098abc94cf171453340098bc20022506c5f71419252e220894a960314fc5804b2f850a2d321afc5f306bd109e2138b92957b0ff4597467f957a19fa214c2f70851299e2ec8bcc878b17ac5ca400980120f12238c5ed08e1298e2f38a66944f17dc531417f8eae05fa4c8cbb513211cce5138732929f003c4a74bab8bce2eaa02ac2f700a92c1e14e8b068e531964394435d851e0d725eac5e717a9252e2f1894a976317c45d84a4f8bee293a580c2b51601294e29a89d69203130c48049ab8bee294a49cc6111271243e29d890e900320044d543d180760f421e7c03b079d0d1e1c58391068e067c03a4beb8b8217344c44be981b607bc1674be796e2043202bc08f00ad2f96049805297c70eec2324be1868a224a539ca730ab92f7e2bc862497bb01e4025810d02592f6e26184cd00292c462e785c116212f66205843c97af023404585b6971f08342fa8b268d630a4c5c7435d83d60d72214c5f5041a0f2c214855b05260a2c3584429841a25fc2ed85cd041a10a25eac3bb142d1ac62ed8bd280ab1ac4104828b00aa008411043cd80760f3202ac07b00aa1ac25e9c93513fe020a5e8c09100aa08925e7c2af04120dcc1734bcd88be118c01580a307612f2e2ee847897930a4c0208228978f09442b38598978b14f41038556929f00444a74bc385d606141734bc18bf618e25dfc61506ee1932536c18714d92ef62228bbb0bba0b3a5ddc1e103de0eba5d5ca1107862eac29b84db0996002a5dcc4ad0c492ede232846308220f1a5dac03700720baa5d9c22101220a5a5d8c20906fa0b9a5d7c2210042089a4a7c2b1129d2eb6147804115651c1615887049757284407085d908cd2ea622280a308cd2e9e2b98310974b07643354ba38b02281a214c42905ce089c02789348c8708342ab82e705d60614321435f87961a041af8478974301245cfc1f3045110fe207843e973b21ac1408804973721a41408802973321c4140880a972f0f2c1ef4b9588c6117c06983aa885300d401c8226884f10a4213864a9727020c4e883a302fa193a5c8c05104512e3e0278228971b13d4309864e97170ac410782ea9713015c0964b878252007c0964b8585620eb2048c221012208925c1c0c5017a1e9253cc5fb14f1294e1598a52970314d40f981e3075a156a4cac37706790b964ca82e49597184c2f78aca96ff0ffc0098015075e0eb45b6872496f300545bc4b7d889602942554b7b8026002c0734b798026002c1ff82b9153d0bb61818293051624d404180fd05d92dde07c897696af17b45bb44b389662d5a510c5f514412dde2d4836f0c9926d617d89b496eb07fc1114b7385f603f40964b71825e05e40954b6f8d5a)) (q (ReplayFast.packedGroup 6 0x702286c97d0d7e1b845058c1d1166075c286827716ea1d2a4bec60705360d444888255128a2c541858ab90c7a028424c897c99af075c52e4ccd8842107c31f4cbb83e632ea663c227091a20ea65ec301019a112407d812b00a2218265dc1e30e5d32a63fd81d905791bf637e87e695470d443708945150e13ac5db871a8dfb1bf43eb47bb90e6036455184b90f752a8e05a8aa2993b24844864b25964a18f260dc2ab075527f629e82b519691bf665f89fd0dfa11043e880df183531f6488894505aa2c945434c6d833212e444142d993520f2c16c49fd997e089c37e844113fa1f4c3f68c6d1837306c3f44c6d816a036448687b311fe1cf453c4c1b8bce11941dd87dc97d7179c23283bb106d27f637e8441044e27943e987b306a206641c686e10fba244458a80eb13f91d2e30387a30e9618f248bc2b7122d2f3e0628bcb980a0e32546c5d115192ede4a28911176d2a3614c85dd151a0b525dbc3cb07ee0b6607582d89157079c0fc87228d431574350863e8dfb12343f142d98be60b6416a81ff0b761bf431d84eb0b3622aa032c04700c92c162e88bca8167032c0594aed899231b253ec0c5121919d60c98674910724745504027804e0f1a059c2b701f602ca3b3c55b0aaa072e0e58aec811b023424043c983f2079c38540b3889202ca113c227079223643c588e319ae220a1e4c2270fdd01961df81f700c90ec615382fb0e8e0bac3e34227844e0a9c65e82fb079200d4022804b0e8e0ec42fa820d0e8a2c145e1842301f2020c64e8ca88e8f0144022803501be17ac16781e103e230445db43b1997a0f2411383b111b6014402281f117d50ec665e83c90096089c15382fb0762033407c899102510ec665e83c9044e236c0288045006a0a9c17d81f10bd21d9c1d889888793089c1538cbd05f60bac3e383c90e8e26d40f081ef07591f1e06f85eb02560b3c5f4803703c22eec1d58464879332f417d8227054e228c3e385c10bee0f445f482fb05d60f7c1e482fb0d4e017c1df803907551f1e4518cbd05f6089c17587c707a20bec4bcc2eb19051f1e17d8101197629f44ce8cc68ecf0814382853917da0c3c0ea42eb819a03e40954227997a0bec11387670bea08341758bcf0f8e03e44bc4bcf85f633344bcc9c111a51f1e60d812c85d708342fa877d05f6011402582eb01f203f400b80830f8e1c12175c5f517160bac15980168ecf2354113ccbd0ece32f417d8cd90bea0e0c66b822709d217d417d80d919b603f424488f51046014463e89b5025e020c0eb818d179e25e442a4cd999b212244664cdd80a2228a66dc0d905f604ac09481ad008a26442e485dd15fe119266cccbd05f617dc0808cbb14fa26741e78051198625de4bb80dd07591d9e3b3887119ae329e244886a938308342fa8b811369089e24482268f8f14f46534227841a17d417d87c71046066447a8051136a089c0eb827712f2270442a80b5055e108c04a812e99af08342fa82fb020229f44d58c9b133a31e41d64cd58bc630da669c489119533461928858999f01444b74c8391b60f7c02f83bf0e45306e60d8c8305c930de24688c0870700dc01c807d00fe30dc60d8382999b03e4065812a99970c8c3f84a7d820229f265eccbd0fcd33260668cc781b60eb2662c22b03a9330e24688c299830c743d94cbd997a32fe24487e4997b1fac24687e316c21f724efc81313be208a65dc5f7020229f465c812b079e011c5c24cb98bee040465bc12b0252023c4c84cb58c1e178c2ef4be38bce2f8a659c50d071932c62ee8b85149d32be2f0854a92f325e460e4cad83be087c143828f0105320e0bd8c83070532ae104821e991307840f787248eab0ebc3aa41ad809606b409241a383463222557c607155d31fe01a8c7e99530ec4653c2750aad329606680db0e15328e04e86889943063c0cb807497e72fcc15e4ad781b22b5a5c5c5f5171525e64bc8a0a95af032c06a873a8d3b2b5c34e4c9f8bd60b3c0f78bb6993b0bcc10682a70a7a07845f649e381c6278a648c0d301ca2a7a059c13d01652ce60808b0316720eb2513c5c90bb608343998a268a03002c00a8c90808704041e58a0d15d227c41fb890f088e00e4108820f0a020ebc04180430015284e2f38a1298f70bec1068c7b164e2e141754c9b85f608341724a138786284a4dcc0fd13710bb610682ec852318441484c99841a0bb41134c97878607dc3de4c95836e069c0414c9382022732611c0fb0255019606a8064938717840f689c288e30f2c02889f108e20f7c10380fb184532460098730991f04a409780ff0096020a646c34d04fa0e2a645c3bf08920eba644c1ad0105321e0058013002a1c4a5bfc00b16fd321626e8b5a8a47148c2db49ff81062a944ff49c7976a2a943a2405f840a271a017c1f300be00ba641c07b0381320642f8c5a807f00fc0974c7d809a31f263fc04d010531f60d6812e98f7011417d820d05ca0bac5d78b4902ea049263cc045170e04ac0ba8029043d31de30486570c9531d6247889a97a7130c5e949978796265c2ad4c738b4614ec2af4baf8bb608342ad8baf170931c62f388a098df14d45088a270bbd31b626c8c5e98d70ddc15782ee944f08345c28b2692ff289c4bf4c698892177a5c2c2b317092f4e2668bd30016004c1d6892e98cf2dec2324c6598b62cea631c4cd13b1) (ReplayFast.packedGroup 6 0x281c3f0839b87361b82558c48f06961f541a887d30f1e2ae414087cf0fd61fa43ee8ab106421eca55cc78f06a21f4c3ef875706aa0d4c2fd87470a121fac3f487dd0a6a2ae45588481010a12143f283cb0d0227c456082730072020a31cc5af0c712ac62fd8929090a2ac439b4ab987221b842428ab1928a1f94511c1010db9277e24786370fa21e3c3f587e90bd212143f287dd14460bd44ef4a3b8bee28ea36ac58f0daa270a09fc4c7027d221e0c88886954716344004a878026002c6204a558f660ccc3e7416d82da1202527c30911070724100429f8bf61cdc3a189450dd618ec543838b071a167c0b68285090105fe2fd80c5097a0e64494888313f616f414f82a10e861cf40cb818f0dc624c433c838b058a115c13e801d02fd10c621885b69493081411049f596922f424d1c5f313452796025812e92f30e1431b838311460f44028897893bf0a9c0808cb9171632921c1c2a70bee040465c8383133a33221c1c2a70bee040465c8a4f0706267406d80cd075d26862588622926f029418848f599821f52474c1f10fd50f260f883c8919317d452a48918872020a3a3c3850c6e1d1a443c19b14b11c6e48889450e361e8a3e3c1e713e903d601880f48f771124081847c8c8714d451386428efb14dc2a34747823e2ab237ec5f5041a250a286c491155a1e9208fc50d023e237c2f387ef0f16221c22088a714260eec38b84650a96033c0f1870c8a1b047c46c848d118d10fe1dd869918261192113c0dd0e2d05761dd88de823f1bf408f843f0a1a089c412815d06021df406f81c10bd623d423283bb11a5089e286811f087e235c4368227107e23543a386e10e6e287c3c3c5b5140d1d1e14d83510efa24444a2876f150e03ac3a3846f11911d1e22089a918f9143608f843f10da089c41f850d0df91c6e558863a8a1b235c45f83510e3613a4028850d104a0c043a387c9097a220c550818d0e8604bc37580cd01b6287c00b8277139d1d1e1a880d7025e06341c68aa311a9143638d83510a1a251454384eb176e2352286c6bf0e6e243422a8aa089db077c1038222887f1bf428684ed023e234c02885e307760f8c46a8699138a07cc0f1843f0b0e005c04b8aed019e2ea4093450d823e227a276c11f117e21b411386fd09da209441f8351063e215c38d88d300a20a8c18081f10d4e08a40ff827705a6244c45944ed823e22fc4368227107e0a6c27684e90e8e1f240628b17057e03ac35f8911181a07fc2864747823e089c27688d310da20fc27487470672201a3a3c281122a23540ff89f08a1b1b2c46a44ed823e1c6c45f4165855a0334167411f8dfa143408f84ed02ca057465344ed844e047c418850d102a059424484ed0bce21ba276c86b0882218c3dd84ec82cb047c0b28ca689db13b4232450b8bc6110c59b41658a1a047c37e850b02ca033c06e872d10c6014434689a104491a360f1886e8a17047c286844102ca047443189a910e1059608f850d0882178c232816509db0eec437416590c6047e28686fd044e047c0b2815d11d213b41a883010bd6037c47a8ab900a2257c5508037095a070423144ed8912233a0e0c5eb1779057618085eb01be11042328463149210440ae84e5093630743a385d105520aac582847d067a0eb407f8bad0381059608f850d044e05944748351091223d44678c6d15721f0c50388cb01b215e45c94165844e047c0b2882b126e20420b2c50d044e047c37e84ed06a21104235868d00a2142c63688910f0e0592285c3510f8e17ec28547c78f8e179c46e47c78f860364220846507762372346c3510d1a31b4452468d86a21f0c06c88a515722a8445084ad184913b62208763106e21042f38beb0776284c06787171976152a08fc68d0a1a037c37e8301063e047c11389df06a21f1c028895f025e03ac0c6838d0dc224444a282d50d8613b23e3c68d0a1a1bf447a811f8602037c2f1844113ca119423184c91492306c60e87470ba20aac23e8c390756047c0f78b7504511d1e18087470f8d30760068cbc983705f42824b0f859e07c464f4a498602037c0978129006a01143a380fb1835277e47483010bc6110441b805112be2cd407d8ad30f8d1a36113850d0d1a20441a889df0f6e0664244838d10461b842208911128a206c16c882893bf1a3411388110a1a279419c87f1064a204c4ef874f0dd62922539cb0f16751a363468c1d0a1a1bf424488f50eee220402881650f8632141dd88ca8d1b14344f28441183a0d442f187c303322afc53986e10dc600cc488894511f6297448681c5016a02e4061846309921a3443b82d911191a361a88abf0dc2244458a80eb0a1a110423586fd021e05941f7803500a21a344308c3b01e5307628686fd044e23a42f18441106e2cd460e80cf0e5e210465d8cb38a72267a60ec4410bc611941dd88408a1b089c286848d107621a446289378bf60d44285cab90c46142c2878937150d2dd60978b71012a070255cc7370e8625143758cb3150d25f614d83988a1b331c37e848d10d20d4444d850d066e0c7c3e28853157e1b8448887a303fe1a9c460450d8dfa123444d8051091221a4663835110fa1dcc087882102ca1f14192850d10a505961a8810f0292066455f8a730dc21b8c0ff891111f62c5452e890d01d602740eb801b038a02d409383ef04461a3404a80f302ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8e0ca80bd15151d7e0ca80bd179519be33784628e8f034407080168d4325144888607164a1b0a34dcc2f078919c6268894d0cdf117c61780d1075518161a88c6c844f0eec4cf822715f9160e0d48b7287cf037462243c3878603742304383805a0eaa177c5d50c2e186416ecc5b08bd00fe06e803e85b303940698730853f036c0fc82ce82df17d410682ee81eb05bc05080f48273123c09c417385e623220b6c00b002a2a7a09cc17f05ba05b416c81390dc2244412a89450f86121414f833707ce30340ff817304f72d9442d413985b205b409c87470a120b740bf87c311ce0ce41c5838d0ffe1fd43ad87f3050a09f41518607090209ec51142d98f6605b616e816d053e160c370891104aa2514242817310aa2164426885b05b217cc29a8bb70796204c27586a082e70a8c30386c3156a114c0b986af0ce20c2c05080f285b31e5c3ea885510b2213442d86a705b219a401c83828b070a7c0b682dd02fe0e2c1c68c8d0502160c3ea8ab70fe9160e0c7829f05ba0a8c30384850b6618ec3a786d304ce1b0c185845301421abc33880f288a70a8c3038a4f0f4505b616e817f02da1b843718911128a23ec242829f063e29f41f3c7930ebe209c411881b0fa220a44f882d90cd20e0e1038c8a853f04e414f405b87ce160c02d8233049105b609c82dd070603141c5838d031e05b43a78931121a0a7e3ca87630fa505b613e8285018a04e43a3850905ba33342d9863f0c7616ec30282bf0d7e121448884f1146224f209cc2dd0fc20a7c3dc816d0dc21b8c3728255128a23ec4bc80bb1582181c14e8a0b123e114c31e863b06120c2c337859d038e05c424c81390d3614ca4bcc17f0f862b0424283370c0e18f42758978956f216c571885882db0b7447387e102da0bec0bf8385071609dc5428b4903da270c114853519b9288e66687f50eb6181c60047b9853e1ece0bf8643864a1f0a1c1c17f05ba1ee20b6c2dd070605b4370894515821214303863d0c761fac3ee87e509d6166c4d1416d87060a7c3a3850905ba190c1c5838d050a09f43ef87570faa12040b68607053a18f413dc27b15bd190e14f817f0fa20cdc3d9438395720a7e3f082dd053e288c32186e10dc6251447d84851582181c31e84eb07062adc4bcc8231052206c08083f687070bec31b8385070625e444e88cb041a1a9a321c7e114460bec0bf829f05ba1d1c1c2838b04ee0a045428b4903da1b54114864319b9288e3f0829f05ba303c1c586e1128a121456087e50c0e1f743f58a230fd1303e0bf8c0f0faa1afc30389450b6618ea607c2810faa1f3c19a8ab70fa1300631e816d871a0e2c045816c8c8717d432143dd88820f7220dc5f508352ef62f38bbc97db17d463d4423855e108a4e3c5f1138d2bb62fb8aec97d70ac45f64b0f8bd62c3a1eec5c707b9106e17b8c98811b106c046438385ea0e0a3a5c3570e9510fe2f3843e97d3001463c4bbd8bea31ba59cc44116712ebe2f58c9088472ed42114bad801e32b24e3c2fb138d0bb62fa82ec974f17445d740418bce3192017c041005d265e2f9899696eb14d43994a9b83722a6a59bc535195d0bae17a82ea962f0c045f44a278ba2289a576c2f919252b4e2f88c42959b0ac46004a298bde28a2533c03714cd1eee2fb87ba8a1b142428647c78bd21f1a517c4cf15d9283632b8c5093bb17c463549858be22772148c5ed052110562f68c72804f1054013426b84d6303a1bac2a715a50a7e15782dd02fe1d1c2278385141a0a7c17d8acd018a2cdc5ba838b0dc6261451788fb06ea0dcc5da82c5010624940eb804b162e02425bac32316912a1617d88db150a22825a4c27705f62e6454287fc966f0bec157844f070a090c47386e3130a28bc47d837506e62ed41628083124a075c0258bb3162f0b8c09647b987160a043dc4ae38a6a270a566c2fb055e1d1c2278485130a28bc1ba8373176a020c492804b025a040418f8822941b1e3c3f587e90fba0c7c3e880c5141a239c37086e3090a251447d87e5057e04042dd86dc8f730c7c66542dd82fe0d2c1a882dd159a20bc19287b8959b0d2c1a18ae3159a2b8c16e834302fe0abc58b82fb11920c943e64b17864a1e32571c34b0faa0b7455cc17f064a1eca05dc0bb05430a8415f42dd86a20b743ca8ae30ec71d8c3a384851082210c41e8ab9106d2b8e1a887d285bb0d2c16e8ac1890a2154571885a85bb1f841a182af05ba0bec44c88c914590b760a4834305b9283619187ce85bb0abc0bf860f0e8e18dc22784850fca1fac51787e90fba292c506853505ba0f2c5748681088e13e451f8145174d1f8614f878e820b00dc08280828f130a140cbc197072105fe24787e102fe1ebc3a388e1090a233c3c488dd114a2ae602889f107960f841058ac111211f862fd8ab90fc12c1614380829573123c1a8834b0bf605fc55c882f160a24a45d187b906421fca582c35102fe2ae43ca85fb0e6e25142428841108620f441b866913e21b741df820701f61cba55cc34b06862ae4566c79710b6216417d85f5144e232255cc34313091bf63d686fd0f5525ce0f88972956317d417347e193be1f82519c28114662e8a4efc737159a1d0a4c2c485089e0abc517829f05f62264173820d11990a7e3d68a3d130a1e7a0bfc7ed13be1d1c2848ab10eae1f7c0bf8ab9091e0a7a55cc5fb0fc3) (ReplayFast.packedGroup 6 0x198c2f78af90ffa0f2c4054041817e04541c28663088217bc235810f09ee2be44c182c3038e010408983868083043c22084f713060b0c0e38343068a0a0413d8195022e16040c683450bde2be427b846b0f8613445ff842b008206443938931121a0e1e55a881a8083185430986110082216213dc44109ee260c16180eb0bde11ac1c886e10dc61b9c48889190d0616043108af50b7617e425682d70caa07fc2cd827b0b6e10ac2938179020e004405685210621071e22085eb16ba071c10dc1950f85071e27b8a4d0dc624642f584410bde30e414085810c422bd42fc84ad09561a6c59d82ab14fe320446d419186860e1c29141158322045424888d6822b064408788ed032204540878894822b064405f810f0882071c248887b100e20941408581084a0e3c31241138226045408b8892822731041c681131809071e0c880bf021e124443d880704360a0451c8391038e0c74535421b88821b8c48c821b10ae1804311838f895a2064469421b888217bc61c82a90b9a234a0e3c49110ad064605f8191101a211410d882b038e110427b898301d62cc41a183451666279a10dc191017e0e14087838f038f122c4674191817e086c47b8887109604464ba848b033606441c28777173a22b44408823084a04440e3834d0bf925d61c2810f091621fc5ce88230b020e4457a88cb119a1b8c25688fb169d1fee3fd81db16a523de05f821b0d72221e24588048d731ae4425c48b10791ae635c848b055228e442a46b9821e122c43f87790b9a232a2a8c34d04f20e2a10dc385021e0e3c10d87f30fe215441a1834513ce18543fa455189ee11044c180eb0ebe31043da818d09a21a1a10dc10f043615440c686870b5712b42b7c5810c4915461c284f7088217bc61c82810b022bd431084ad0bf21a1c20089e70c9609d447b421b821e1d0c375855109a2086a2a8c4f70882260c343818d02f20e3408383430146256c4f3438f89ee11044c185ef18722be42f58b5d071e10045e9861113ce192c483818504ea020a200c4f70882260c343852502f22b121c7c4f70bde185415489e70c96177c1bc856f0aa216aa10dc7430dd61f0c0ca8a4c817f123c1c288c5017e198c247821b1076293c24784f718ea212c461421b891e200c43e877311520e140878491117e2e6c51c848b117a086c4108425038e1b8c47d890d1706045c0898401071d071e51c8c8d11ce0e44443834f033625d45a886b9038d10963a186eb12620e4408b890c8437123c51c88530552185427b821b18ea268c461421b89ee17bc2478c751182230c2f48535132e168c10383dd0bbd02fe2478a4f084a123c462880310fa1dcc454821b104227fc05f88be93ff13dc461889b109708344cb421b884a17c424788c510060a9c1798759176227fc03c821b10a6180451a88bf1096305251ac48f118a0bcc1538bb113fe01e410d88530c02200c1c284f715522e6c2c083431469293e24588bc90970a9c24787430dd62b1c1a18a4e84370a9c2f8861506ee193c326821b05ce13f42b9884a884b123c24888bf091e043c2458c75117a10944614c6f817a3142636c20d1192176c2ad477d8b121df249bc2b7126d086e159821a98d702f44864b0581222c141104c598b9a176c4cf4abf868a29ec48d8abe98a32694490891e958b025c0df4a5b882e1662515c7050e01136e26d84cb18bd1fee3fd8c50817f16041408a5b14561b8c2dd85ff11f6246415f80bf18b110062c0848f15ea0e4420086e304c61adc47d89190c4215ec2dd85ff057e0af426080bf016e0764203866b158a0922632c5f1088213dc5fd8bbd079e24ba200caf507221b8c37389190d0618842bd85b70bfe10042604c5996be188431285bb096e1bc4628c2bf016e2ada622c1c502c130662568b468bfb1b8c47d8b50846712b460c41119662239c0888c04838f2d7c2c086250c4217f420382490496071c1194b5194ba07645a842458c021b3448886d712321b841224c43933e2f425a8ca5d03b62d42598cb3111cd3106598838c987707c4469413f89ea04fa612c44709fa11f2283c4a10a0d212e425831d0289307647085e51051306e46d85e91051306648d862495b32b641c64c138bde27a427b868702f631dc13a8380905f0a6c14e882e981f05ec1c04bb5866e1f0a48ec91d0c411d661538bb505e61d62330c5090cc1303626985931365300626b833a979726dc2c68b6a976f07840f78712805f0efc0174a099412209a5b2c3ff002605b25a4c5e911b52cce304861510b92b664fd86e28bfb17fc2fe8ad8848f22b41234b25890a1f9256cc953165e2b624abc4a512ad161618e87c2897722842f48988848f22043bb895280bb12ec2c240198492091c00c805c8ae715cc58c443180da098c21845858b0a18924d0c4bb18310a962ff89a0845b0a9411686fe898f2ccc2a34159856a131c00a8617047205641884ac1956e2ae606381db05892ade654866a956b20a41e58822951704e44604a4f82e6230a518c2a705ea292a2e6c3bb0bce07c42a58afd0b9a174c29c8c9080a730bc22f83b518b100861dd83df07b2024c0298021003e2bf2511c5d90a7a1a6a4fec0b5121925e64fe897885bb1754305860d05b925e665a894d856e0eb237bc4af0afb16142be86f6927b185c42f47e181ca034c00b47b98c32177a3d9c61918b5)) (q (ReplayFast.packedGroup 6 0x17542e188ff0e7a212c31146fd8e5a216c37e87b30baa170c2e98545082e1d62396c72d078217542e185d308be1e2e20b85448e5b1cb43c58c550f972f54451478b8baa127c3acc81911451cb62fc85d50b8615e42b5862118aa1d0c24f8931123e02d423146fd8c32185c62a46f787763212323c3bb114517f62c885890ba2002c42287228ba32f6c564456d8c461bdc310451b8f0a228c3f588db03da089a289c00511451166248848b11aa2334200cc4911450e7624788c305760e743e6876310b610041a88843084f0abc2f3810f0916233445185f708822d1c1dd893d099a130c6334401832a02f424788c315b2122c25683db919a2d1c451439d891e230c1bdc48b119a2fec45142a1877629a205bc0b705410c3602882fb0bee0404581899d12ee04aa02ecb5f00ba0a9437842c9888e11e43e584fd023d0b1e14e8607028d09b60f98bc8842b112407d847e840712e42b74197970e2e220bec6fd0f59000e130801b06ae1b0c3d186ff0c7602740e2800282bb261c52b415b991a305c090834f11d904862bd84b3182e254c5978196811f1844327808f0a2619fa08dc5c114dd038608d80a31625034641782bc814b0ef41da8c56811f1844579401f844e333c50881e30759001645d8005003e133c2f184630b9e195c23083b50bba27fc4818567077a0eec222890911b6243c2ab83ad040e1fa200fc4cf000a05742304005811e22ec51a8005099e178c46f88190bb227e4007c5870b1a0ffa006c4cf0bc626dc4ec843308be2cec0be4005899e178c32b8903014a001406c892b001a0cec00783ff136e2764219812107c5003e32b8587003e06a40dc8145001d007e29785290872255c007c00f0f0227aa007c5670c9a17445ca400d899e178c32b89030376318c1ff85870ace003418187e8801b06ec26786970cae14a427d85e31256266c086852f08722aec09689d107ae17f43264005899e178c32b800d066209b4007800507fe03441b78397185619fa002c3311896133c2f18657136e276421985fd08be0e7c0de844501ce001400f842707b62d5c1e840d18cae080a007c5e3099e195c006833104da0e741c98c6304060ffa006c00d1896195c48180a5099e178c18285f1001e242c070400d9896195c48180a5099e178c00640a58cae133c2f18c0d0b160ffa006c0d1001a0cec0ad852918c613ec1ff8587014a080e14888da814b159c2b4864707022c6c5fe841511b5003632b8903099e178c19282030ba2173c2fe8c2f076a039c1ff800d014a2e5432382c713d5080e32b85e3064a133c48180e106f60de4186820308be11140738005003e19fc0418215058f10e429242158a360f8a101c3b508b20ffc2b485de81c3195c48184cf0bc6193c32684fb0ace0ffc4db89d908662aa2068c5f1001e0cec485898514da193a007c5f102b60384068852f18c610e41ff85670c9a2a9400788ee811f28d426788bb0bc6037c07180e501a61e2c32b890306560cd418f82c905960b1c2008a4d0ada023c4b382d90e2a1cb4392828107121cbc2f88759153d023e26786570bc6240c53381d515620ffc2c38567158a116453f85df0be2023c21c821504061fa210ac51b037e05ec328408f8cae14bc4dd807b011e02541148214958b003c26786570bfa2c6c326864b0cfe062428d8aa9955206fa558c9b713b210cc4dd8aa9811e0f8a533c5d90a7e014a2b6c4cf0bc615b411f83ff00f610cc4dd4203801e195c26785e30cfe318c10183ff0a7e15b40ea4a4d866a1d763ae87cf0b9a20223c5c0d301ca1c343f782ab0f16173446f4a35899e110c40c8a350cae237a51ac4cf088620642f18c2f07fa0fcc45d89030b2e0cd4191833911be13d458586c716fa039c0d4814287ff0ffc00a800b00260eac1d7845e93ff178c28584630b9e2d92350c3570d41277e3038ada932f0934188497f86ae224a3d9c6170f651d4e30b85de8dfb25fc3a986fd0f1d1d4e3cf89970f1e1d4c4ef49ef8be611042ef82ab0d35277e3d585078a6a1a6440c8a1103c630420bec52502fa141a4bfc9970c6e277c3c989ef12fe1e541a888950be611044a38b3f125e061c28281070936142c0088a670f5e17ec4ed497f8f3e265c31b878f041a25fc44a49ef8f3e0f2c44a49df8f3e265c31b87530bd622542f98441079626a449781870a0a128c24d869b14460aac2ef497f8bea25fa37ec997095a130c26784cd0f5e14042fd86230f56265c4ef879f06a22f543ca85670df9265e09c87a492eb0abc55848f78546099c36982d3061207fc662435b86b60c2c0b8863c850b0a1413e84808d1b1a345968b8c91db12cc1c5838d031e2cba393c19907211a3627a8c76861f0a9c17989ee84db0eec2678903103211842c3858d08862dea0e6c9390522073411dc30f04da08ea1acc7d70d1a00a4393426186b20c24130863a909712b422f48458b22162400947278e5a028c05480cf0f32122c4388863135221aa35cc3f307fa165a2fec5cf0b82148e267845e8a4308145d6442b97ce04aa212c5ed0ecd0f260fc81e7075d0e3e3c7848b0fc90e1e24887ac84f711141e441c78d32079c0fc83ac822f184c25541158372325408f411183e217bc57c8c59079d010605f8041092220fc41b848b107a17bc57c83cb108501060208887008202fc35c8110808302fc08a83850082) (ReplayFast.packedGroup 6 0x180400e8829053a138c1c388d50f5a044405a80bd05421f321bdc45909c507f60fe854d003a20a43d681fd065a1f3405e84e309162334451845911c2236c60c8c5083fb138c00e88290f5a0e1c46a85cd016a02f43e681b509a20dec27187ad070e235400e8785091611842978529119a228c1dd83bd07ae13e44c381fc8b9b138c00e88290f5a0e1c46a85cd057e23fc245873d119a228c22c88e111b604d45a28b4688b31eb422c88da8b9b138c00e882905360a74421885b062e00743d6838711aa109c46d437b89c6007441487ad070e235432e865b11c2238c2fd88db06f61f3405e811105360a74421842710b5044600e88290f5a0afc47f848b0e7a233408888a28a9b0c5442d437b89c6236c3d6838706f62352271c395118512fe0288101152e263c64a4387870e1faa24fc60700050e1e46d849f11c20e1c66184c909b231542c387ca893f330c00e8829093e216c1c384ad134a1d0c4988a0b03ae12fa24fc49f09c6228c24887ad091a122446d88c3119a0eec2f380d914ed138e1c3861d0a1225442718a5b003a20a424887ad070e12b43c288a3097e236c0eb83bb00b22e4a25fc4910f5a1e14113c2271145127e24f832109221eb4451861d070e14243c284e3044f089c46d449f83da236a217c1f70a990e1e1c388da881306bc1edc30311f10e8666788a2870f1234461848907b509160eb8244863b2adc02e42eb80a20c0c114428395da2332122c227114508b60228b9e80b3179c05a80dd058a1c5c47f85450e7a2f7a016c93119ad0076016801d063e238200ec02d05521e1400e8387118500763f5801d10e204e4471848f0f5a113c11688d50c3a00b415482bb0f0a0c0402c8149090a236c4518c1b119a0c6c0f886a700a22c5c27b8a2904521c8c1328539124a0a5c2a58acb00c20edc273405980b200b2117cc8d024108b6016822d0636202a116c01d10e200b4140824500b30c743e6402d91b6216c02c88d5045a0aec00e8871005a210c0328c1d11c20a0c4718a0d045e131462a86330a6e23a42a3422f80b2235400e8871005a210c42d8065045a0a0c461822f14590a0e00e884b10e108be470801d005a238c45d8657182508b600e8871005a210c03288e111b6133c3c288a30fd620642ee85cc80b30aec00e8871005a210c42d8065183a1244244848d0f5a233445180591185007600e82fd0fd506b63038954826f161c62a41358bf217ec0d688e30cb6279a088c6231832236a00ec01d022211ac1e888db11461fac099cccf090a230a088c01d011f122c3d6401d919a007447185ef06560ca409988d50cb613dc08887ad03761a1c047852d157a0f3c2068afb09cd04463c2848f1186236c08887ea811f13dc32d85ef0f0a06ec54d86870a5a274455e840d011e3152099c3290656228c28488cd003a238c2f78785091a124446187ad0bd6110406f846308ca2544052849b157a24bc1d083d5025d0076466832710160cac470831310b600b442183290f9a0074451848d0922230c3d685eb00b3110406f82ea803b22d4446878306ae160430082a3140e275448587370e861d040998135026e09544a286bd09e21bfc11682610e0e1c24387822f0ce61bb43338059097e0a0c2178409003a092a208c60d0c1631520d6c6010bf6216c1b388e2805b10443f5802d119a06b417882bb11b6306c18784851186034c07280df0e4614e41028c42882324a43f5402d805a230c3828395891e1eb2016c02d01ca034c39184410bd617dc15382cb072a2cec46d85391592177c20b849f0ad631521cac64711b500b622081ad065217ac17882a70f0a0b3c2328463064e00b4208806b072a040c45588da872b17dc1748947126a0e541cb83cf07a60f5404c4705835a1e1415382f1149624d40db8101025a013445141ad8576306c38288c3091e1eb417a892d035a235415387850fd62ec44e38925009623dc066873891ef1c14461848f0f5a0bd4153892d0fd62c5c4e388f70e460814048495388c611942618c5a925b238c4388705109704e44614705854e1e141c3c7eb1146173446d42eb88ca0eec46d41ad8a1206b431b884a835b0a9c47181ad070e1fac4e3804b05d60a9c4e3804b0bca2c5c17a85f10e46267408083d11906228a1c3c5e50f5a123c461892d0fd506b61c387050f9a1fac06b82f5054e06b45a482ce8e0b1fac49487eb0292236c15389c7009601e417a85f10bd22c5c0b287230e0a14844ca492d925a0c3c46d492d81be0e1a494c1f111b506b606b81ad03c207bc39148f7962e07843914245897206641c88af50dc6160448c880b14f60c6c42d41ad85f603e415981ad138d019645a888d0f060a8c1a2860104ba220c299848d048a123c3a188d510161eb449480650f99220e3008345054614cc3a186230c42101412e86cd12221b5c370830b06120e3424b85630a1e052c260425d8c0214cc3a186210c4610141a282a305a616fc370825506160c2424b825d0392158c37686ab040116fe30086210b6a22ca299c34505461bac369826711660e34169830915be09640458b6f1105019609c88e30fd6180415188b5111a121446688a309ee28a446d81ed00ca1c8c0e185390a661b4c54688f68a6718043a189a5054a2b542bd845107da14cc2df490b861624b431042a191b60a84451484b91aa047c1c3472d8bf2))) (q (q (ReplayFast.packedGroup 6 0x156c006407f8abe003203ec483001901de4f8800c8077155c00640398bda003201bc9a9001900d603b807f00fa00dc4b5876d007600d41ef83bb0f0100de01c8037090a1de43b680698d960032032c415001901865c7800c808304e439d402f8bea003200ec5f3001b1fac00e884301660034461802f10e201043c28064803b02cc03480b5003a0034461838711aa00bc43880610cba01040dd88290f0a121445188cd0fd6014409680eb01fe057444940b3805e21c4059804080d300bc438804100d202ce18187ea80d300bc438838700d22352006c38711aa00bc43880610cba01040dd84cf114600144ec86370822003446d4069808206ec3f58cdd025d018603480cb00c2230c017887100820e1c46a87eb1146236c18182eb199e01445d081e307a2258c07d872280d30184461838711aa0104017887103761e1403c806910860be449a80fd170e04a417280cf0e4608143f5406980c2230c03484ad003a20a447080410f0a0a6c059880b0ade1d0c46d8931048a0af2059c061044d01a603088c300820444470838711aa00bc4388041037603dc47185fb00f201844618785182a1d0c3f58931060601a442189350b0603f402281291326033c3914069803a20a4020878503fa2972030c8e100c2216c1c388d5005e21c402081bb003a20a401280b3019603dc03488e281ef196c27d8528819700bc4388785130e1faa059c38711aa0104017887103761fac18180b311c6196c54a40b3805e21c4034c5fb00d20c5c3e64069805e21c4020801d105225f424282831085019624288a3097e2332030c0611016180400e8829053a0e1c46a8041005e21c40dd8c150e8624c445187eb06060144555812e80c30074414838711aa0104017887103761e14033405f81760c72017c8db026a238400e8829005e216c300829d00c21f341cc88c300ca210c02088a30fd60c3402f4061805e216c09a88e100ca210c1c388d5008206c445187eb00a2017c17d8a96805f04d4470815b101616041c388d5008204dc0d8878511b6228c3f5805f17f6230c09c88e309ee00bc1a189eb11ce08cc030402f870e235409b88db11461fac02f8bfb118604e44718615005e279a02fc04107a204cc466402f8c2a1e0c00e8829070e0104087813511c20e1409b814902b6202c5cc87eb1146014446a88db0b0206c40178069016a0364461805f025a0bec421890d0d8a23fc24286830dca23344738551072217bc27b834f011a064202fc0410196035439181e3056a1854028811d01ee089402f80ab042e0c42034c04100a20e1c46a81b106ca04bc17d80b301ee0f44055810d07c20f7c03c851f086601a207bc38711aa01040d884f7184e315426a8433076e11da059c38711aa010405980af07a204fc1f0843318a900be30a8387008204dc3f588a300a223543c2802f019604f405982b706ca0f4418880f707c208dc448402f87ea18541c38041026e056c3f588a300a2235446d81b102ae0d940178079027603fc1e883e107be147c034c3bf00d2058a0abc04101aa1c8c15a823902ad00be1fa8615070e010409b87eb1146014446a81b10f0a0d9409782fb021a00bc2f784f70e4619540ac85a700c2020a017c041070e23543c287eb005e011404185a711b6228c0f98537077e152c1f185c10a3219520c7c34f011900be3f588db005e228a0adc321026f04dc1c28135003a0d040ad87cc826f1fac09b8843026a0e1400e8341008222644668485044d04de09a88e1070a00741a087cd105222d44468783054204dc46184bd018a29f45e789fb11fe063c371873d045d0a8600e882906f61b8c47d82a086f70d341a7813511c2007441488b5111a1e0c090874312620a8653e8227826e230a0fec1d7044d056e09a88e1003a20a445a888d0f0604dc4618139097a031447189fb06ee1b8c421815b124229f209bc51b008104d646d8135026e0e1c46a84cf0082178c49583c30e4614e4451862d13f104d609b81350c1e07f446d88a3001b0e1c46a89030b0e133c0068819088631520fec137070e235431b8512826f230c09c88e3026a0e1c46a86570c1e01043c28485114623344f484f7153627aa09ac38500820e1c46a801d026a090c0fe81370542230c09c88e30bde28b2150cb11067507f6020838711aa195c47188db109610043f583d1074104de09b88db070e23542f081fd1176104442584d305b907f609a8243003a0e141c388d503fa240c42588e2826f0e1c46a82a106f6236c506813686f70ff434642a1870e2354471884b099e236c2c6858718aa110c3ac41fd980226ca09ac13511c60e1c46a865710160e1c46a88db0daa1faa09ac0411096044628d880a80830e54461804108b22382020c111008200741828395118620a43d6838711aa236c451848b0bce0eec466844117f62cec2328427095a02d4628885a82230e544618041003a20a43d6838711aa1fac17b884305360dec47088db1146122c2f383bb119a110409a8465016a0442047c601182901063f588db0542216c0fe887106f6238400e882909c60e1c46a87ad073a238c02088a3070e235404783d103da179c3c283bb12de267c2a785fd009214e40a08900811f07b42f385ef09ee2be41e78b470efa2f4a020c871003a20a41c388d511c21eb41ce88e30dfa010404788cd18ca0d02150c37b11c2) (ReplayFast.packedGroup 6 0x123c45f85e711a50416087889500d221ea01ec133021e005c0758119007a088c1478287020a225208cc7c90e5e209405e828314d61b0408c85bb0d26246439c86208e5f123c45f8385002e07a43d687cb107e0a9c179802f02661cbc18d813517d51f2e3d688d9091e22fc2f5801703d20a0c5358b430e7315e439c47ad8506123c00b88af110a1dec18d88570f5a220c41f47ad8072005c0f482a705e604cc5e186d48edb0a9c17982ce8e6b0a9c17882ce8e2f0aac0f082fd059d005e38b8017104a30ec3f3472f8bd61f8416747178fce227c469820b0e2d1cae10588be80ff166c03f44e982b62a4a08fc1b713c900b601782e8802f005c01684e9107e047c44f87e70e53014420d44e9805a005c41f872901f21f9c27488d300c2153402883cc8e53234c0168017107e11643f344e991a6010c44f402d900e1f9c55688bf10f6225414184e90b0200b446944e98882234c1dd85e708ca02d416281d70415017e4988a5c802f005c3d48283100e160414d87e711a600b452e89cb03ae1cd445f402d85061ea447f873d0c4a123c256876d117d005e469880700be00b440387e709d21cac00b471b8e5e005a274c2830b0212b40128625117e1d0c4988a5d03ae1cba016c2830fce16041a1861d070a198c08f80cb052200e427484ad1392189462f8743005a280a274c7290e35017e403805f0aba13a43f3477986062a0a274c1ff050616043bc8a5d11fe1cf431284ad11a6227c03b850709d11de60ff81d711a6227c03b820b09d1017e14d88070d9a23ec15e81db03ae234c48c8283115e22143bd805f01961de445f47858196177a3c1c4bd0c49065e07e81968f03071c069843e842b055c10a429f85ea0a9c14f4779933e227a3b6c50710f51d9e2c3851280a7178c51780528eb300bc09984e3088a10423aac58717a91d1609a802f0562177a3a0c1ed11a51ce611c88d285070a0c3f347238be22efa141c2830e46235a39ac8d30e5f082c44f472b8a0e227a391c8d301961c8c5fc4729913e141c469472391a6161c44f8a2f0a0d07360e682388e37234c38bc8bf091e005c3d442838506123c45f42838f520a0c3f347158bc2161c4d9470f8bda193a1b0c2f706c20abc2aa428391a6005e44f88bf090a13a4141801d08ee01dc10a83bf02b6005a384c2fb0aa91c1e17d813315251c1607e808289bf056411b84df05cd1bf60c880828ddb037c4f046dd812a020a329c2930ca50166220801d0bbd00d601a8058822b00d408a4507806a141a1e4c0350791169e01a85a6814b00d405241a3806a068a350c0350d410e0e01a8382803f00d400f4067806a019a36ac035160905b601a816c8cdf00d4337455b806a156a34dc0350d3510fe01a843e838300d40e046cb806a1d52176c03505d911c601a84708d9300d464a469f806a323a20dc0350835116601a84588d3300d45d743d7806a0f5a34ac035130d186e01a861a8d1b00d45dd43c5806a0f12343c03517551a0601a8afe8cff00d433f430d806a0c3233dc03514c5050601a81408ce300d441a4669806a1a521d5c03507550fe601a83f88ccf00d44cc43af806a0eba1f8c03507e1191e01a88608bfb00d449a4175806a05d22fac035154917ce01a89ea8bdb00d44e845cd806a1d121fdc03512490dd601a8716810700d404141539962040417c8b8682a3056c08e40f5806a1cbc1ba85f1153d010601a80890e620e141f883f907f618dc08f80410bc617b2044c10f0112148c39a4089806a123c39d85cd0e5617ac08783af0dbe0eac24588eb0be60f1423286f916ba1c3425680b50e2a17ec0ca86230e861bac33d869f07220e340a8815304b60d4404480f5133200f408c45cd8576123c39d810f11d6173438945f3806a0ebc1d688eb16da23ba2f6c509145e0ffa2e6c03507f60ebc2f389530ce2039a291c0350e620eac1d7848f11d61cec2f18522801b25d400645078a0e0032212c425001916a6548800c8b4f27bc00641c7838e00320e6c1cd00191696636800c8b472f2c006458392f20032144c2890019157e38d800c8ab7288c006416f82de00322acc9a30019155e5e2800c82e705cc0064555919200322a9cae3001910fe21f800c8a9f2cdc00644ed89da00322a6c9c1001915263b3800c8a7b2d84006453b97160032176c2ed001911c6238800c8087010c00645359286003228fca270019146e5d3800c8a33326c00643dd87ba0032148c2910019144e4e2800c89c72ef400644bf986a0032241cc03001911de334800c8837106c006445997da003221acb75001910a621a800c884f28540064415959a00321fbc3f700191046618800c880330b400643d78852003211ac23500190d7e1af800c87a32c9c00643cf970200321e5cb5700190e864ed800c873b1a040064395947e00321c3cb6b00190dee5a0800c86cb2d8c006431d936a0032186ca2100190a86574800c85072b94006424594a6003211ccad1001908de56e800c846724e4006422f921e0032113c6c90019085e2a4800c84231b74006420f94fe0032106ca410019082e34c800c840f1ca400641fd842200320c8c20b001905762a9800c82b7081c0064159841e00320abc3cb001904fe2d4800c8277168c00641378b4a003209ac53d001904ce106800c823b156400641118aaa003207bc53b0019032e29a800c8167)) (q (ReplayFast.packedGroup 6 0x115208cc005023115b6002856c8a670014299425d800a0972142c00505090176002805c82430014090469d800a23b22bec0050af91a5e00289048ceb00145a5466d800a19d2331c005194112060028480868f00141a3465f800a2cba329c005163d189e002869c8983001426043ed800a0fb230fc0050cd917e60028a588b7700143784075800a01d2284c00512b113e6002879c894304e442942c189420b0433f87dc890706ec2944369800e00440fd42c18906128431485d30bc2275c40d83310842075c16e88bb0c1e17e42e585d306d2226c3df8837109a031416083750d7d12a6030813313560f321b4c6090c16172c2eb82f70aaa0da42d684a7826614d2250c6290842183430585d30bc2004c00a83830a89120e21081e703e218a4306860b0ba62da41c18013076e1f72238c08112d1109609c87e28843174c2f08a470c1a182c2e985e100260054005841f8756152a1f5c4d908cd0fa64338013002a002c02042dd8c16183462d85d30bc22da431382dc87cb052407343e1802a31721ecc4a118510d9625384a90bbd0a4e06b833306c5091e14986b1124608a20e5c1ab010503fe02881bb025a0e8c07f869480e710e40de8016800b0014458405f82ae0f62002c897000a22a402f848f0f41017e02f88ad000a1214454407183e20592037c4f9010631fc21c83e080bf007403b82150fbe056c23b83bf0dbd010e2f485ef02ae11c4065822f08f210941b285470a96111c2098014800b22c400288b700be107c21085e7112e032c1dd85450af2010c45c85fb17821d2448c861f092212b425c87a116b61f02021c8970776082c065805f07d60fa41f2807300e201bc2448491048e1e84349839d08ee010c0e5441d8c6e197a1efc1bb025107e62208a7280bf22c402f881d112e071e3c083bb041610fc1ef83d903e207e406f8be480bf001445b83eb07d20f94039807100de225c3ef8acf0a0e032c10589f9142212b426684c303ae07b40f1872f0ffe1b7c2b5856f088a138c3a1805f107103b606589f8812f055c23c40218a52025c2924005912e0084002881c804300842848865083e107400e8039005e22b445c88390b760d44242874f0e9a22a436986f501da198c3d0402180421a5c454865300421a5c454850910ca039406980410906071c4584483826a107c24180b3107207fc3a5831f109d1a5e284813910c9008601088a9091e1e8445c83eb07d20f94039807100de1a5c39482ad05561b7c0238485048e055c23c822f07be13f41dc872e8e5322e401088a90d2e18242f285df019622c234bc3eb07d20f94039807100de12141238157088e08bc397867f11610086010866381be194e21f88b080430fac1f483e500e601c403787a10922133c56785070f020082284c00506562072229c1bb0a5d10c61ab845284b7096c218435b8c02242a130c60704c106de303835a80cf0e14033411f8606047a08ac1b70ca501ee03d811489cb142427244e18a121382296c5090cc510ee284843a8a0b142428245038a12140a00bc52d002d149e29380168a5714ac00b45298a52005a292c525002d14be2978016837306e400b41bd837a005a0d2c1a5002d06a60d48016835706ac00b44f389e6005a262c4c5002d130e2618016837706ec00b4437886e005a21cc439002d13e627c80168a3b147400b44fb89f6005a27ac4f5002d13de27b80168a2b145400b44cd899a005a26ac4d5002d134e2698016886710cc00b44d189a2005a0d8c1b1002d06ce0d9801689af135c00b44cf899e005a32bc657002d196e32d8016836b06d400b465d8cba005a1fdc4171641081e0ab822e800b1f7c44b88b1040e001428388a8800b001444b8207091a005c39584850e5206ec45686971171081e44b88b10cfe00141fd88a90e821cbc10388b9091e1e8439487388e83225c45883fb1152131439cc48d002d19fe2f0858d04890fee2f080cb04160eec50884d90992078c3b380130dbd001645885e10196225c4328005002e12443d083fb091a22a41dd801f09b213243b3801287f7225c4328005002e22c4283848d115100164588897000a195c1fd40059162225c00283fb91720fec267850687f704e445440059162032c44b8637141a089c00288a9091e1e841fd867f098a12144568157045e2dfa397c0150026002c36f4729912e014418181bb0e5220e44b1812f063203ac05a897f109d1cae3d0848f091622a445685e3099e00740ab84411296251c61786c10146120c36f471b8baa182c30680528d2700740ab80b28b770d44666455f82220e542b3851286eb0d5c2af428f89221e6200bc0170fcd0a0e1dd8374807b0a3c1438082802f234c44f82830b761f2438d88570c02005c01e886d03da1a4c412829d07321caa38dc03d10da0c5400b46c1803a055c59f4693864e005a2ddc017007a0cb4436416783da179c11c4003853a18044d28c510ac21cdc4888255128a000a08cc601146e242c48e8167050900f608c803c88ab1804299825d11061d0c366862311f6115448f403d91a600f438d87a889b717a411c41198e82005a082c2b317e900f6469803d091e22fc44f85e7002e07b41dd854b0efa176429c84db0e8e119a01ec7c90e5e209405e8283115e22143bd803d107e1d7c486834f069a23fc372873d024100f600b8133020a04643a0803c8233) (ReplayFast.packedGroup 6 0x185434684e2827b001c2f38311126e050409e8c8110020fac1a0468d88460d8c40185d9133e1ff2278c5e70a72078c569899f08821ffa211c7cf053e0b8c40442e983e61c02171c2fb005e04cc0828423079e024214fc29f10061f3c1718362853f1f3c14f879105c720243e487fc853f0a7c24884cf1012122c4028b470ff90a7e07a880d053e1ff43fa8809110e0eec2208b4708ca12b405a8c50853f179c40440f581ea1ff2149c441088a173c2f582a705e61a3416780df129e1a620d1c1e715d503d607a88030fe20a9c3ae4159805e0a4207ac7f10fee0d8c3fe8139101e068c1498159053e1c0406680f510110a7e153880b0f9d0a4e1b187cf0d4e20220d1c36305ea1fdc09c880f09e20a7c1be8c7f06ee0cf414981a3024a0b8c3c28bb30f9d0a7e3fb8363054e04e440785f105ea0ba407c88090bd20a7c51587ce8f0b25cc3e7475389ba19ba239c5e10f090a4607b87528467161c551420f8c6a004426284d31001073e2648a1a80cb248431240118c66182c1fe8039052204ec119864b031208ec0e98011041e073c03284730936133c22641cb8cba20740e583a2903b06f432e83a28aeb30bc62384628a7f14fc2ba85de86d70bdc1b585fd0d2a2a223f5c365095503d630485f10bca0a9c17a82cf05a20a7c0f380f502f703e40bd45f58b1a161c00945a9898a14aa212c2f5054e32e2138c2e304e2020c63f881c82f70bd41538cb6805b03f417a82a7005a16a40bd80df084905ee0bd80fd05ea04a22d4c2f509e21fba28cc133005e0bec4e385f50bb60b942d4870485bf1fac17d88250a321fac08082fb05be2fa46584825826628ea40ec1b9025914663f581010a31202e2f28b16900f17ac3b647ff879a01823f5c8cb0f9222723f3c60706962b0a143c2871955089610281e104491f860228ab28a370144096449b8936140a20dc02b0d010bb617682fb0836012c28d830c8fbf237442c808f10110f1e230840b17b20f1c03c80930bce04bc093892b13c20be408647cd83c6267a3e5c1b90352020a3e4c05108b118f622283ae80bb246431e805c8f8b113c45d82c1151509d62f7872b0c96008413a85288677090c19d47c18872020a3dfc43911411eb6325864f04eb17d42f98275181d1ea60dc8439002d09e613f827900e904d609a815b0d250fde34983f703fe03ac538406980d222823d0c445079d1e76267892a8f03032c508815107f11dee4ae879905fa1e3a3b3c1f314851d66195879885130a241e6474d855a31a23a5c02f0266138c23d87590a3e2f0c2228269007a0f3c5d947478bd6004434d470d868a0a8c53a46dd8dba231c2f588df114e07c41dd86ef8196152a36ec6dd091e1ec236ec6dd11bd01ee54b810100f6264236ec5e900e207c445386a70196056c521870c8d5f244412e40718bd20c04038463d81762b022bec5e3099e18d22a6c16510a6153446387e302ca20842be87a50c7a0d0c1a2883b05f61c2428f88c08c7b0e143b9887d1136230402880cb08b2089c41d8005118a270c40188e70dc21b8c48888fb0aba1dbc505891f03fe03ac0eb80b5024e088c04a82968afb0594410857d10760d14089454d90a62084212834b0a9a044c41d857d9182226c0308157149d153654580cb0f4a15f4303834b0ee621f444d80510d5e22f422c883b000a14cc462874f138618f4401846f11ce244c58a445988b203e42a646af819600740378157074220ea2bec4890a1a22f4545889b003a0e260658693042a11dc0ad83bf0e7507a652787a482cb07a44608389066e032c2f487e3113607c40b282390a961e9420986ae836706cc041438991361f1446080cb0bd207a43f181f102ca08e42a587a5082615f446386dd065621a45cd819507220c7c3708853128a181c1a5863b0b3611ec1ce883b071222f236ec0cb0d5f16642b3839d149d15f646085e90fc607c411c80cb0a96104c0b287a50e9a15f452741cd8b0e07322bec157159608bc3b442658bd2032c0f8854b004600ac180822d0e5e04bc5b882650db9158e2be8bee82cb032c2f481f10602290c549816502b61cea287c31910a513c615389b889b7134c31a43498546181c218830b0d5e126437784f086130f34088425186922c720f4c2510af207a20a5c2a30c020d1412e85330d9a24443a186d70dc2188c184830b071a101424b85630a1e052c260425184a207a63f188c103d2136a128c251118a163c460425191821d1c41d87e303ea0bcc128813304411d1e44d88c10b2216243b4831b0e8e1d2c0fa85e910a618043a6862109161cdc45e80cb06ea2b2c463474d8bd2176c15682ab14861cea3a3c8c10e8e1d2e3d287e303ea0144180825104511d1e00e8a4e8e8300740ab89ae8e7306ac0de80828e670d44089472f819607c42f486a70e662622395c5ef09ee193a253c4b90ac111ee01784a680df040403b815708f607f4037419780f2065a0a9c10105f206ec0968153009a17f452547298886130c40c46f5854e00bc2ef46f18bde1b7e30888508b4f007422080968943156c2d344558582178462984cf0e2a2d92210c66b00e90b7621287d685830b7416086290bc2182c30688bb07d2091443142dd91760b0421082dd08aa128409c8820894307c421244559176108416e860f03ae12841a58a0b027223fc3f186e503da2e6c1c54005800a))))) (q (q (q (ReplayFast.packedGroup 6 0x122c24788231042206c21784cf08a1119e2f184cf167617bc27b8657125e0f4c292442f9036123c410848b10461244217881508ce20b432d84310c22184c40f84cd1489119e415848f1042122c4118441103612442fd88270e52206425684cd1542207c39b8537128a0d7a217c4910916208c2478821103610bc3db84d108a110be40d848f1042122c411845108ce20b4415848f1042122c4118441092212b426184cd1542207c3a186eb14a228041a8881310220abc30b85f7085d119e24788210916208c40d84910bde13dc55a892e88a32d1c413442f90be209a204c42f00bd1006254813308010f26065855e865f18541b3864c862b0c5402f43238646017a174c4b903322bd2107c20f0c9d01ce039870e851f0cbc02f421188821a820d9cb0710b106960d281b28257218c07685e70c66161c2c68867088604ac105886282570d642a1846680af04a402b812a828318b40a08862827b176422283c90a8d003e09e833110c60a3c007414190de178c0ce400f82821c6c19885e309ba15f44378729001d050617483310bc6137410881410c6a21bc1dd85870b1a1a1443342e986620a3e2f1862d033a21ba108c0d9051d051e17687dc8283178c2ea860b0c1a0294233413d866221a2081c489117903d62fb81408183181c1ba405f81ea1fcc09e880305d21fc414d810300be20342fd87fd090a2014060890d0d7e23fc48889450e7a2a8422881470a6208441af847507ed0d8e0c8877881831ff406087ce80bf03d43f982e90fe204f4401805f0fee0d8c35f89110f9e017c3fb813d10061234247879103761ff408180f50fe60c0c18c84f10a350d8e53e83310f69040e09e88030206203c1b1880d11761ff402f87f706c6203432c813d1006123421840c185d21fc409e880300be1fdc05a80c501821ed42048790886313dc39580730bd90d8e17487f1027a200c02f87f7004a1234247865b09ee120c3c842e9827a200c2428805091e1e443fe801d042a20243e78265026a1c02119c2a306ae181c1858a9d035904f63fe813d0d31081e266845e839317ac1de80e508c9060e25281830a0506761dd851282ff1ce4294852f09f61f0209ec7fd02fe203c09e880d10120eec30485e3070e00e410580cb0f9e08cc174844316521a1209ec8090ffa05fc40780f50fe60a6c02f87f70776172c0eb82bd11fe1cb439e819d095a269431287f50af20d9c57b813d006a1e420cec819088a0ba43e7417f82fe20343fe880907760e1c1198729099212245a3880482ff202407a87f305361ff4065820b13f2075c2bc8a1d0579017e40487fd00be0d8c40187910a822d1c443405f839206742ce8803090a1ff4402817f101e017c103880080bf16744018485100a10c43fe8433076e017a2cec7fd0bce150440c892b0bb2007c3e745418776179c21881c9099a200450b84ad033a203407a87f30af218943a189310d1a082c66b87f0886307240ce848d1006179c24884890ffa1e4440283bb08822d1c59a8465050603643c584e4841f1ea42f941c987fa0fcc0ce83850b32032c3fe89f910060d8c0bf8485101e201401c81570591067610781c90272203c0ce87f5090a20243e788050ffa178406582330ece19c4565420f839204e4407819d0fea183c2188657041e2022218c48d039108c61a782d48393200c40481c901961ff43e789f90c56141a0e4c809033a1fd430781c90bc618d43fe84c909b22f5440041c98ffa0724119880883930fcc1fe84c9088620642cb419d81ea1fcc0ce834505461b8448882d3128a09542a0880f13be098437f859d039208c435986ad0861150607a87f3033a2024065875b0ff2068c40685e1068a0a8c370891105a607fc16a80eb00721a9c2a0803b0ffa275c09d88008d4f00e42a082328b97082c3fe4541984a1ff44028489090a1ca440141a38d5e1b820cec19d0fe2068c40487cf0ffa07c4105451581be0c0447c41a39012200c242880506c604e440785ef091a13dc34787fd033a1fc428a827703462e443e7419d81ea1fcc0ce880d0ff21d6c002419d81ea1fcc1a2854113161ed42e5838d033a1e443fe86f71011172e2a0848d100515062a084c509a6133c40088030272203c40486570c16161c107c5e1041d15062a0880f0f9e172c3fe46998fe21a360e388088b9704e44018507101115062a088030cae03d43f98345071a063429484f7020515063e788090a0e1ff228ac0f511661fca174c1e305d113c635a87f4893704ec32a44738d5a01d2211c539056a177a20cc44309e6191c161888a87d70b0c32343c78b922c8a1b5c3c70a5d0a7e2d08bd684231ff4108880882e70b04239407d81d601f20b7c2a702e503d60b787fd0f9e03d40f9c13306d505be07a87cf005e04cc40482f70a3e0b9a0a0c2b1189d04f62458491100a196c3954103890a201207ac80908460d8c401879101ea110444340f588460d8c40185e7053e0abc0ac80f50c6e0a7c3e7810306e616b423d410388460d8c40185e7053e0abc3e781030ba6172c30c87b3100204cc0b785130a961f6c05183ce8207108c1b1880309c61f3a07ac42306c6200c2f38791053e0abc3e780f505761fdc40785f106ee1854278814103e602242228ad30dbe150409e8b19047a09bc4ee808108321c8c0818ba9093614520a0c7cf053e108c1b18803101e) (q (ReplayFast.packedGroup 6 0x1f545708737122212343ee802d04ba1f4a166c4bd0add005e247848d0ef61e3c3eb832b0fda0c4c3ea83290f86258400b8465081a1f4c1668b24881b12f45508737128a06b427589df0fba166c2ac8b24802f0cac194865b089e12143f285ef09ee005c294840d09ce01cc3ee41b183621f0a3c6c04b025a2f723afc4ad0972118436ec0d90f851a7631e866e84af095c100459d8dca1cf4090cc8d182e04841a7869c8adb31ac3af88ff069e0d34372856c865b0cb43e144658f1a1ec424788df08ca231c3f780cb114e13c44cf4465918e1674232882d05361b7447285810fde1e8447f873d0c4a12b428388a68dbb231c36e84cf114e141c3f747a1857a24340eb80b515fa229a36ec6dd0f1b1e343f74791898a12923c6c8df114e032c00f88c7090a23443a5c71d077e11da39ac3210f85007e2f383bb134e007a38ec01d04291b7624887b08b7b122416f459d8b7a1ec424886dc89c7018409980cb005e138c508859c886b0bec176802f019604cc3a584350f9204141e789888dbb229c2de87ef108e237c36e871d04a221d238ec7c30f62237c232882d091e231c105870583ae13c41408bf68dbb1fbc2de87b111be123c46384d1172e20642ec87cd0c791a9626887c28b7b211c3f788df0f92229a2dcc7cb025e04a40258704898316f42dc8a05057d101e20384c08cdb0a74300841688cb1b743f7423b836a1f0a0e9c1d304750dd632e857c84f713341ba41dd8556313a064c5e70e6a09ec232400183ba0004064461b89021fec03a42f58cae15f216cc0df01a6039404482d8806f110401b405f851a017a14fc6a50e3a0684036829e842b014409a82150ccd0b36153802f0202109429d82cd019a036c30d4271890a0b7a016c2a705ea0b7c0168a3104e228ea24fc1e5093d08c60f1815b044503c607882308a3f19b428f478b8f5e1e1624788c4802b31d43cf4013802a004a3bec83b0ebb123c3ca475b8a6223023acc1f512e61fa23a9c0e501a6186a009c01300161cb6044873083db037c16c405f83da017a35cc7e100bd090e12186b8850f0a1c02f472384861f7a0e6c24303991c5664b805e817f090c05f4471848611c2387c99700bd1c061218b9a807b00f402f43e184860f821b4c24306d112fe25f805e842f085c02f44ed89da017a11ac23500bd1bfe1218a5a8477090c11d45218a42017a37bc84500bd1b5636a805e8de71df402f4573848615ca2a9c55300bd1b7e5d6805e8d6b313402f435d86ba017a334c66900bd1abe4bd805e80c7018c02f424d849a017a035c24300d5166612185988b17162c02f45898b12017a2cbc2430b2d0ce619c805e851b0a3402f41fb848607ea14ac24305290a5e1218296847b090c11e423f848608fa2c8c59100bd164e2c9805e867b090c19e433f84860cfa2c7c58f00bd094e129805e86370c6c02f41eb83d6017a0efc1df00bd07de0fb805e849f093c02f432d865a017a190c32100bd0cce199805e864f0c9c02f434184860d021cfc6c9073e0d8a33dc1f10cf50c265e3830883e707cc450406780ce017a0d3c3030102069c34f46ad88822cec4958c2f07551a9e246883b091220f441b84910f2a1f4c34cc05102ae007409a8215141e199a329c7e50a7a1f72315c3ab08c9180e16f87e515da1f522f2c6030de517462178792825b04b4051812e8507179c2ec8b350505172e0b28820893f174402f4455919e22945a388c4886f195c22a439588ce232a1a3c15707290cd64888255128a127a03fc911128a1e8c31d81ff00fd09f619a805e82ab1e3c0aa87ab0f3e1e64128c2f7086d055600881550a1906fe0cf8251068e09f403a41558f1e05f43d8860902661e7c3d5820b0f42138a008c6530f6200e42e581bf0ca622ec2f280110f4a133c250878f10fe141c3d540118d32172c0df865311761ec42f284850f4e13dc32581550c6a004431541558ca61ec427b85cb037e0cac45d86330ace055234cc5cb066a06fa329c5cb037e05f43ac45cb8cae19743d8850182fa1e620dfc79313ee06fa252c4f30a5110de0f984a486eb10dc29741bf837e0dd42e5863486eb06fc3c7879f0f5616342c385070a021e9451e84f3088e007404b41bf89ae1e34269898d037e18ac2678b830f4a0c643cb829d057e1afc24287a70f3e10c43d886070f1e03dc1eb801d06ea1e520dfc79902fa1ec445d81bf0ca6133c3d28a3d0d1b17bc27b813b0c95194e0df879902fa1ec438a87aa837f1e640be88bb0c5606fc31a462d937a017a0dfc62b0f3205f445d87b102aa13d4280858d0f5505563cc817d0f6214a42928021081e14043d685cf095605dc0aa81be839f178c0e745bf84aa1cdc2df462b898a134c28041f583ea017a2f9c5eb00b1172e16087aa8b3b1104222863d079a0f3c659416782ce017a2b6c73d02410bae33885de84eb13dc13a41ed83da0baa103cc87014a081a2b1c5fb05460d5c3618c090615129e14d84a6882f1604578411d879a0472053c0a701cd07960f2805e82db2f8c61085dd088a110c20b816c8abf00540058013075901962c0806514b915065778a0a80e7196c30984f500e514c624787aa8a3f2d7c2b685ff0ac6194a289c7a7091e22f2278c1ed00bd129628f85548907178c3a944758b362f5a228c485104501ee08085c10b920be45e689ed00f601342fe442f8922) (ReplayFast.packedGroup 6 0xd440ca891d0af21f1a010cc75021e21fc07a85d1014600840bf411789e60fac25540f581a631d424880a3021e21fc41b80a708ca1ccc4318117109a1064543831701e9045e220821118e20ca207ac0f718ea043c0518837014e1194399886310fe00841e540a7821e028c41b80d310fe31d4220849100e617bc27b898310c60b0c08b8a870c22126c0bf834302261742051cc75021e21fc05385d10bd6034c0fc80a303ce278408787dd05e608144fa40a7801e2294051810f10fe31d422084911142179c29c80f508be0ca43d9884d123e23fc39e88fd0af228643ee40a398ea31c4087887f0bee034c63a8441092207e44f08c2f08be1a6c337841b0df217443e187bb09ee13cc2328a87190205640da884d0ec6218a007c0d3021e21fc63a84410922133c2f181f913c230bc22f82c1001e20dc2fb868101ea320429184f316f9003e2488c75021e21fc06984cf0bc607e400782c1088230bc4f080a70a461a6c05185d10c8e13dc27984650bea0dd43998862814f0b0426785e3021e14e4053400f858231d42f1810f10fe110424784910906278c2e8800f01ea20dc399811308ca0d0c32b872a81a7043c43f8c750882124406988a081c717ac07189e081a7179c069423785c21e7c24884ad09861334543823710c62a843a186eb14020bba11bc79f0922130c2668a87095a0b8411b82ef909a0abc07242378f3e26943a18931160e17443ee82a7046d0b863cf84910bae256c58484ad0986134454387c30c2e21344d287430dd624c45008b0710c617443ee823785e22c3a010c10f106e01cc2328c75092208dc01087c2846f170c22084d112b602d407185d10422213417788a08423247c35086be80431244010865d114a01cc23285c318ea110445080d3046e12b42618a870c2e15c4550884d0e6e084441b847b0fb908de2488c750882170c08780730042197445080d302922294232801d185e0bbc42681b5150e13cc23e8575078a079c11b8737042220dc17884010fb908de47e8579047106d624880210cba2294039846505c20cba069c4cd144900862e18c750882124401084cd08be0f04450402180e611942e18c750882124408780d312b607e405a82ef0582213445280210f8606d433780e30a5217442798a87123e15c435f8211046e20da010c0d309220fb454384f3004210f4292440383fa00ea1f6c14900e611940698c75021e03dc170832f079731c4053c17f0882278461780a700b10cbe0878c75029217ec22085c30c2e15ac0fc884d11fa0cbc2e88575160e191c35f84eb128a18e2197cc2f0f8e0f12170cc750e8624c43ee82e10b86185c2b581f9109a08e4583896c85c31f743a1893118ea043c0bf85d1160e02f4426890d06c220da0bfc5eb0941034e2488c7509862a1c26887c3099e12b40398465114a03dc63a84410922043c0698aa10e6e1d0c498817f05321724165c2cb0ba20aa437a884d0d4220da165c329057d034e03988a5003a31d4220810f0bae170c30b884d134a1d0c4988b070ba21f7417e8b0f01a60b2c0c2c15b0a7d041e0c282e1015a041a0bfc01d18ea1104072c85f114101ce248865b02fe13dc0398c7501ca0cbc26184cd150d0cbe32d80210a5217b439c813f0ca10396308868c80e712440bf84f70bde039432d848f07da01cc2e185d50c12184423c832f095a157c26684d5118a172c4298c6f0f850cbe292843307fe1da20bfc48b03aa043c43f817f04be067628387e482ff043c0bf85d10916039442a81d5092212b426884cf0f8631bc467417f8916043c43f81d5038e232a072c10f0922122c32d861506ce1cac0ea83150072196c30a83670e5621fc18c832f1196179c09d83cb033a1bfc0bf40d381a603941d684410bd62cfc15383130ea5025e27b809687db196c21843c9877e102219bc5e710322d1c01685d9088a1c543924329816a02f435289e0854b00740ab822f07910a7e2458491091e043c4298859109a21542f3872907762d1c25684cf09a2133442e87c30026065429b85450af216241408af484c722843f4813504bf122c46541d5891e293a0bcc821121a20ea085c15b03a903860bc80e113c2042a12dc7cb0d3d0686545886e833f133c2f183fe82d7123c3f140758a9a21a2036c4c509a6318200cc7af0b020a043cd875100ba1b8c38f838b072205ac14f874312621af455c80bb156e19f403682e9033e01d412f8263003210b42db406d853e1d0c4988ab90f361d4405d8ab70df61a8c39e86790d7a0a0402e86e307160e440b5871f0b02113c03681a100ea12f45c1825f0982115c124840304b501b614f874312622ae43cd875101762adc38c86bd0502017437183910e3e160409c806d17ae021c12485650b410a7e14087510f360174371838b072205ac38f8581027215ec31289a1054a1e0c30f83ed096a0a7a02ec8fb00b909d6435848510d109761a88a32841f038c3e1405781f2015a00bc0170fc61f740e387e8808711045f1402d87761ca424f4017802e123c3c784850fca00b43e18a5511ea0cdc06b87ed147210943e9402d802e04e423284850fca17bc1c2802d0f8a123427b86570c9609d426284d302762a9a016c149090a005c09c8465070a1fb412e833d0c2a1f942f7848f0f1e123427b87dd005a083c02187e884bb005c24287e5091e1e3c3ab87d90636))) (q (q (ReplayFast.packedGroup 6 0x44c47f890d14ba02d40eb81d9024e088c07582970ede29c4042834d08e60802089c5810dca1c842ce83910aa202342db41058b021b4448886cf0d061b842ce85b711ce0e442a8818e812b160414d81ff02b602541a180af043a250405586cd0d9e0c4435b89190b3a08ac2bd86210c4a09242ff8406815f02d456b890d0f8623fc2ce40a985361b84371891111f627f44a0409591ce244c2ae40758b961f8c460889b01e6032c02d846500721d9c04a80a90ed201d42ab873b08960bac2a640a9918202a427886f28153230402d8465020a22f4054822f039902a644d88c101961d9c02d8465007204ec2ab873b08f620ec113810510fa1dcc46280bf020600143d287cb10a6014415b8291015e02a409340959182226c02d84650cfe09141db8591081e02fc3d2805107c501d602d84650072230403a83d11136032c3b38227020a22f407983850a9a19c42ef83d9089612741e7873b0a9608d41ea83d304620a5c04a84890a4d01d602d84650276226c46080cb0ece03cc01c838502ba056c39d81130ed2112c03a422f8912195a089c0cb048a0edc2078b670a950416460889b01e6032c02d846500720e140ab822f0fc61d9c09a873b07ba01d62ef82b700e903ce02d8465070a185403a40ef80720bec0998519020a01e4025835d0a421cea02dc8c100b603bc2e5405b80b605f2045c3510dd624c43698a1f071a243452e876f0aba022c04e801b02d209640e2842080b7016c2a685fb0fc60b8c41d835101c616cc2da863b13a6281a071c3510bf6287c1cd8c0a80b70e1414c88530fc6016c071870105962084079817d15160b8c41d8351122a287c0ff85b10dc2226c0658911128a1a4c3b782c30c7d03ce1658821118203be2458c750e66044a071c29910a60c8c462405b80b6231414c8853070a1c04191405b9182231414c885300b60c7c410405b8c6e0a6442988c50c1e1f8c2f080f30b0e16343b4889b01961d9c338826f10760d4407188bd092a163c2bc887d0ee60aec2458a1f03321b8437186e703b6076448889450d6e23ec341876f0bca05e42db80ef0d2e1a242cf866b0d66016a137c0cb08f600bc2d6836504de0dcc18840f3918a17843f1829910a6183c165882101e608e40eb8199107610d400887050c85066659e8a5c81e720843f188c50532214c307863710fa1dcc1c28661064618d4256832509221f0c0be81990e4e1b8c374848911f61c4416f8511107605e427783511882297404e80c301e6076433242cb918a0a6418f8852858711bc45e4299870a0c1c03a428b8642214a135c4f708c9044e3f188bd1076055c03040898226043c3ad826b011211943b187c28513044c044c10f01121d6a089c10f0eb60d2c135846481130e14044811310810226248825f04c6228426882a1187a0222135c49104c3097c450823789ee169a089c11310dd084630086e10e6e0e341c5862311fa0a14257850881b31f0c0d780d883f312340f7c8c103cf122445086991195036618180d883730c0c0da41b780a217ec1768841104e0a6c1cc88c106060e140db89650d92129c1458926836f0144176884105360c0c47c812d016a037438982bf139e23fc146873d1745036606c81b591f222820cfc3630d91061602881ef0e26033461141598bae29920a8c4430986118a08ec04d037204ba083c5811362281a07ac3d90f750396135857681c700741a340d39262186a053c5eb0886183437a409b855e1ee203fc4cb0f8501ce2be858d0b0e067a01fc5cf0bb2181c03f402381ba0be401f812f061a008c2e484688043206c2fd829b00421f745d18737122209544a2807311360e6424687c301460c5c4264073801e1e7c14d8ba30e8624c415e81d903ae243400d80b50e6e244445085e700e60fec11c844f016a1874007879f10ee1dac2cc83fd0a6e159c50880a70df2026c344867302921c0c2728493037611ac4a0811c814f056c144815080e7179c4848461078624ac36589e10d22151c62d83cd0ace0542010c81b00e6226c01088ff0e7a1afc4a282551222029c53c832c814f0a6c05183151099028e1ab86c3036e09840d6846f069101ce007879f091a06ec033402185360af40eb890d016a21dc3b58315109a000c256890900420cd439b4021940e15e44c088a0801f043c2488c7510fe1104069800f114a008425684c309a22a1c3e180a310c601cc23280a70ba202f46288aa1109a1d0c30b8931121a0afc41b82990bee0392053c0d3092231d401084c3150e029c29b85e70146218c3ee82fd03e219ec22d854a814f043c43f801d0146218c0398465092231d401084d10f8612b400788a5021e21fc22080a70bd611742e880bd046e2a8464e8836814f029c051886300e611942488c75004213443e180d309862a1c256800f114a043c43f844115420a443a18931036617443ee82fd161e1d4c0f08184814f175c2e482990bb6003c45280a310c601cc232849118ea0084256810f10fe110455087370e8624c416540a3892231d401084d10f86034c2618a87095a003c452810f10fe2284220810f014e119455080a30e8620dc37585f714022134157893c814f179c22085ef09ee260c30886f1020e126a051c3511542246c5284021801e2294069810f10fe31d422080a3106e029c23285fb01ea17442f580e303f21a6c3e1802110c6) (ReplayFast.packedGroup 6 0xde60f08a488043008441b437784d60904161437384d60904497433f847a0cfa1b8c03905490dbe247850086db012c1b3c2930522020a1b2c01310cd0d8e2f480cb0de90cde11e827905610b96247879e843f00e42e98249048a157c0884037806e0cdc2d34175840a014436f821f01fa2dcc0ba82e486bb0904135893a86ab09ac294407d89d601f21a6c6dd0d4a118a1a4c6dd13c10d1e4988c6a868315e42c084f10a8d0cfe12c82a4867b1b7435284608307060c165433b888200dc2d386c1030e0b8e28582e2867311fc19bc18705c5011e02380d5025d0cd612c8708866710cc1dc83e2813310e404c40c181821afa198c2a1010505260a48340865f052419d432982920cf2192c14909c10c860a484e4862f052419f40e9829203a2035c14900d505160a48144828705240a1416382c61f0a187c3330f850c3626b87c280c7018c3e140d581aa1f0a0d7c1af0f850bd626e87c285e30c5c3e142ef86621f0a06bc0d70f850bae31b866085c718dc28242e18c6e16b2165c65508c90b0e32584648563193c23242a58c9a1192150c4fb08c90a7e32d8464827704ec232429989fe119214bc37908c90a4e1b8846485230dbc232428b86fa1192144c37f08c90a0e27e8464827f04fc232427f86ce119213cc36d08c909be322846484c7192423242618c82119212cc37708c9092e32c8464807300e423242498c261192122c61108c909062f78464847b17c423242378c2a11920b6c2b109bd03d615980f4827b179c0b640578b8e04f2003c00700ad08c61d48240845f03bc20040ff860603fa115c1c1161d025e151809680e70b04039422785f616e2112c4450e8d088e2fd863a84370c043974215805e1692103c5e10b45080630c8916805b179c01641dd8bd207720e6c0cb14bd06fe1798224834b17142ad405585da01520cec5eb0dd9066e2ea8292831f178c3ce41698bd20c3a08dc1390009044e0028868820b04345868a60803f0a0c00f40e78536016c0ec88e70dc21b8c48888fb00ba0b54651890c81430a6c02d83450c0202843708211071a2b7c0b486d90d9e0b52050c601068a0a6c488825501ce0b5405089f2810f297447f86e5191a1cf436286bb0536016c14088e704962a3c1a780870a3e1202079ca5d11fe1cf435f825512220a6c1a286010a8227cc47e82d5092e15fc31340ef85be018423583cc81cf025c51c8c4481a712f40628a7d11fe19dc1d2859c80af033c02b4001853a016c3758931037e0afc15e868b0d52006c00040b7834a1f0a044c4f508c9016e02d848f000a043c1c284910916003c0798281016e02242c080d3095a134410d8af481a700145a3819c816f1ca41dd84cf1032046c2ec85dd13f210dc2c3858d07d21192044c491091e001402d800f021e122c39483bb0bce0aec22a88cf09a2133402182a516f5016e248848b016e0224444877f00b61f0c24788cb19a2237445080d3039a1192069ca33174607a41a983550e86066c06940b780b61f0c144832110b1016e2478005021e016c05b84650e661244245800f1196063c08981050946169a05bc05b091e001408780b7092203ba05bc48f000a043c30480be80b7123c002805b016e1194248848b072a003a05bc48f000a016c2f18149021e0aec24887330916003c267884111962cec4f083bd0542039a02dc8890efe065405e848f11ba1244245800f11960734232805b0e86281c5af84b3154210142dd87fb11fe1b941c6839104fe19d202dc6eb12620e341c882c5016e0d540ed805a83d32e8c1408948839b08dc002418f9196178c46e88890efe15b4420800f084e1fa2082c0f30576041422184c308c630bc0c780e716fa13cc465418f84c619ba082c0f3020a044c3e18c3d04c61a72089c7631196210442c84410bee0abc1488206820b134426687c300261d8c07b88cb1082216422085f7187d03ce39480f3020a0cda077c00f091603bc13083370e5204162668bd5002503be00780ef04c203ce2c88589002503be1f983fd0e52165205fc0f301de02fc248848b001e119c60f40bf81e6124423280bf01e603bc19c858f0992110c2f182bb0e66122c2ba8841183e13cc4d640ef86720c8c07740f38c5a03ca05fc339064602fc009859301de03ce3c781670f5503be3e1849105ea03bc23240bf86460ce43e180bf08ca05f4077c763053d02fe2c582f509221e7c3aa87aa815f001424780750021020632b84648067140c0c18081047a0c42018c031006629c43b040ab86721f0a04bc34505a501d6246800480b72e9413c4005812e1f0c44d80bf118201d42f488210bc2231402d846510fa1dcc3f180ab1076001414540ab81de109c0f44097913602fc46080750bd220842f088c50b8e016c232887d0ee6041405587e310a6025c00281d5107603bc3d240ab820a230444d80bf00ea17a441085e1118a171c2e480f30196016c232887d0ee61f8c1138235012e07543d280ef00a21f2c41d829b0b3a02bc3678127128203ac05586af0ede0d0c38740978072025a082c89b1182016c232803909221f8c3d28489117a11dc1df8214817f226c2a688c100ea178402d846500721f8c05f87a50712230403a85e910421f8c2f0805b08ca02fc3d282e310760a6c02880cb044e23142e480f3007221f43b98385117a040c3e58701012a14d42cd810501e2)) (q (ReplayFast.packedGroup 6 0x1fa40f7848d008b1fa403482ef063218cc317885900a601143d5848f1182003c24588cb13c211041eb86c0808b00f441382ed060606ec420835700f602d4062812f11f22304022836a80f7224c03d88a080a701a4314828f01821eac0c288c10486228424588cb08820ddc2b38052830b01a431487e9030a210417b8337033609e4150813f0d2a072a0c2c2ef01821eac01e8827063222840d986bf122201a41478243090e06144658c870ad2054a060c0690c661fa4176830303760304460818f0a5209ac1508bdd0d2a0d9c1d140c1807a209c177844f018a03020cac3771531054e13583f680d31fa40a980690c160dd40bd815300d2182c0f38374830f1a644504153807a209c46081530eb630dc0dd82ef0fd20c6417683030c6221644208a7d0d7e244445080510a3614a409680eb030e0434361826a82a72304034860b07fa0fd401e88270c6a0bbc19280c50a620306460803d104e06ec24288cb1142054c42087e901fe0d0c449830300f703ac28d406980f623042f18069190e136431a85d50392117a03dc069190e01ec2e285c1018212340c2c4d3114210cc22987ab090e232c13585248093123c24288a10f56232c38e804906650306177803d104e123418c8859032a21040608a7c80f70614420807b032b121424788a11196054c3d5418580d2321c0c288bb0c6a12342694185807a209c177831910b20a742468a7d0d7e244412a8945014501ee248818480d301a43068cd50c6a132461b40698c1a0bbc01e8827098a0dd431a88c1063217042e3885900d22104242848f1142232c03d87aa830b1fa417687aa82df022419b406994fa1afc12a894504660224158839706ce1efc295403d807a21bc034832b11b901a60b788c1007a21bc03487ab11421fa41cf851482df123445087e900d21eac0b780df1182121446580db019a04d4389416f807a21bc03487ab03760bfc0da87e8820b04ec64340d787ae232a034c03d10de0c4c42c806905461244193808f09161cdc465800f091e244412a894502ae2304051837280d321043f4816f007a07cc437403d807a035c1c2806906520e1408281a1000a121446582410fd20aa43ad81c30b8e228458b871c80d301a418f885880d30414002803d030a21041a282a311ce1b8448882d305aa12140ff80eb00d2232a0c2c1050eb6061416f87e8830b04142428004820b1fa40ca87ab030a04142f5800f0916124446589e106ba0dcc1358b3b05b20f541e981bf01c2149a0cac7e9020a037c2f58194830b04142f587e9030a1eac06f8195860207042314185807a00dc06b819503d104160c28105099e2374256803d0502160445087e915ea063428a4185820a1eac0c2800f0916232c0d2c26b0b4d061606b87ab032a041426788dd03d200f2082c10502f712443d541058fd204140bd83b1108105ee18080df0bd6035c2448abf1196216415482cf045607840c2410591ba132426c8c87006e22ec3f4830101be17ac45083b100a200e434c80f712be2dc408240d78fd205ec3d5849102f6035c0d2875b100e2edc352822483930ed445041a5908200f41188585049905ee0e480d7007a1fa40d28231041e17ac0bd85851082093651c885882f70c041678b1703c205ec3894231976a2372107c0050fd20c0406b848d036206d20d2cbb511ba161442c803d005e0692102c57305cd07265da88dd007a0aa442c82a7034b28e4420403d861e0c6c42c87e9007a0694444877f0392048442041c992e617ac15382f30eda0b6410283790daa09344df8bc2824318040d181210a661d0a01ec75b034a22243bf831b10b200f44208345034622841c587e90eb209dc5c8403d83920e140d082890eb61fa401e8a8483931d6c0028a311531070e1c281a1000a123424288a11196055c1358478834b09f446e40d781ae083c3ad419396b2064c444877f034a12dc32f41a596b2064c444877f0a1218920cdc279047a0a920bfc5dd021e0e14247811302fe0ab4155872d0392003a0ccc771077a2fc4450417f80b610ba0bec0cb007208e42cc813b048a04441bb83cc817f0bb43f6409f84f20a7c1d1404191ba1fb4452809f0f5e010424588cf02ae02fc3c241378b8e11243b383ae817f082c10c896e813f229446e87ed003e23143a58485119d010646e80cb114a1a4c467848b0f5d00de46e88a102fe00dc04f88271516133c1c2805b0a020f9c0c78041017e1fa409b80b502f904de54584cf070a016c28083e7031e010405f87e902b60a042f1850b08c611842e780a50aae2c0409b81d7044e0664420417d85020e1402d850102fa23fc37288e7143e0d0c20a884082fb2434162884103ae1c1a05fc2350fd1027e05f88271516133c1c2805b0a021dfc42c818f07ce0d2c02088e70fd2070c37086e30e3a09544a288fb11961f9c55785e51416247c04f846d03b608c416340bf95161c6c267877f104e216405f834b0c0e0a740c783e700821fa402881df09da0c7413b8841071614cc370874f12220954051403782fe00dc0be805b104d00de6698a8b070a00dc0ab801d059105fe45088dd0fd205fc545819b0912232c34c833a83372a2c1d8817d092205fe54585eb099e1c6c0d2817f03361bd20bfca8b0e36133c0bf88cb176a21041bf817d032a0c7c386885886ff0c0406f8051031e10aa1bec741006d) (ReplayFast.packedGroup 6 0x2594028851b062e04b411b827f01fe0ac4150810c809300143f488a10092014e3d5848f04be0694460404990de0a3418189650ef2014435c812d02b61c4a002c03d104e0a6c3f4801b11ba0004444877f00b61eac002859d01a623fc36788c10072243452e80530242228405a80b9018621640288161046e071416b855d01d60d0c093851d0f9604fc16540058fd20014460804900a700f4413805b0f56006c46e829b000222243bf85810b3a061c47f86cf1196243452e80f10172030c0ec866b07de13e43a186eb0f1232342fc4049807a209c02d87ab0036237414d87e9000222243bf859d11fe1b3c01c890d14ba048445080b50172030c42c805102c208dc0e282d70aba03ac1a18127054a011609f87ca800b00f4413801b11ba00043bf80d2800300043f48005009201144374049800a1fa4000803d104e016c2de87aa800b00043f48005004f0bb43d5848b01ae003a002c0050fd2000401e882710de068402d87ab03620bec0294005800200143f48027008b0bb40bd4027807a209c43787e90002016c3d582df09120016000823d007a209c3f4802710de001402d86a50f5606c436e83c7044e0a2c0524027847a0a7c11d827905ee0e8c34a82a10562175c2aa400591821fa400082710eb50006013817b0092000442080050fd2036402240538dba06d2013c0051082000401387ab012a1a9401e8827003623742fd80530e6e1d0c4a28931121a02d412f8441001e24241af4095807a209c01387ab00020014420829b1182272c049c8ff0e7a014e00d8ba311b9009e0d880051082006c46e80010fd2011418182f110b2012436e86a507be23e423080eb004e158c0988162809300044208005008a0bc442c88c1108200141ab803d104e0a6c00d88dd000222243bf85810cda281c4ea835b03b607643a1849902e224c405d815e808b006c46e825d10dd001600287ab09221eac3ad803d104e016c43786a504760a7c294826b04bd0016022804909120012024c0011082011402487e910de006c46e86dd0d4a0f1c4ad8909067a06c4227803d104e22243bf82810b02021c51c88a103b6216401c869901ce02541a1803b0166025c13083d30a4d012602981af0dba0a7c352833d0a5e1fa4181811f11f22f62022c8c1186e011406a87e9090a232c38e88a0808b0114460803d104e210414d801b11ba0004444877f03621fa402e84850d9a232c45089410482070c2ec8692808b2104022803d104e006c00080b5121a23fc39e886f05e21c8a022c86f035e06e43f4400580922282000c03d104e011402d87ab000a01d436e80930002027424488cb078e32e204ec03d104e011402d87ab00020bec3f440018e6a2164022803d000a01d4227882700362374444877f10820d140d188b300020e343a1819281271cd4022800500ea006c46e8859007a209c2278045000a1dfc25689a500021d0a024c8cb0d321fa2002c01b009201141c2841d007a209c022805b0f56001436e86a5078e113c39a885903620124049809d047a1fa4052c2fb13ca173204ec841068a0272049c03d104e016c3d581b1068609bc293809d05120a2c0418093024e0b6c097409d807a209c14e805b00362374444877f1082052c08c40638bf60d6c18586d70e9216bc1114049807a209c00d88dd11121dfc022805b0f5606c400286a50dba0cf4294852f12b613ac205873510b20a74300806300922104052834b013902960448c87047a028609d82a48093011439a8859068a0122031c01b11ba00f4413804500b61eac0d880050d4a1b7439a88590c020a7429484eb0a5e22243bf834300922104031809d955e1d3c4a286eb04ce2b7c1084063831206c4044828b0106018c049876502c5012600d88dd007a209c022805b0e6a2164300829d11121dfc0d188b3071a16fc56f8284800b0114002873510b20124420803d104e016c3d582710fd1025e45080390a5214bc152808908660412024c005007a209c00d88dd11121dfc01b4045865a21ba01bc34500b6180414e80f3023202842bf80c7123e2f8462886bf09620954313401b808a21bc3f4803d104e066c055803d104e0114437805b0f5600dc42c829d0036210445087e90e0e0b7c17d81d7057a23fc37288e7090a0d0c4608709042a133c1f38b84803700dc42c804510de00f40558281104e016c3d588890efe22cc1a287e911421b843718051122223ec04b876f121a29740e280eb016a006c04e812707de1f2c3558256806f1874022886f006e00f4413805b0f561fa40c286430fd20114437803d01560a0430e8037010222ec413805b0f56228402880c101520124460857d0486165c052840f07c5012601e882714fa23fc372848507220124465818d094a321a054c039027603dc152803b06860a5c47387cb01510306022886f0c3a00dc04088bb099e0304002813b032902ae022886f015600f441387e9033701d402d81e70f5502ae055861d008a21bc01b88bb007a209c02d87ab0102066c46084cf031e15f4191858b0b26321c2218089095614a40d4814283371874022886f006e020401e88bb104e016c3d587e91142121401c88cb06ee1c740ab813b08520b24005418590820abc19a40c1898a134c6434045808a197424887ab00a7122446587e9091a014a034c5690ace0e72029c18711810116022817b008a)))) (q (q (q (ReplayFast.packedGroup 6 0x414280805b106221cc14d87d702c608f40eb8359029a158431e8b54847b068c007416782ce01020bac37d02e908b60658105035605642b3812f0b31059e0b3822d0fa6007c41b4239841e1f4a119c1a3106d08b60b38013053608b40eb8231045f075c08281e503ee18f42b084ad12560eac22f4193820a05640c98178845704142b084ad0d5a04820b3c04102ce004c11781d7045508c62fd8416845708c43ca8107045602d42458043107908c62fd829b082d08be009822d834608ae15d802082cf059c02041ed8c3207b20b3c013044e1f740b38579065a281c3a1879f068e20da113c0ed04a6068a112c1dd075507c601782f303e1088e04182a1059505be0bc8365028a05ba000c341000104de09b800084371d2c000421786c600020bec17d000101ce0398000842b0f2400040ef81de0002108c4e30001007e00f800081930324000404380860002016c02d000107760ee800083ef07dc000420f89e20002106c2510001017e02f80008417163c00042098aa60002103c2170001059e0b38000840b1ad400041e583ca000209ec13d000107e640c800083eb2f8c00041f3897e00020f8c22f000107360e6800083df17d400041ed884600020f5c6ef000105ce0b9800081db03b4000405780ae0002095c12b0001079e132800083c70b0400041e188f600020efc729000101be037800083b31e04000407180e200020e5c4590001072610d8000838f1d5400041c58ece00020e1c22d000107060e38000837f12a400041b98cfe00020dbc5350001018603080008197032c00041b5870e00020d9c20d000106b61038000835708e400041a587a200020d1c20b00010686610800080ef01dc000419f8a9e00020cdcb69000100d601a800082d305a400041978dee00020cac26d0001064e3798000831b131c0004189878600020c3ccbb00010616657800082f7284c000417998b600020bacb47000105c61e7800080130024000416f8f7a00020b1ca11000105862c4800082bf161c00041598a9600020a6c1e30001052e1df8000828b164400041318b1a0002097c3c1000104a62a18000824f151400041218db6000208fc1f1000104662f48000821b1784000410987760002082c5e7000103fe0cb866881f30a7c124816e813700042f3844301350366000802f04a20bdc117401381b203e407f801301c7038c04f87dc81c7000406f843e813f000406f80cb0bce284418081f100e2152c04f82ce802714043cc80e30f1e000406585e7142207c4009854b055a027a071c50101c61e3a07fc0f901b203fc080801681ff1e3c00081f1041603fa080c00101be032c2f38a1103e201c438b841e81ff000406585e7142207c417e8bd102b607b439882ad059d03e606c87930fa2000400f881a81ef000400f80cb1422179c1a680f30b9e18f41e6815b07a103ce000801d06061b740d781a702521a7c34a80fb03221042070c00109e20a34181822906da0e8a009c0010196179c0f880e10a96082c1e683c1002617ca078c0010bce092404484c308861faa06dc0010196179c06d40e3800207d401c80cb0bce284425f86b50de60d94124844315ce07741d540e1800200e406585e703e208e42a58111078204ec2cc40db8a960f040be40d9800210bc0e3800e800f0bb417c853d0202001c29d8b3881af180c1b0878e818f1f4441180c71035035621e852a81a7033c07c83de819b0ce423c407d80fa322427440c792e211dc38e802b0149030e1ce80690d2609cc170407d81b6033437c871d0e4900fe0ab894512220d5c0d686c3007e01f2060c1570a9102ee120824905060ac205cc03901ee04ec01d40a580a2029409740ab8fc60bb441d40a596e21a540cf40a1970605e204fc2ab075502763ca805b1021025e11e8154812b04fc1b840938492130c221815116fa050c255407b86061e32031c039048a0282029c43908a5000e14f81bb05f209e41d1823d062e11c411b82af139a000c0b780f902890126135835d01c214a201ec823063e2152013c0890a55006e242889c802709241228012801b08f416182b10f5204fc1448082800708f411b800304b20814188400580221eba001c237067d00063f48001092207e43d5400180021fa4013800300021fa401e882710de016c3d582fb000a006c46e8a3302660d0c1a5800d10b1000e45080010fd200f4413886f00b61eac17d8005034201440244001800a00f441380011082000c02987ab012631aa029c8a10fd20014420806300a5000e002884100a600f4413829b00021fa4001807b0f5631ac35f891104aa2514051831510b101ee00280638036237401e81b70001000e001800f0f55000e420803d104e1fa400d88dd000a014c1c2829b000222243bf830312ca0c5442c8357000601ec0a6806280a7006c46e803d104e22243bf886f0116038c3a18786800b000400d803d0fd20014029886f05ee0a7c04a809f051a1a5418b82a1046e0cda04ac279053e0bdc176823d03561ce4104898f05ce0564159833704d60422029c8a1000a1fa4029801b11ba00f4413805b0f560bec099870703ae19b442c82590019014e45080050fd200f4413805b0f560bec02882df090a2304024cb77009205d4143871301ba089a024c1df03d61c4a002c8a10072014c42088a100920014437829f0fd2006c01e80010606) (ReplayFast.packedGroup 6 0x1d0c498883700ca243424481d7016a22741168247034e1bf40db403180020c0c00f882f01961b740d780f3079a069408881ff045a075c10c812501d620dc4478a5c805b00a4011803904fe004c01687dd046e00e400080cb021203b40d1875f03ae152401a815703ea04f42ee8106805b000408280cb003e0bc410184b90e8624c441b8065121a12240eb80b5113a056403c89e1025e0c82014c041004600a4016803080f30414221820103da05ec1fc402d800200e408280cb003e083c04b82050326090c22182490112130c04984ab00f205dc21e85268053008c014802d014e1f7400081050196083c0c986a70912218c426889d157e01fc1a440a780721f7404bc1050196058c10781f3046a064c10083aa80b702242618528805300a4018c0310fb9012e4a68058806300e400080cb034603942a481e503ee110c1d680cf03e900a601c8001020a032c1818163041e0a340c982290442110c124804b0322056c2ef836701061b241fc80b1015a0a640c540238052008c01880490fda004c02487d70002016c5d181e914661d5c3ec874306a61f74498810903460cf40eb8bf30cc5016e02480010912194a024c001003e03ba018c041000200a402480310002007c07681df028a05845534049800200a4016803181de1f72016c013000204240d1875f03ae07940fb863d006a07d2011c001005202fc0148013005a17ec15d800105f20bb401781050196001c06981bb004600c42bc8a070e6e25140b681fb07560562003c1050002001c024402d80520004082800705f20bb402480d30376008c3ee802d0e1501261768cbe8063000417680da805300c43ec8001003e21da000c001009202f404b80a700b600a40f182110fad00a600080bd03c6084406d81310fba012405e824b000209e4031828f014e0aec0f182110212068c1b483e10d0a0bbc01483e481e304c40af8b64814f000402480bd012e00bc06580f101ea04c40af80a681eb000407a80bc81e3078c10880f0820f08dc09d8183172902f60098107017a1e3c3d78049000207841088237045a05043cb40bd820e02f4094878e817b000408280bc820f004c024800100b6041c09588730fae07841088237045a21240a0c1d70cd904ae08380130922041415d800101b2012407c8279053e018c09581410fb9053e1f081ea8283068c1b483e10dfe0684207802907ca08ec297412b8002012407c8279053e018c0bc81050196049a083c01300b6041c3eb81298092000406581330422083c05c824902dd041e0248001020a09e406c849101f20a7c03180db028a2a9a024c0010092078c108802f02aa124408340a786ca110c053817302fe2052083c1170fb903d60f182110fa2015e0f18057042d03c619587d081b703b43ee4049800204140248501017b03643c740498026000402d802f017a1f5c09981e1047a018410881710ae20d6402481290ee901260178105019603b40938049079902f608280cb01b202f4245800f01861f9205ec0ed001d012607a8178800302f401c8105019600040f18107099e004404081170afa0124098815f079a036c15d805b02560c641778b79011203c415886c70302053a06dc1170fba078c040857d0072032c0b180db034a28240ad808901e20fe405886c681b7078c08280cb02c6047c0d5819f02be05e42218ae7044900060008040817b090405e811701b624cc0084117899e041407681df0372057c1ff40db8022133c0f181050196016459d80db02fe05e40af863506ea050206dc443022d02f61208879067623c204ec20b01da08243ee4001813a20cc05e816701b600040ae881681b7036c04e4167813a20cc1d483a70bf6036c0eb815d102e0a6c5958a5c82bb070443b40db834621da05ec09d09221e6a04ec61d00260aec018815d020e036c000809d0f2a20c43e981d702ce0b1406880bd05e1059e47f873d0196058c0a6863d011616ac0fc400183ae297400087dd03ae297400086bf1222032c0a9838e800323fc39e80cb020a058c0a680010c7a189425681f90115057606d81070062083c3ee81df01c9036e0d181070062004c15d816701b60c140ae87d700b61e7a0aec1a30072032c082816317a205640ad812f0c7a0eac0c383cd02ba0d7410f80ad0bbd061e01c80cb045a044206dc167020e00c414f81a301b5059e0d18107002600c415d8167060a1f740d180390196058c5e8819302b6092422180f10986022461983f882cf068c19687dd053e00e406581630326092422180f10986022433882b109560a4c0a7c0b1028503960fb81e5041e00e406581050a920eb40cb812702f2091409d80e50171041e478808b08821b04021408b801e1e7a018c0410482004c0b3822b006208bc04581d7029e02d4083414f83ae20c42fd81870b0207a41408107029e1cfa0c3c0cb020a0d3435283490b9e11140d083cd030e1522117c0310472022e1198031853608bc1188105034606ac2bc8a070e6e1d0c48880310116218a117c29b019604141178193035605442bc80b5193a281a121c0cb020a1b740a8819284571a9c120801302ce0a6c11582430463075c1184243853617ec0d1824d082e076c431876b06a2039a115c0130536090c0eb81e503ee18f411542438346093436e8242849b181443142438196064c082807f0d21090600981670196)) (q (ReplayFast.packedGroup 6 0x19445280010226006c11b805680370004089803910c620dc14085810ed621dc00d805d010e09ac371871f03b6039c2a8839106860d3c24084750595019602080011036044c39a805790c620dc3b5884d10ee00da023c0190115003e01880210066006400082f1001e0cb440d8041105e0c0c44d8065057e02d412d801a801f00c40108033016e0064000881b00820a7c1c28025001d008600c80210002046c431402180320084452400f801e1e9200cc03100ae011c033801900f2086c0208001022601ec0008113127e12143bb8881006e215203cc0010efa1e2c0008113091e1e643cd8751006e1e5a00cc067006608dc00c821b0e6a0104000811304ea01e403dc485107901e61408581021e00e424287771102021c02e81db0dc61c7c073855107220d0c1a7808d090216dc042859b04450066033800102261cd424780190f3101ce01c80cb04d6055c09b847880cf0004089805b891e1e4c10d8450808f00c402b8033016e00041c2829f008e0104178832d0ba2009402d883a804b00941aa8a3c80b7000406588530f4a023c0ea87371222054a02bc00100ae046c02c821b04e90166000836f0225015e00080310476011c178804300ae1df2023c23b0606014409680470cce05342744057803a01042fd80670b02123c51e86210f2e00fc39b401d8002032c46288530f4a17ec1ab848b117a00740ab83a08087000402188208097032c1af404986060292021c48f0f2600044108385090a031a018c48d000200c43f14035843620da018c48d006100ce01c813f00fd00c60008103000212443d2821b1135000e0038002805b00043f1402990d6086c43140238232047c0d5401f80021432003c0cb0185000e00e80cb02ae15240d54001800e01240218003000200bc08282a700ae004e0f180f0800300bc0f18001020a110c264874502e60acc01183f8800f000c00081050196001c01c8013010201cc02d808900f206a404981b080270004071801f00261f72011c0dd0331004e0038003003e004c1e6803903c604140658163034a04440ad813b0c7a05cc0118179036a04c40168b788047001c01c80030196058c009801f079a06940ad863d020a1324090401f8002007c01a4013800e00e400181e300020414065844102f6004c06f874d03ba18aa009c001000600c40658007007200a4220817b020a078c02c8023002600b41974031820a0bd41a4402d856a0adc37c40298002007c01840078046000c003811700660f343ee8001099e06240c78105019600b401481ab03660e0c0cd402d800204141fe815107f207640ad814d005900ce0008003099e004c0f18105019601640ce83490d5a0ad419740298262057c1f44007800e32fc0038001003e23ca003c00702ea1f72003c003000e0004011801303c6041404f82eb035a00a41f4815f0c6a0cbc17a4029820a132419783488047000c00080290496008c0dd805b00e5008e001832b0052008c01980438fba00d600980030212068c0dc81c7039e0f82019c003049600e400981e3000204140658101003e058c18c82ef079a06b4059806b022210ec139811502760d9c0418b7905320ac2011c0030052092c01c81e30002041406580590656008c019813102be2de42648283017624ac1a486c70526050a019c0390026000c0f18105019618d45a684d916f204ec03181d30aed00c606580c1034500a600180010052133c08b865d037601cc29784a5039e2f6403d87dc805300a465f81750fba00a601180030002007c019813102be23cc000810103c60414065801d00b200a45bc82b90a16053401840338002007c08280cb035606cc0cd838311e600a600080cf003a00a2018c55702b600b61708269024500a634781a705c5008e18c8002800f0004065801d088201e40bd8006802702740014007819600742c180cc800700a4001802d0026001c02482bb00021f7408481490679001e014802d0026012400387ed0faa1f7433681d70345001e01680030052008c01c8001020a032c157809b04b208dc02c852d00c60ac4281803301fa0dea001c0290092008c00082f904f2001c07c829f0376018c1d18179067a00c400180df019100c600082f90092089c07f4007800e00a2016c029044e01243ee4029805a004c01a80430082008c0168031002600a4000801f105e019441b80390002297402581d70f9608b403fc191036d019647f873d011e2132025c0cb02c6000400f8039020a297415f81d7016a08b40c38159036e155c1e683ab01f6087201ac023005a00c40098029057600d43f687dd01da068c2bc81d701a223fc39e8bb9000206ec14f81f900a614a42ea836705420254041403580020c5c07b4031802600b40148023057600c401a80438fae010400087d90eae1f4c3ee810903460cf40eb859d11fe297201ac0310196000401c8079046e041414f81bb04fe018c158809502f20a840a7827b010500b60148023005a01040098043006a1a9c4318a391099010e000858100621f5c140848905d21f943ee86dd008500c611b8039020a032c0b18031045a04ec0a6863d0bbe19c415b817907e216640934031819604440008105003e058c2ab804b079900b60208029004600e4016801300621f7401ac001021203b40d1875f0af2075c312892101a100c6000810f003e0c0c01882030972) (ReplayFast.packedGroup 5 0x3c0018009010200e408681b9063200641b38291037a10e40148213180e07440d58013098a009a014c019010200e40f1810d019602e401d8b7904c616a2004c2ef051e020401c81e3021a00040658033035a1ce418c801905260d9c34a8029001206340af8b79098a02241c9819507f2112c619817280530714035804f01310066040803903c60434158806301122de2002c13500e5000e0008031001e000c08981390fae00040898139000a218a004c14d0011001600081130272043430e80cb038a123c00284850e3a21aa001c00f00321f7408680030002007659287e2803300c400782ef0cba00040f1810d019606b400c81bb060600a40c6815f0376197400e8485150e00d63c8889c8053000406581c500a223e409680e8803300c40078001002231d41778011091e000441d882101421afc0ea803f0a1d003e0078019002d006e0b5878e8033006c01c800f023200c400080cb023e008c0198159082600a418081c900e2056c1d581cd00560062014c0010062003c00d80290226008c08c80cb023e056420984850a2600d41b28069002900d600080390492111c0ee8073002900a601181190196047c0ac8413053e0bf4193817d0d62015c2cc401b801e005c00780010236047c0658165090a123c3bd801b005212ec0f382e48053008c0038a3d00e201f4024401b80520dba00cc25b0612070a007c031001e006400d80350fa600b453e86bf1222121406587e502a61f7201ac01b0032003c0208031006e000441d8485091e20f401a8794806f00dc53e804714fa23fc39e82cc808f23fc39e84bd018a19dc3c183b30af2081a01bc0330002032c089829f0e7200dc44d8047121a1afc47f89110e7a054c2b781d5095a1e9402983310a51011e05a83db170500de000811300661ce414f831501c2214c5c187a518a212b41aa81d480370064007801b0fda00042fd87e312fa1f4a00dc0410002006408d800f0bf6006c089897d1061006e00c800f003600742fd897d106d0076000889a80370064007800100362e8c3a18931003a243441d8485091e20f410d8794803b000405a80491705006e2fd805f003625f43ae401b80022e0c2fd80cb107600743d2890d046a075435f8137128a012a00cc7d11036000402d8820801f00c4007801b0032017402387ed0002044c3eb87d90eae1f4c01b87350fa9017600c801b001e00c419680478fba011c3f6405786ce018a023c0010fc6032c3ec87570fa6017424286cd0043054c3f2401b801e000416e800f00620cb400c87ed0b02281c3e987370536244412a894505e2028c3ea40198fa2003e01880190042003c023810f1036))) (q (q (ReplayFast.packedGroup 4 0x12f40008b8318a2121424780d70f2d002e001800b0033001c3ee400b8006004c106800b003e1f441c2823b053e0092009c059001f003c0454007805e001a007c003001e002a008c20d0fd9003e10685168017083401640078266018406c805505ee0f342e48687037e05c404840038006001c00b4009810200e40f184c5011214a402282c2800f00c400780030656078c08680cb0412047c011819f0262057c0038039010200cc18f823f001200441d581cd0016131404482b1120e303c06a401183c6043457381ee8013047c06582ab0215001e007800300020cac089813910c6003c00080030656044c09c8023000e24fa001c031001e000c00480110fba00c40078003000200240088081004e006401c81e3021a004c186863502be1f5c5bc80af011206c429440198022190c3ee80138002044c3e887d3019629f435f848512220082008c081004e00e40f1810d0066004400c8381181e0a84161813b16f213142944011810200cc0008027021a032c008818d02be044c0138015150e12143e5803480230004089800500f6001418380010226004c24280330002082404080110f96009c0f1886b015201b463080890a5100460898011090e144a009c0010226121401e40098062003c001801300121f72013c1e3021a04c426d40138062) (ReplayFast.packedGroup 3 0x4741f1802b01d1007601780cb0bfa0e8c14a81fd04d200ea007c00f000600bc00281550002123c089401b85de001200ac10d005e0acc1b481730356112c0f7401383f60eac0c24005800600140098003000a002c00b40138022005a005c2a7023200bc09981f102d20bcc03b8a80800b000c00280110002002c089801300221f74008806f1649004e03a87d6802303bc02881ca801700140018147000600141768001001601bc00e400b800a000c003c48d05a2000405540058002005400080070026007c00d80010226001451e40078016000c00880070fd9006601780cb027e100a005c0030016010c00c820d005a)) (q (ReplayFast.packedGroup 2 0x1f5c03a811b00de020400c8009001a1134150874518fe020c009843902960f8a00dc0070006003c00880050fba082c000801103c6043401780cb037206ac10a81b503ca1a041d5817308962d943eb811b0276093c2bb40078006003c002801b00221f7417c801100020a3c00a80070376197400e804d0872) (ReplayFast.packedGroup 1 0x2000c00b801100150006001800f00221f7400d80070006003c008800503c6043400080cb002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h60 h64 h94
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z940 u20 20) u51 51),(R u37 Z1907 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z330 71),Z4087,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1197 56),(R Z2221 u108 108),Z3384⟩,⟨Z529,Z1434,Z2427,Z3722⟩,⟨(R u71 Z745 71),Z1600,(R u56 Z2768 56),(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1018 u116 116),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4108 u36 36) u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3469⟩,⟨Z583,(R u94 Z1534 94),Z2476,Z3828⟩,⟨Z780,(R u94 Z1648 94),(R Z2832 u51 51),Z3949⟩⟩,⟨⟨⟨Z179,(R Z4044 u50 50),Z179,Z179⟩,(R Z1075 u69 69),(R u121 Z2093 121),Z3245⟩,⟨⟨Z456,(R Z4134 u50 50),Z456,Z456⟩,(R (R Z1312 u28 28) u58 58),Z2351,Z3564⟩,⟨Z644,(R u94 Z1552 94),Z2577,Z3878⟩,⟨Z808,Z1755,(R u121 Z2930 121),Z3969⟩⟩,⟨⟨⟨Z285,Z4066,Z285,Z285⟩,(R u7 Z1145 7),(R Z2165 u108 108),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z484,(R Z4160 u51 51),Z484,Z484⟩,Z1379,Z2377,Z3614⟩,⟨(R u94 Z698 94),Z1580,Z2700,Z3905⟩,⟨Z892,(R (R Z1869 u108 108) u116 116),(R u121 Z2977 121),(R Z3989 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,Z1931,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z337 7),(R Z4091 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1210,(R u60 (R u44 Z2229 44) 60),Z3412⟩,⟨Z541,(R Z1469 u30 30),Z2435,Z3754⟩,⟨(R u71 Z751 71),(R (R Z1627 u28 28) u30 30),Z2786,Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4029 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1022 u116 116),(R u101 (R u71 Z2000 71) 101),(R u94 Z3193 94)⟩,⟨⟨(R u65 Z422 65),Z4114,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3491⟩,⟨(R Z595 u108 108),(R u94 Z1538 94),(R Z2484 u108 108),Z3833⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2850,Z3953⟩⟩,⟨⟨⟨Z183,Z4050,Z183,Z183⟩,(R Z1100 u30 30),(R u121 Z2106 121),Z3257⟩,⟨⟨Z462,Z4140,Z462,Z462⟩,(R u94 Z1326 94),Z2361,Z3570⟩,⟨Z652,Z1556,(R Z2590 u116 116),Z3882⟩,⟨(R u1 Z823 1),Z1763,(R u121 Z2934 121),Z3973⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),(R Z2169 u108 108),Z3321⟩,⟨Z491,Z1390,Z2381,Z3618⟩,⟨(R u7 Z710 7),Z1584,(R u101 Z2732 101),Z3914⟩,⟨Z901,(R u37 Z1879 37),(R u121 Z2981 121),(R (R Z3993 u20 20) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u101 Z1936 101),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z366 71),Z4099,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,(R u60 (R u44 Z2242 44) 60),Z3428⟩,⟨Z547,Z1499,(R Z2459 u64 64),Z3762⟩,⟨Z764,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2798,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4035,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),(R Z2033 u36 36),(R u94 Z3203 94)⟩,⟨⟨(R u65 Z430 65),(R Z4120 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1276 121),Z2335,Z3519⟩,⟨Z599,(R u94 Z1542 94),Z2488,Z3861⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u56 (R u52 Z2865 52) 56),Z3959⟩⟩,⟨⟨⟨Z187,Z4055,Z187,Z187⟩,(R u94 Z1117 94),(R u44 Z2118 44),Z3261⟩,⟨⟨Z473,Z4146,Z473,Z473⟩,Z1341,Z2368,Z3577⟩,⟨(R Z675 u30 30),Z1560,Z2632,Z3895⟩,⟨(R u65 Z851 65),Z1817,(R u121 Z2938 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4074 u51 51),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),(R Z2196 u59 59),Z3326⟩,⟨Z512,Z1421,Z2404,Z3665⟩,⟨(R u7 Z720 7),Z1589,(R u101 Z2740 101),Z3920⟩,⟨Z905,(R u101 Z1890 101),(R u121 Z3038 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,Z999,(R u101 Z1940 101),(R u121 Z3150 121)⟩,⟨⟨Z386,(R Z4104 u36 36),Z386,Z386⟩,Z1235,(R u37 Z2291 37),Z3445⟩,⟨(R Z567 u28 28),(R u94 Z1530 94),Z2469,Z3821⟩,⟨Z774,Z1637,(R Z2803 u120 120),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,Z2055,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z446,Z4130,Z446,Z446⟩,Z1282,Z2345,Z3530⟩,⟨(R Z621 u5 5),(R u94 Z1546 94),(R u121 Z2523 121),Z3874⟩,⟨Z802,Z1751,(R u57 Z2924 57),Z3963⟩⟩,⟨⟨⟨Z264,(R Z4059 u50 50),Z264,Z264⟩,(R u7 Z1135 7),Z2152,Z3294⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,(R (R Z1366 u28 28) u59 59),Z2372,Z3593⟩,⟨(R u94 Z688 94),Z1568,(R Z2643 u116 116),(R Z3900 u20 20)⟩,⟨Z869,(R (R Z1865 u108 108) u116 116),(R u121 Z2942 121),(R Z3985 u20 20)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4080 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,(R Z2217 u108 108),Z3337⟩,⟨Z522,Z1426,Z2415,Z3677⟩,⟨(R u71 Z736 71),Z1594,Z2753,Z3924⟩,⟨Z910,(R u101 Z1898 101),Z3105,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u37 Z1912 37),(R u57 Z3116 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4088,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1198 56),Z2222,Z3385⟩,⟨Z535,Z1437,Z2430,Z3732⟩,⟨(R u71 Z746 71),Z1603,(R u56 Z2769 56),(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1019 u116 116),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4109 u36 36) u51 51),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3471⟩,⟨Z586,(R u94 Z1535 94),Z2477,Z3829⟩,⟨Z785,Z1657,Z2843,Z3950⟩⟩,⟨⟨⟨Z180,(R Z4045 u51 51),Z180,Z180⟩,Z1076,(R u121 Z2096 121),Z3246⟩,⟨⟨Z457,(R Z4135 u51 51),Z457,Z457⟩,(R (R Z1313 u30 30) u58 58),Z2356,Z3566⟩,⟨(R Z646 u69 69),Z1553,Z2586,Z3879⟩,⟨Z811,Z1758,(R u121 Z2931 121),Z3970⟩⟩,⟨⟨⟨Z287,(R Z4067 u36 36),Z287,Z287⟩,(R u7 Z1149 7),(R Z2166 u108 108),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z485,(R Z4161 u51 51),Z485,Z485⟩,Z1384,Z2378,Z3615⟩,⟨Z700,Z1581,(R u37 Z2710 37),Z3906⟩,⟨Z894,(R (R Z1870 u108 108) u116 116),(R u121 Z2978 121),(R Z3990 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,(R u101 Z1932 101),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z342 7),(R Z4092 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1213,(R u60 (R u44 Z2233 44) 60),Z3415⟩,⟨Z544,(R Z1470 u30 30),(R u44 Z2436 44),Z3755⟩,⟨Z754,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2788,Z3938⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,Z2011,Z3198⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),Z2325,Z3500⟩,⟨(R Z596 u108 108),(R u94 Z1539 94),Z2485,Z3837⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R Z2855 u120 120),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,(R Z1102 u30 30),(R u121 Z2109 121),Z3258⟩,⟨⟨Z467,(R Z4141 u50 50),Z467,Z467⟩,(R u94 Z1331 94),Z2362,Z3572⟩,⟨Z656,Z1557,(R Z2591 u116 116),Z3883⟩,⟨(R u65 Z840 65),Z1799,(R u121 Z2935 121),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2170,Z3322⟩,⟨Z493,Z1391,Z2382,Z3619⟩,⟨(R u7 Z713 7),Z1585,(R u101 Z2734 101),(R Z3915 u36 36)⟩,⟨Z902,(R u37 Z1880 37),(R u121 Z2982 121),(R (R Z3994 u20 20) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,(R u101 Z1937 101),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1225,(R u44 (R Z2245 u36 36) 44),Z3433⟩,⟨(R u44 Z550 44),(R u94 Z1527 94),Z2463,Z3763⟩,⟨Z768,(R u94 Z1633 94),Z2799,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1049 u5 5),Z2048,(R u94 Z3204 94)⟩,⟨⟨Z436,(R Z4121 u50 50),Z436,Z436⟩,(R u121 Z1277 121),Z2339,Z3521⟩,⟨Z602,(R u94 Z1543 94),(R (R Z2511 u50 50) u51 51),Z3866⟩,⟨Z799,Z1712,(R u56 (R u52 Z2866 52) 56),(R Z3960 u20 20)⟩⟩,⟨⟨⟨Z188,Z4056,Z188,Z188⟩,(R u94 Z1120 94),(R u44 Z2121 44),Z3262⟩,⟨⟨Z476,(R Z4147 u50 50),Z476,Z476⟩,(R (R Z1363 u28 28) u59 59),Z2369,Z3579⟩,⟨(R Z678 u30 30),Z1562,Z2639,Z3896⟩,⟨(R u65 Z854 65),Z1845,(R u121 Z2939 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4077,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),Z2207,Z3327⟩,⟨Z515,Z1422,Z2409,Z3666⟩,⟨(R u7 Z723 7),Z1590,(R u101 Z2742 101),Z3921⟩,⟨Z906,(R u101 Z1891 101),(R u121 Z3039 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4022 u36 36),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u37 (R u7 Z1962 7) 37),Z3155⟩,⟨⟨Z387,(R Z4105 u36 36),Z387,Z387⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3447⟩,⟨Z573,(R u94 Z1531 94),Z2470,Z3823⟩,⟨Z775,Z1639,Z2806,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4041,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1070 u69 69),(R Z2058 u120 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z450,Z4131,Z450,Z450⟩,Z1288,Z2346,Z3531⟩,⟨Z628,(R u94 Z1547 94),(R u121 Z2525 121),Z3875⟩,⟨Z803,Z1752,(R u57 Z2925 57),Z3965⟩⟩,⟨⟨⟨Z267,(R Z4060 u51 51),Z267,Z267⟩,(R u7 Z1137 7),Z2161,Z3300⟩,⟨⟨Z480,(R (R Z4153 u50 50) u51 51),Z480,Z480⟩,Z1373,Z2373,Z3596⟩,⟨(R u94 Z690 94),Z1569,(R Z2644 u116 116),Z3901⟩,⟨Z881,(R Z1866 u108 108),(R u121 Z2943 121),(R Z3986 u20 20)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1186 56),(R Z2218 u108 108),Z3339⟩,⟨Z523,Z1428,Z2418,Z3691⟩,⟨(R u71 Z739 71),Z1595,(R u56 Z2755 56),Z3925⟩,⟨Z911,(R u101 Z1899 101),(R u57 Z3106 57),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u37 Z1913 37),(R u57 Z3117 57)⟩,⟨⟨Z334,Z4089,Z334,Z334⟩,(R u56 Z1202 56),(R u60 (R u44 Z2226 44) 60),Z3386⟩,⟨Z538,(R Z1443 u124 124),Z2432,Z3746⟩,⟨(R u71 Z748 71),Z1606,Z2773,(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1020 u116 116),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4112 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),(R u101 Z2317 101),Z3472⟩,⟨Z593,(R u94 Z1536 94),(R Z2482 u108 108),Z3830⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),Z2845,Z3951⟩⟩,⟨⟨⟨Z181,Z4048,Z181,Z181⟩,Z1080,(R u121 Z2100 121),Z3247⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2358,Z3568⟩,⟨(R Z647 u69 69),Z1554,(R Z2588 u116 116),Z3880⟩,⟨(R u1 Z814 1),Z1760,(R u121 Z2932 121),Z3971⟩⟩,⟨⟨⟨Z290,Z4068,Z290,Z290⟩,(R u71 Z1161 71),(R Z2167 u108 108),Z3317⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,Z1388,Z2379,Z3616⟩,⟨Z705,Z1582,(R u37 Z2716 37),Z3908⟩,⟨Z897,(R u37 Z1873 37),(R u121 Z2979 121),(R Z3991 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u101 Z1933 101),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z343 7),(R Z4093 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1219,(R u60 (R u44 Z2235 44) 60),Z3424⟩,⟨Z545,(R u94 Z1474 94),(R u44 Z2442 44),Z3756⟩,⟨Z758,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2796,Z3939⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R u56 Z2025 56),(R u94 Z3199 94)⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1271 121),Z2329,Z3501⟩,⟨(R Z597 u108 108),(R u94 Z1540 94),(R Z2486 u108 108),Z3841⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R Z2856 u120 120),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z185,(R Z4053 u36 36),Z185,Z185⟩,(R u94 Z1104 94),Z2112,Z3259⟩,⟨⟨Z469,(R Z4142 u51 51),Z469,Z469⟩,(R u94 Z1333 94),Z2366,Z3574⟩,⟨Z659,Z1558,Z2592,Z3885⟩,⟨(R u65 Z843 65),Z1813,(R u121 Z2936 121),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4072,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),(R u44 Z2171 44),Z3324⟩,⟨Z503,Z1392,Z2388,Z3620⟩,⟨(R u7 Z714 7),Z1586,(R u101 Z2736 101),(R Z3916 u36 36)⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u121 Z3036 121),(R Z3997 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4019,(R u65 Z33 65),(R u65 Z33 65)⟩,Z968,(R u101 Z1938 101),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z368 71),Z4102,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1231 u120 120),Z2276,Z3439⟩,⟨(R u44 Z553 44),(R u94 Z1528 94),Z2464,Z3773⟩,⟨Z770,(R u94 Z1634 94),(R Z2800 u120 120),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,Z2050,Z3205⟩,⟨⟨Z440,(R Z4122 u51 51),Z440,Z440⟩,(R u121 Z1279 121),Z2341,Z3524⟩,⟨Z605,(R u94 Z1544 94),(R u121 Z2516 121),Z3868⟩,⟨Z800,Z1749,(R u56 (R u52 Z2872 52) 56),Z3961⟩⟩,⟨⟨⟨Z189,Z4057,Z189,Z189⟩,Z1125,(R u44 Z2130 44),Z3263⟩,⟨⟨Z477,(R Z4148 u51 51),Z477,Z477⟩,(R (R Z1364 u28 28) u59 59),Z2370,Z3589⟩,⟨(R u94 Z681 94),Z1563,(R Z2641 u116 116),Z3898⟩,⟨Z859,Z1848,(R u121 Z2940 121),(R Z3983 u20 20)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4078,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),Z2209,Z3328⟩,⟨Z519,Z1423,Z2411,Z3668⟩,⟨(R u7 Z725 7),Z1591,(R u101 Z2746 101),Z3922⟩,⟨Z908,(R u101 Z1892 101),(R u121 Z3040 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1004,(R u37 (R u7 Z1971 7) 37),Z3158⟩,⟨⟨(R u1 Z389 1),(R Z4106 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),(R u101 Z2307 101),Z3449⟩,⟨Z575,(R u94 Z1532 94),Z2471,Z3824⟩,⟨Z777,(R u94 Z1644 94),(R u56 Z2808 56),Z3947⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R Z1072 u69 69),(R Z2060 u120 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z452,Z4132,Z452,Z452⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2348,Z3534⟩,⟨Z631,(R u94 Z1550 94),(R u121 Z2529 121),Z3876⟩,⟨Z804,Z1753,(R u57 Z2928 57),Z3967⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4063,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1141 7),Z2162,Z3306⟩,⟨⟨Z481,(R Z4156 u50 50),Z481,Z481⟩,Z1375,Z2374,Z3610⟩,⟨(R u94 Z694 94),Z1571,(R Z2645 u116 116),Z3902⟩,⟨(R (R Z887 u20 20) u50 50),(R Z1867 u116 116),(R u121 Z2944 121),(R (R Z3987 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4085,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1191 56),(R Z2219 u108 108),Z3375⟩,⟨Z525,Z1431,Z2420,Z3710⟩,⟨(R u71 Z740 71),Z1597,Z2762,Z3926⟩,⟨Z915,(R u101 Z1901 101),(R u57 Z3110 57),(R Z4005 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u37 Z1914 37),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z336 7),Z4090,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1209,(R u44 Z2227 44),Z3390⟩,⟨Z540,Z1447,Z2434,Z3752⟩,⟨(R u71 Z749 71),Z1614,Z2784,Z3935⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1021 u116 116),(R u101 (R u71 Z1999 71) 101),Z3192⟩,⟨⟨(R u65 Z421 65),(R Z4113 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3488⟩,⟨(R Z594 u108 108),(R u94 Z1537 94),(R Z2483 u108 108),Z3832⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),Z2847,Z3952⟩⟩,⟨⟨⟨Z182,Z4049,Z182,Z182⟩,(R Z1098 u30 30),(R u121 Z2102 121),Z3256⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,(R u94 Z1320 94),Z2359,Z3569⟩,⟨(R Z651 u69 69),Z1555,(R Z2589 u116 116),Z3881⟩,⟨(R u1 Z817 1),Z1761,(R u121 Z2933 121),Z3972⟩⟩,⟨⟨⟨Z293,Z4069,Z293,Z293⟩,(R u71 Z1163 71),Z2168,Z3319⟩,⟨Z487,Z1389,Z2380,Z3617⟩,⟨(R u7 Z707 7),Z1583,(R u101 Z2729 101),Z3910⟩,⟨Z899,(R u37 Z1876 37),(R u121 Z2980 121),(R Z3992 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u101 Z1934 101),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z365 71),(R Z4094 u51 51),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1220,(R u60 (R u44 Z2239 44) 60),Z3427⟩,⟨Z546,(R u94 Z1475 94),(R u44 Z2448 44),Z3757⟩,⟨Z761,(R (R Z1631 u28 28) u64 64),Z2797,(R Z3940 u20 20)⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,Z1032,(R u56 Z2027 56),(R u94 Z3202 94)⟩,⟨⟨(R u65 Z428 65),Z4118,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1274 121),Z2332,Z3505⟩,⟨(R Z598 u108 108),(R u94 Z1541 94),(R Z2487 u108 108),Z3854⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R u56 (R u52 Z2860 52) 56),Z3958⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,(R u94 Z1107 94),Z2117,Z3260⟩,⟨⟨Z470,Z4145,Z470,Z470⟩,Z1338,Z2367,Z3575⟩,⟨Z663,Z1559,(R Z2593 u116 116),Z3886⟩,⟨(R u65 Z849 65),Z1814,(R u121 Z2937 121),(R Z3980 u20 20)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4073 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),(R u44 Z2177 44),Z3325⟩,⟨Z509,Z1393,Z2392,Z3663⟩,⟨(R u7 Z716 7),Z1588,(R u101 Z2738 101),Z3919⟩,⟨Z904,(R u101 Z1889 101),(R u121 Z3037 121),(R Z3998 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z1939 101),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z369 71),(R Z4103 u36 36),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1232 u120 120),(R u37 Z2285 37),Z3443⟩,⟨(R u44 Z559 44),(R u94 Z1529 94),Z2465,Z3774⟩,⟨Z772,(R u94 Z1635 94),(R Z2802 u120 120),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4038 u36 36),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,Z2052,Z3211⟩,⟨⟨Z443,Z4128,Z443,Z443⟩,(R u121 Z1280 121),Z2343,Z3528⟩,⟨Z609,(R u94 Z1545 94),(R u121 Z2519 121),Z3873⟩,⟨Z801,Z1750,(R (R u56 Z2883 56) u64 64),Z3962⟩⟩,⟨⟨⟨Z190,Z4058,Z190,Z190⟩,Z1129,(R Z2142 u58 58),Z3293⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,(R (R Z1365 u28 28) u59 59),Z2371,Z3591⟩,⟨(R u94 Z684 94),Z1566,(R Z2642 u116 116),(R Z3899 u20 20)⟩,⟨Z864,Z1857,(R u121 Z2941 121),(R Z3984 u20 20)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4079 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1182,Z2214,Z3333⟩,⟨Z520,Z1425,Z2414,Z3670⟩,⟨(R u71 Z733 71),Z1592,Z2748,Z3923⟩,⟨Z909,(R u101 Z1895 101),(R u121 Z3041 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4107 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1244 57),(R u101 Z2310 101),Z3458⟩,⟨Z577,(R u94 Z1533 94),Z2475,Z3827⟩,⟨Z778,(R u94 Z1646 94),(R u56 Z2815 56),(R Z3948 u36 36)⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,(R Z1073 u69 69),(R Z2061 u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z454,Z4133,Z454,Z454⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2349,Z3563⟩,⟨Z635,(R u94 Z1551 94),(R u121 Z2532 121),Z3877⟩,⟨Z805,Z1754,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3968 u36 36)⟩⟩,⟨⟨⟨Z284,Z4064,Z284,Z284⟩,(R u7 Z1143 7),(R Z2164 u108 108),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z482,(R Z4157 u50 50),Z482,Z482⟩,Z1378,Z2376,Z3613⟩,⟨(R u94 Z697 94),Z1574,Z2646,Z3904⟩,⟨Z891,(R (R Z1868 u108 108) u116 116),(R u121 Z2945 121),(R Z3988 u20 20)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,(R Z2220 u108 108),Z3382⟩,⟨Z526,Z1432,Z2424,Z3713⟩,⟨(R u71 Z742 71),Z1598,(R u56 Z2767 56),(R Z3927 u50 50)⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
