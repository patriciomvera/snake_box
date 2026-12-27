import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2484682 : Store4 := (node (node (node (node (node (lf 155653) (lf 35738356211743) (lf 132507057823949) (lf 105564659515436)) (node (lf 17593863946248) (lf 981902380739747986) (lf 8523800663) (lf 126458870415456)) (node (lf 15369347241) (lf 68725718605853) (lf 9408965512754617893054) (lf 15369347241)) (node (lf 132503030833321) (lf 61029808365607) (lf 3244369) (lf 132503030833321))) (node (node (lf 9887797112474236461060) (lf 9371810785588751483038) (lf 62129856946225) (lf 123157516910646)) (node (lf 18143888236557) (lf 4353854988144777773078) (lf 66528373178456) (lf 139654083887216)) (node (lf 1384489) (lf 1826911) (lf 16980385985) (lf 1384489)) (node (lf 531458844581576742) (lf 66528037642343) (lf 3219847) (lf 531458844581576742))) (node (node (lf 1204243) (lf 21878325319) (lf 1007699) (lf 123158187999296)) (node (lf 14966579351) (lf 66526963769429) (lf 8523833435) (lf 14966579351)) (node (lf 129205167038635) (lf 1843297) (lf 3162383) (lf 129205167038635)) (node (lf 136901614297257) (lf 1117024664621465828) (lf 138548666662936) (lf 136901614297257))) (node (node (lf 30238247673875) (lf 62128917192781) (lf 1859795) (lf 117661971955796)) (node (lf 123705863938193) (lf 6376104027) (lf 8389607516) (lf 123705863938193)) (node (lf 16040452263) (lf 7181492323) (lf 3326251) (lf 16040452263)) (node (lf 16980074653) (lf 68727060930667) (lf 94569274638376) (lf 16980074653)))) (node (node (node (lf 1335443) (lf 34638576148527) (lf 69826572574827) (lf 123156845821996)) (node (lf 48380659310600) (lf 50583441154130) (lf 7986667575) (lf 139653010145376)) (node (lf 1368103) (lf 68725987057741) (lf 17114833089) (lf 1368103)) (node (lf 450611) (lf 128108608413863) (lf 3277151) (lf 450611))) (node (node (lf 1433745) (lf 4362584096) (lf 62129722499121) (lf 136351656640566)) (node (lf 2214846491) (lf 8191327264458147414166) (lf 8121024600) (lf 2214846491)) (node (lf 57177826205734) (lf 53332690001951) (lf 16175079617) (lf 57177826205734)) (node (lf 105015642841239) (lf 62129454227497) (lf 94568200896536) (lf 105015642841239))) (node (node (lf 1466515) (lf 181426532859980) (lf 2023669) (lf 136352327729216)) (node (lf 35736342749209) (lf 123709622509781) (lf 114248139091603012690067514) (lf 35736342749209)) (node (lf 59376849494058) (lf 53332555800609) (lf 3293455) (lf 59376849494058)) (node (lf 136901614182553) (lf 7315742819) (lf 100066027552796) (lf 136901614182553))) (node (node (lf 10256777044239291965458) (lf 132506252353741) (lf 16980582645) (lf 131955623329876)) (node (lf 2886000675) (lf 14967087323) (lf 2072813) (lf 2886000675)) (node (lf 62126769446959) (lf 15772475619) (lf 3277119) (lf 62126769446959)) (node (lf 16979959965) (lf 68727060930661) (lf 1376296) (lf 16979959965)))) (node (node (node (lf 1122313) (lf 69823216672799) (lf 69826438291503) (lf 136350985551916)) (node (lf 7969822190145161576584) (lf 119311307530437) (lf 16712130743) (lf 138553766936676)) (node (lf 100616656707747) (lf 68725718491165) (lf 17114734817) (lf 100616656707747)) (node (lf 3959873587) (lf 9076870068535266394278) (lf 3228009) (lf 3959873587))) (node (node (lf 2214731789) (lf 1581241) (lf 16175194349) (lf 116560715481146)) (node (lf 4228112411) (lf 9076798001593970114710) (lf 16711884985) (lf 4228112411)) (node (lf 11342766217) (lf 12913153249393756520478) (lf 3227907) (lf 11342766217)) (node (lf 9076653869361651925142) (lf 132506789404901) (lf 1245208) (lf 9076653869361651925142))) (node (node (lf 14161240211) (lf 15705260236) (lf 2007219) (lf 1753174)) (node (lf 35736342732817) (lf 123709622509721) (lf 17114816731) (lf 35736342732817)) (node (lf 7449485359) (lf 436900847076180000) (lf 3277079) (lf 7449485359)) (node (lf 549473243359494170) (lf 7181459499) (lf 117658213859356) (lf 549473243359494170))) (node (node (lf 118209782161559) (lf 5704933395) (lf 16980549845) (lf 123159664394326)) (node (lf 1400995) (lf 16846151899) (lf 572024230805094462) (lf 1400995)) (node (lf 35737416572945) (lf 57181383442500) (lf 3227975) (lf 35737416572945)) (node (lf 138550948757660) (lf 68727060930605) (lf 125355600674856) (lf 138550948757660)))) (node (node (node (lf 1188972292932182020) (lf 106115691372703) (lf 140203773485287) (lf 105565330604086)) (node (lf 10404369013426501148690) (lf 52232775720983) (lf 16577781975) (lf 138553901154406)) (node (lf 127005875298467) (lf 139103322218709) (lf 16980582625) (lf 127005875298467)) (node (lf 12550824099) (lf 1908841) (lf 3309935) (lf 12550824099))) (node (node (lf 5436088337) (lf 1459221259950268420) (lf 974947) (lf 138550948364346)) (node (lf 6375858207) (lf 48934106603545) (lf 8389615723) (lf 6375858207)) (node (lf 1400875) (lf 123710025162911) (lf 3178761) (lf 1400875)) (node (lf 106115288719529) (lf 132506789404841) (lf 125354526933016) (lf 106115288719529))) (node (node (lf 14295474329) (lf 6241755205) (lf 2023603) (lf 1966192)) (node (lf 53330676293649) (lf 136903762026649) (lf 9372081034554964132026) (lf 53330676293649)) (node (lf 7449600047) (lf 15101321377) (lf 3227943) (lf 7449600047)) (node (lf 12953542813) (lf 16040943787) (lf 131951865233436) (lf 12953542813))) (node (node (lf 819742003801809042) (lf 14295916691) (lf 8121147495) (lf 136353804124246)) (node (lf 15235080355) (lf 1810525) (lf 17114718431) (lf 15235080355)) (node (lf 132503030849709) (lf 9003074085041039229124) (lf 3293515) (lf 132503030849709)) (node (lf 35738356244527) (lf 68726792233005) (lf 138549740404776) (lf 35738356244527))))) (node (node (node (node (lf 286725) (lf 69823350956087) (lf 132507057823917) (lf 1409068)) (node (lf 396334361072549896) (lf 1744981) (lf 8523800631) (lf 131956428636256)) (node (lf 11544101026) (lf 53332555767885) (lf 17114833145) (lf 11544101026)) (node (lf 132503030833297) (lf 61029808136231) (lf 3227987) (lf 132503030833297))) (node (node (lf 9887797121270329483268) (lf 1581121) (lf 62129856913457) (lf 125356540198966)) (node (lf 51129505521691) (lf 119311441649815) (lf 8121139304) (lf 138555109113976)) (node (lf 57727649128487) (lf 53332690034775) (lf 16712081633) (lf 57727649128487)) (node (lf 531458844581576726) (lf 62129454243881) (lf 3277179) (lf 531458844581576726))) (node (node (lf 1812127763) (lf 1753287) (lf 1007667) (lf 125357211287616)) (node (lf 14966841503) (lf 53332287332377) (lf 8523833403) (lf 14966841503)) (node (lf 1053937981860438178) (lf 53332690051161) (lf 3211535) (lf 1053937981860438178)) (node (lf 136901614297241) (lf 1080992019110461608) (lf 139648178307096) (lf 136901614297241))) (node (node (lf 47832447000599) (lf 62128917192721) (lf 1859763) (lf 123159530176596)) (node (lf 106113677861009) (lf 6241869851) (lf 68727664902236) (lf 106113677861009)) (node (lf 16040583343) (lf 15504023779) (lf 3178801) (lf 16040583343)) (node (lf 12953428125) (lf 62129722712109) (lf 100066832859176) (lf 12953428125)))) (node (node (node (lf 1327250) (lf 69823216705591) (lf 69826572574823) (lf 125355869110316)) (node (lf 10268893321) (lf 48384216547396) (lf 17114800375) (lf 126459138850916)) (node (lf 30239724216359) (lf 68725987057693) (lf 17114800369) (lf 30239724216359)) (node (lf 483379) (lf 131407143526599) (lf 3293535) (lf 483379))) (node (node (lf 1433759) (lf 35738289045536) (lf 508967238281003056) (lf 138550679928886)) (node (lf 2214846487) (lf 9076798002144061571222) (lf 16712130777) (lf 2214846487)) (node (lf 468400752277372936) (lf 69825498701855) (lf 1144052860462170336) (lf 468400752277372936)) (node (lf 105015642742935) (lf 66527500738601) (lf 100065759117336) (lf 105015642742935))) (node (node (lf 10403111059) (lf 1794253) (lf 2056437) (lf 138551351017536)) (node (lf 53330676293663) (lf 136903762043093) (lf 17114833147) (lf 53330676293663)) (node (lf 59376849494028) (lf 53332555735073) (lf 3326223) (lf 59376849494028)) (node (lf 864792845495894168) (lf 7315742763) (lf 105563585773596) (lf 864792845495894168))) (node (node (lf 100615582834835) (lf 1728595) (lf 16712114405) (lf 136353669906516)) (node (lf 6644097059) (lf 14832853203) (lf 2089087) (lf 6644097059)) (node (lf 35737416605737) (lf 15504007331) (lf 3326271) (lf 35737416605737)) (node (lf 105565599924380) (lf 62129722662989) (lf 116559507521576) (lf 105565599924380)))) (node (node (node (lf 22541666164741) (lf 96114251522628260181950494) (lf 13503521126143666995246) (lf 138550008840236)) (node (lf 32437673631771) (lf 14564368581) (lf 17114783975) (lf 139653278580836)) (node (lf 127004935774371) (lf 105180088500219139439820828) (lf 17114734785) (lf 127004935774371)) (node (lf 12550856883) (lf 8781695141208057757862) (lf 3309933) (lf 12550856883))) (node (node (lf 2214731785) (lf 1613893) (lf 16175194289) (lf 123157785346106)) (node (lf 6375596059) (lf 1777753) (lf 9187586568371679461560) (lf 6375596059)) (node (lf 15637749927) (lf 12913288357382577635358) (lf 3252619) (lf 15637749927)) (node (lf 9076626847213796245654) (lf 136904835916005) (lf 116558433779736) (lf 9076626847213796245654))) (node (node (lf 10537345171) (lf 6241787981) (lf 2056439) (lf 1835104)) (node (lf 53330676293661) (lf 136903762043033) (lf 17114816699) (lf 53330676293661)) (node (lf 7449468971) (lf 436900847076114464) (lf 3195163) (lf 7449468971)) (node (lf 549471593488007194) (lf 4501501009324950700074) (lf 123155772080156) (lf 549471593488007194))) (node (node (lf 100615985488019) (lf 12470404365078758055954) (lf 16443547861) (lf 125358687682646)) (node (lf 1466531) (lf 14967070875) (lf 572024230804963390) (lf 1466531)) (node (lf 62126769446953) (lf 59380406698052) (lf 3195211) (lf 62126769446953)) (node (lf 138551351410844) (lf 62129722466349) (lf 126455112319016) (lf 138551351410844)))) (node (node (node (lf 92919001391241) (lf 140200686117047) (lf 1144046262788374702) (lf 1490998)) (node (lf 120409073885339) (lf 52232641470487) (lf 16577781943) (lf 139653412798566)) (node (lf 127005875364007) (lf 123709890928797) (lf 16980582593) (lf 127005875364007)) (node (lf 12550824083) (lf 62129454243941) (lf 3342703) (lf 12550824083))) (node (node (lf 5436219409) (lf 125908377247941) (lf 974931) (lf 1572928)) (node (lf 10671579287) (lf 66526963769431) (lf 8389615707) (lf 10671579287)) (node (lf 58826892337187) (lf 140202699612375) (lf 3227913) (lf 58826892337187)) (node (lf 106115288719513) (lf 136904835915945) (lf 126454038577176) (lf 106115288719513))) (node (node (lf 10470228114) (lf 7315628109) (lf 2056419) (lf 2031736)) (node (lf 87046200935750735069642768) (lf 136904298930329) (lf 2072701) (lf 87046200935750735069642768)) (node (lf 12819243183) (lf 8302034753247350751392) (lf 3309863) (lf 12819243183)) (node (lf 16980123835) (lf 9224444023324234498218) (lf 136349911810076) (lf 16980123835))) (node (node (lf 963857191877664914) (lf 14698602707) (lf 8121147479) (lf 138552827412566)) (node (lf 11611218083) (lf 53332555817045) (lf 17114718399) (lf 11611218083)) (node (lf 106114751783081) (lf 1892455) (lf 3342667) (lf 106114751783081)) (node (lf 35738356244511) (lf 110016382146554406048989228) (lf 139649252048936) (lf 35738356244511))))) (node (node (node (node (lf 286739) (lf 69823350956079) (lf 132507057627309) (lf 116559775957036)) (node (lf 48380659310614) (lf 51133264076883) (lf 7986798679) (lf 136354475212896)) (node (lf 15302230178) (lf 68725987057749) (lf 17114833137) (lf 15302230178)) (node (lf 106114751733905) (lf 4353927054535982596166) (lf 3277149) (lf 106114751733905))) (node (node (lf 253969) (lf 35738356162593) (lf 62129856716849) (lf 126456051843126)) (node (lf 50579682598938) (lf 122609976533143) (lf 8121139288) (lf 139654620758136)) (node (lf 57727649128457) (lf 69825498701915) (lf 16712081601) (lf 57727649128457)) (node (lf 531454995955236886) (lf 66527500754985) (lf 85772107743256) (lf 531454995955236886))) (node (node (lf 1237139) (lf 1884359) (lf 811091) (lf 126456722931776)) (node (lf 1318945) (lf 66526426865689) (lf 8255266875) (lf 1318945)) (node (lf 1417261) (lf 53332690051105) (lf 3244303) (lf 1417261)) (node (lf 136902151184553) (lf 1925227) (lf 92369446043676) (lf 136902151184553))) (node (node (lf 47832447049751) (lf 1513262256791060496) (lf 1728691) (lf 125358553464916)) (node (lf 123705863905425) (lf 8255168603) (lf 8389492828) (lf 123705863905425)) (node (lf 35737416622125) (lf 15772459235) (lf 3260721) (lf 35737416622125)) (node (lf 16980123821) (lf 68726792478821) (lf 102265856147496) (lf 16980123821)))) (node (node (node (lf 4630585349) (lf 69823216705583) (lf 69826572574767) (lf 126455380754476)) (node (lf 12416393367) (lf 50583239802948) (lf 16712130791) (lf 131956697071716)) (node (lf 56628540153895) (lf 68725718556749) (lf 17114800353) (lf 56628540153895)) (node (lf 417827) (lf 131407143297191) (lf 3318163) (lf 417827))) (node (node (lf 11678236816) (lf 4362469408) (lf 508967238280806448) (lf 139650191573046)) (node (lf 4228128799) (lf 9076770979996205891734) (lf 16712114393) (lf 4228128799)) (node (lf 57177826205704) (lf 69825364451415) (lf 1144052859925168320) (lf 57177826205704)) (node (lf 7010591510958326464662) (lf 66528037642281) (lf 102264782405656) (lf 7010591510958326464662))) (node (node (lf 12013723795) (lf 1925325) (lf 2007267) (lf 139650862661696)) (node (lf 35736342732825) (lf 119311441764505) (lf 16980598971) (lf 35736342732825)) (node (lf 3288719399) (lf 53332287299617) (lf 3211543) (lf 3288719399)) (node (lf 1531963) (lf 7449960547) (lf 1277980) (lf 1531963))) (node (node (lf 118207768879251) (lf 5839167571) (lf 16712114389) (lf 138552693194836)) (node (lf 6644129827) (lf 14832853147) (lf 69826975096895) (lf 6644129827)) (node (lf 35737416605713) (lf 1876069) (lf 3350935) (lf 35737416605713)) (node (lf 138551351525548) (lf 62129722662957) (lf 117659019165736) (lf 138551351525548)))) (node (node (node (lf 22541666230281) (lf 106115691405495) (lf 132507192090855) (lf 139649520484396)) (node (lf 50031738724379) (lf 9003002018649834406084) (lf 17114783959) (lf 131956831289446)) (node (lf 100617059377319) (lf 123709890978005) (lf 17114603713) (lf 100617059377319)) (node (lf 12282388643) (lf 9076843046387410583718) (lf 3211631) (lf 12282388643))) (node (node (lf 3288473609) (lf 55531042086981) (lf 8892402629997261095088) (lf 126456320278586)) (node (lf 4228112407) (lf 53332287348821) (lf 2056315) (lf 4228112407)) (node (lf 128104447402121) (lf 123710025195735) (lf 3285391) (lf 128104447402121)) (node (lf 9076653869361651826838) (lf 128108608659625) (lf 117657945423896) (lf 9076653869361651826838))) (node (node (lf 14295441555) (lf 7315529805) (lf 2023651) (lf 1867876)) (node (lf 35736342700049) (lf 136904298930389) (lf 16846250171) (lf 35736342700049)) (node (lf 4228243495) (lf 436900846807679008) (lf 3178785) (lf 4228243495)) (node (lf 9224227823600260169882) (lf 16040960235) (lf 125354795368476) (lf 9224227823600260169882))) (node (node (lf 118209782145171) (lf 14430150867) (lf 2023543) (lf 126458199326806)) (node (lf 11476983971) (lf 14698569883) (lf 572024230268092478) (lf 11476983971)) (node (lf 62126769446929) (lf 59380608049220) (lf 3244363) (lf 62126769446929)) (node (lf 1564735) (lf 68726792429645) (lf 131952670539816) (lf 1564735)))) (node (node (node (lf 10201727113) (lf 105015911309487) (lf 1974385) (lf 116560447045686)) (node (lf 981871590655615122) (lf 52232641372183) (lf 16577650871) (lf 136355548954736)) (node (lf 819750800968704162) (lf 139103053717709) (lf 16980517089) (lf 819750800968704162)) (node (lf 837769598262853778) (lf 66527500755045) (lf 3252619) (lf 837769598262853778))) (node (node (lf 14026940553) (lf 14228750533) (lf 974899) (lf 116561118134336)) (node (lf 14966579355) (lf 53332287348761) (lf 8389615675) (lf 14966579355)) (node (lf 10994736874783114616866) (lf 1008928926708973726) (lf 3178765) (lf 10994736874783114616866)) (node (lf 136902151184567) (lf 136904835899561) (lf 131951596797976) (lf 136902151184567))) (node (node (lf 14228357272) (lf 3984911095072614285324) (lf 2056403) (lf 2064508)) (node (lf 123705863954589) (lf 1008925627905638552) (lf 68727664902236) (lf 123705863954589)) (node (lf 11745452199) (lf 6913040483) (lf 3195179) (lf 11745452199)) (node (lf 12550774941) (lf 1941613) (lf 138548935098396) (lf 12550774941))) (node (node (lf 1253401) (lf 14430134419) (lf 8121147447) (lf 139652339056726)) (node (lf 15369314467) (lf 68725987057755) (lf 17114587327) (lf 15369314467)) (node (lf 132503030849705) (lf 61029942616163) (lf 3178833) (lf 132503030849705)) (node (lf 69823350956091) (lf 132507057873125) (lf 100067101294636) (lf 69823350956091))))) (node (node (node (node (lf 141839281831940) (lf 69823350956063) (lf 1957999) (lf 117659287601196)) (node (lf 48380189523976) (lf 414379549934633028) (lf 7986798647) (lf 138553498501216)) (node (lf 15302230184) (lf 53332555767837) (lf 17114833121) (lf 15302230184)) (node (lf 132503030800529) (lf 4353927054535982596134) (lf 3211615) (lf 132503030800529))) (node (node (lf 148437157003280) (lf 4362584112) (lf 62129722695729) (lf 131953610063926)) (node (lf 50579682598924) (lf 9076798002144061571270) (lf 66528373178456) (lf 139654889193596)) (node (lf 26391030841352) (lf 69825498701911) (lf 16711950529) (lf 26391030841352)) (node (lf 105015777091751) (lf 66528037642341) (lf 92369177608216) (lf 105015777091751))) (node (node (lf 1269907) (lf 876621) (lf 549504032302579762) (lf 131954281152576)) (node (lf 35736342749213) (lf 66526963769369) (lf 8255135803) (lf 35736342749213)) (node (lf 26391299309580) (lf 53332690018337) (lf 3260687) (lf 26391299309580)) (node (lf 136902151184537) (lf 7449976939) (lf 94568469331996) (lf 136902151184537))) (node (node (lf 10256777031044749778962) (lf 1513271052884082704) (lf 9224480056518695862450) (lf 126458065109076)) (node (lf 1335331) (lf 6376087579) (lf 2072827) (lf 1335331)) (node (lf 35737416622121) (lf 15369789603) (lf 3326257) (lf 35737416622121)) (node (lf 16980123805) (lf 68726792478765) (lf 105564391079976) (lf 16980123805)))) (node (node (node (lf 4630618117) (lf 69823216705567) (lf 69826438324327) (lf 131952938975276)) (node (lf 14563877015) (lf 50583441154116) (lf 16712130775) (lf 136354743648356)) (node (lf 10847144907794660253730) (lf 68725718556701) (lf 17114800321) (lf 10847144907794660253730)) (node (lf 417811) (lf 9076870068535266394310) (lf 3342687) (lf 417811))) (node (node (lf 1187857) (lf 1581247) (lf 508967238012370992) (lf 1523770)) (node (lf 6375612447) (lf 9076798002144061472918) (lf 16712016089) (lf 6375612447)) (node (lf 11879653543) (lf 69825364418591) (lf 3187075) (lf 11879653543)) (node (lf 9076653869361651925158) (lf 13282160193960349040680) (lf 105563317338136) (lf 9076653869361651925158))) (node (node (lf 14161207443) (lf 1925339) (lf 2007251) (lf 1736788)) (node (lf 53328528777241) (lf 136904298930391) (lf 17114816747) (lf 53328528777241)) (node (lf 4228259887) (lf 436900847076180048) (lf 3227927) (lf 4228259887)) (node (lf 549473243359494186) (lf 7449960491) (lf 116558702215196) (lf 549473243359494186))) (node (node (lf 100615985504407) (lf 6107603027) (lf 16980549861) (lf 139652204838996)) (node (lf 1368227) (lf 14967070931) (lf 572024230805094494) (lf 1368227)) (node (lf 62126769446957) (lf 59380608049250) (lf 3227973) (lf 62126769446957)) (node (lf 138551351525532) (lf 68727060930637) (lf 123156577386536) (lf 138551351525532)))) (node (node (node (lf 1188963496839159812) (lf 106115691372719) (lf 140203907735783) (lf 102266795671606)) (node (lf 10404368998033204142098) (lf 1761367) (lf 17114783927) (lf 136354877866086)) (node (lf 127005875314855) (lf 123709890928845) (lf 16980582641) (lf 127005875314855)) (node (lf 12282388627) (lf 9076870068535266164902) (lf 3285391) (lf 12282388627))) (node (node (lf 3288604689) (lf 55531042021381) (lf 1007735) (lf 131953878499386)) (node (lf 6375596055) (lf 66526426882133) (lf 8523849851) (lf 6375596055)) (node (lf 8560118009301034123400) (lf 140202833862871) (lf 3350935) (lf 8560118009301034123400)) (node (lf 9076653868811560468630) (lf 136905372803303) (lf 123155503644696) (lf 9076653868811560468630))) (node (node (lf 14295474323) (lf 5436448781) (lf 2023635) (lf 1884262)) (node (lf 53330676293657) (lf 123709622493337) (lf 16846119099) (lf 53330676293657)) (node (lf 7449468967) (lf 436899747296051232) (lf 3277089) (lf 7449468967)) (node (lf 12953542829) (lf 16846282987) (lf 126454307012636) (lf 12953542829))) (node (node (lf 118209782210711) (lf 14698586323) (lf 8523817079) (lf 131955757547606)) (node (lf 12013854883) (lf 9224371956933029675162) (lf 572022031244836926) (lf 12013854883)) (node (lf 91882494582086001678942224) (lf 128108474425541) (lf 3260747) (lf 91882494582086001678942224)) (node (lf 35738356244535) (lf 68726792429613) (lf 136350717116456) (lf 35738356244535)))) (node (node (node (lf 42334217674757) (lf 140200551866551) (lf 62129856946281) (lf 117659958689846)) (node (lf 1286173) (lf 4353854988144777773126) (lf 2039929) (lf 138554572243056)) (node (lf 1035923583082487970) (lf 139103053717661) (lf 16980517057) (lf 1035923583082487970)) (node (lf 1499191) (lf 57731273498665) (lf 3187075) (lf 1499191))) (node (node (lf 14027202705) (lf 15302492357) (lf 1007715) (lf 117660629778496)) (node (lf 12819095703) (lf 66526426882073) (lf 8523833451) (lf 12819095703)) (node (lf 10994736881380318601250) (lf 1144037465621479582) (lf 3195149) (lf 10994736881380318601250)) (node (lf 101717107875993) (lf 136905372803241) (lf 136349643374616) (lf 101717107875993))) (node (node (lf 1237015) (lf 1712209) (lf 2056371) (lf 2080894)) (node (lf 106113677910169) (lf 1794139) (lf 8389607532) (lf 106113677910169)) (node (lf 12819226791) (lf 7181475939) (lf 3309867) (lf 12819226791)) (node (lf 16980074669) (lf 62129722712165) (lf 139648446742556) (lf 16980074669))) (node (node (lf 48930482233367) (lf 14698569875) (lf 8523800679) (lf 125359358771296)) (node (lf 15369347235) (lf 68725718605909) (lf 140204578693311) (lf 15369347235)) (node (lf 97318390276241) (lf 61029942616103) (lf 3211601) (lf 97318390276241)) (node (lf 35738356211759) (lf 132507057873069) (lf 102266124582956) (lf 35738356211759))))))
set_option maxRecDepth 524288 in
private def p2484682 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2240ac20f09e5204e0fe877490231b5c2e7480f832a002a406c1e50c75202e0fe862e901318bc403c1fd045101de03b82ac900b035c1164803840a081c2a24801898607f439947ff80be021a3fec0d7019a174a03bc077067e0a9a3fdc2c30ee51fe60af811e8fef130c39947f5898615c23f9c38f072a058420d47f1871e0584077811c8fdf0bec181857a8fdb07f411347eb83fa1fa60b982268e671204399457188fe102c27842418a8a15c412047e783ca18423f2c27105111f8e1e78599804e166420947e184c21ba23efc0970a9a019a3eec16b044d1f6e13e800a8fb3123424786748faf120c0d047cb8616034c05247c58cfe0eac2f7473982d20f8437446af8a6e163a15fc6af0ce20afc2db471789ae0bda367c6cf0b61168e32982c70b61168615482ab093209122cfc4730b3b0d94233418f8326087c38b418d833606640054007831a063c00345918232002a2c6c5f107d217d22c5c189034515b60c481a087270e4c22a83968ad715b42b545678ada159a2b0c56d0ac109262c68248804f163401345838b1a162a139c59d04e515e62ce85908ab316742ac454f8b3a153a2b8c59d0ae115262d087388a7f168429f45418b3e1502264c5a3099109ce2c18272849315e412440278a92009a2a0c541004d15162a280268e7b0e7c35e46ad88f21bc22cac1910e7905ee0dc817a8ae71f1435645558aaa15cc2ca459788160d741c345958b9a0c3c3e4457383ae18ea2a3c547004d060e18287ca82f3060c0bc802c8acb092420985730b4216522abc5650b2e155a2aec47b0de5154e2d085530aba025c002813c8fab127403b81b08fa701c415447d1875a1d1a3e7c3ad09511f3623c83a109411f2e16087a881ef03dc23347c98e2218ba197c32f065a1ba22aac1e30c750abe157802688af0b0432942af8a82167c2aa42a98552115c15745478b2e151a3e3c2c1058a16da3e2c2c1056e19c23e1c47b08fa187a3e0c06d05551efe3d6865e8e8b1d1427047bd8742195a175c2eb05d20a9a10bc219042e00b23ddc7b30cb11c262f483a50cad06160c287088e2701ac38947b984da0a223dbc3f109c91ed61fb83f10d191ece1d684a28f6301c408b875a8f5f10ec14447ad896e13823cfc3630f3d1eae144843b09491ea6252843709c11d2602f832105551126224844d0e911e9e25b84f28adf16742b747a588f60e9c25047a3822e0e4427d81ae8f430aec23d84a48c030fc4300453b8b3a14ea3cfc493082e0e3a3cec49306d6119a22cc1b908b11e6e15682af04f60cfa3ccc69b090e18b23cbc67d091218b23cac52d08d212ca3c9c4bd0f230c2c270457b8af609223c7c26d0f091e3616180888f1704240db4789831206923c3c1f5036d1e1618282888f030efc1de87810d411e0e08886e68f030fa4349477f87d2137a2a1c543004d1df61d384a88ef7045c0d747798a321a223bbc075036515d62ba82488eeb03341144773860e0a223b8c07105591dbe08481288edb0b0c3b5c0d701091da60b5822c8ecf05bc116476580e206c23b1c1f5035d1d86119828e8ebf05cc116475d80e206fc0d84585822206ba2bbc5850a6b092429a85768413042c10481a08eb71b540d9475980e206ca3abc3f10d6d1d5624d849d0cce0adc33a475386de14be21f84de813b119c0ea827701760272176c2ed0139099601385410a5e15f41324569804e084c2a385970ad11d4611d82948e9f08ec128474d88ee12923a5c3d708cd05f60be802c8e93045c1ca474788ee128a3a2c44105111d0e205832709e91d0625b84de89ef09b415044f589ee10dc27a473f8986073a387c3050e1d1cf6241820b03451cee13582aa8e7315cc1244737892e06c239ac2c109491cce19384f28e630784351472f843e06c21e5c14702960f2c09f472d8b96016431e472b88fa1292394c6b30c9d1c9e07781368e4b04440d94723860a0fa42724721892212ca38fc0590bb51c7623e84a28e370d8c1bc471988d612ca38bc4d303a91c5625b83f709bd1c4e088800a8e2312f4270470f851a1104270470d87e2052a385c111032a06ca22cc1150e16085c0dac45903691c2e10b81ac82f705ec08a81368e1305ec0164105826e03bc082470784da0a2a382c3370e0712541554701874e128a300c1010c0115362a686ff8b42154a37ec0550df703fc00546f981f61bba37bc1010c051bd62d0855c8de70adc25246f18742128a377c05500151bb6331866f0a1a19aa1c0c38109e11bae10584f28dd3009c12485430b4215ca373c1af036602fc03d46e58406089a371c2d909651b8613a82ac8dbf0c1c06983508dbb09e423346db86c60ed41c846d98176012c03c46d7819a08b236ac0f30da7065c00546d184ee119a367c2bf0ca11b3613a82a68d970c3c270454b83121b1a29cc26b088d006601380190a82167c29c4537804e14dc2a546c7890e1b1a364c6c10ca51b1e08681a08d8b0c54361c31704a11b0606b82288d7311e435c453384fe119a298c1c30b61001e00385330a61129e16084a68d7f0b4c2d8423d847a0de235ec35d06dd1aee11f82948d730e7425146b7897a137a35ac02702ee15042cf85628d6701642e640e1899e134412840dd81c2037401646b18772045c09b40f181e2002a357c2bb058e16d2356c6610576198a355c65305761942354c16f044d) (q (ReplayFast.packedGroup 6 0x15c46944298916197a05dc4290175241e33582750cf1241603a800a9207015c2ed4901822e126c42f47e78fce1a8a47fc0fb0015217e1da885e91fb0ddc36a8186903320642fc48fb8202181247cc69903ce175a442c3950726118c02786e6847b0d8c1c787f3049a0f5411e402986c60b74121838f0fe60f5c1ea888506f10076014801d02f508760c98115043a06ba47bc1930c5d23d6022800a91e7079430146bb892222e413a82cb077a0eec12286cd0d7601da1b7c3e906dd23c61f4862307e204042fe48ef83ce1722089c36b02260e4245cc48f1171161600485848dbb1b7400548b988da22e2151c11709220a8c1c8844d096523b602b800a9137232c44d48eb836602fc0d748e9896e13ba3c1c28108cd1af61f686bc8b0b06543c1407b832a1612025c04b00f5088608b8391035e06cc05f822091cf040430448e588160fa41cd842a882311fc102841109e1238e0ed862e91c3078431748df896e15c246ec66d11b7145c33448d98c7a05bc30248d787e20fa430481010cfd235646a85250a361a7a46ac6470a2e192a468c4490c9a142c32348cd8a46149c32348938c86149434647e18c7e149433b47b98316111a358c1dd0b51172e1f486bc80e701cc00544498a1e149435043d38c821494341438786ba0e6c1c340bb8fc210941e9407b817601ea0e6c195023206ca067c3890489020e04184510776045c22481af036611a4067862f042a07cc07d800b00ea090a067c1cd022e020c22881af077611341c881b3017e08bc110408391a2020c06744fb860e1ee2067c3bb019e045c1c5824307290e2e1c588cc819f045c067408391a2045c04180cf84860e5a041c117032e06bc0fa81b300d602fc02f83bb09660acc27d804f0a46149428b817d0d6200442e580830b6e224c32040838106170c3a585c08107033c041474b896e1e422e5c5a50ba61b042e5404f832e06bc0b184fb0366013c46a874b0835234608b88d10eef065c3bb48cf91aa233c1ca48d588c60da40d784fb08350a8e08b83bb072e0e4415184630365234e07e800a91a30eec2598117119a233e151880f901e06ca466c11707760e541b5800a87b3064c2468363076611ac1ca87f3071e046426a83d908ce0754028800a836b12341dd8449096506b60da81ac84ff062c25e81d084f7134424a827a808f09fc02382f6919712e41f284de919301c424e82cd0dc11ea618582c70f512276180889c86e30a5411983708077053c1ab8351007602e42a248c78452017c3c348c5822e126c0df81ae918706cc232870291830eac251446f88de0de245fc41506d20e423cfc3b10f3d22f623c88bb874a128a45cc2cb096522de1f887408e7308a42b1c1ff040214dc2a085630e720bf4184887d0af605dc45ac4b907ce137a39cc5410ac6138427284b909761ce437483f902ed22ce1dd824491630c141618744915f080c24188ad80c6162a455c1750e730fbc39c48a984ea0b2c247879a914f0bfc37448a589060e54084856c914711b437148a1877a1c6244fc2fd113b12ec270489b89c2137c12d82fd0ae92266113822d10b607fc44bc0d90dd1047624683b30239225624683b30e3121b60b8886c91270334044489183ea08a2447c3050e89223618287ac8d7b0e6c35e488b875204a2444c3e90e81221e1ee8740910b0a44441c6d508cd2206102887f840e1ba243dc3e110f521f60b487390dd221ee25c84de881b103420486e8872f0eec1cb422189f6058c110487980e21dc4154846509fa06c20afc2ab0366057c06182208b2f0e6c2cb46bb84960ba435d487785f21382194c327065215a243ac30509c91f560ca849b023206da3cdc2ad054e030421fc04500f10e162b8843f070914f615482ad0f36119406187d48043150429e802090e705d4116487185460e52434c4bf10d121be136829e90db0364116486b84ea0a52434c4c10dd11f8613187e090cf080c36048658312080c363411d86c60e54077811c90c705cc372486181a608b242fc3630729217602f83210b41216e1008859819608a23c6c0d70f191b3624782cb0d99050e0ae814290af022442ac00d05151b462418854830f11b4368414381ea050a0bec18702f921560c482030345214e05280a70162008c29f85428ec704243b1485180260222427c481064e13ba426c3f706dd04762468395071e058408e484b87e2137a383c2b90e0d21260b986d6908f082c3fb484585861e12421c44f06f1210623b865e907f0c3c3d6483d88fa186a41dc30509c120de28886528e6f0c843d340a983f608a405481d084130644104459382ce0814113457789360dac08c839089bb20dc32743fb841613c2124c3fb0492164a1f5c17107d50c4e2bb8312898f086c39b44c5861a0fbc26e43eb81aa08b213dc27b08cd0dd622084c5098e20a42bd435f86be0dd41f5854890730eac2544837858a12a241ac05f036120ce094878b83ea1e2a418c7c7094920be0698228905b07f43ee482b8a0e1414341426184c20c0c1a74829851209641454827819207ec114482582ce07e41134125824a08b2411c58706612086162874c903f02b405784f2902b130c1958814903b130c106840d09e10dd61af8375046a152240dc40707211fd60fe87f49033079c2e243df881611fc277435f87be0d7c1b7481780be021217dc26f05f6) (ReplayFast.packedGroup 6 0x201411485630c35223e16e85030cb92216000843b124e192c422863c8f0b1e1416e87918a1e18ea3c2c5e905ba143432982dd0a16035c11681730cb11d9606b87668aff150434944ad886e1e42226c6930a821a821e9c8b10cdd0b76000865e854718642438644836b1864244863e82c7135426b8250810f1d94308403d83be1842000c4770002196a00ec7650bf90006241861b08fe195c01e8001090201f423a801d059e25142f681c10776045c25685231109007616e816307760704043803d056613ac03e8475089a0a8c0da862f054a007420e83d3111e235200ec1170eee14b400e88ce889b00f41598481087619c43c2867a85bb058c08b83bb038200f4240847505ba1134228846d0afe198216ec03d05ba0b2c32742dd80fa00f40b182dd0382045c1dd848108ea198433887e1128e035c219c39508c622440d742dd8382045c1dd8475083a00fc3274163810e00f41598001090210ec2f685ef0bf20b2c3c285ea810f11d401e80870a36058c0da862f0c760a960fe86c8836b045c0e0877705460eec0c9838b0afd058e23a803d08d2021c0e083bb00fa045c28b82dd007f0b2c4a38884807b0004241803d0bc600fc28c862b0e8223c406ec5230c4d00fe2418893007a187421d8621058600fc3c2862a807f120c449803d0c3a188428d861901ae260440383070c5e07842e4403d88fe195c01e84ed007d021e00085e8807f00f423a8481000225ec449803f08a211a406e81c1022e06cc02f80870cd224fc34f40878382045c1dd82a3086604dc008864f010e0b0c32940dd8002224c01e803f08d2260a01fc54d0bea17ac2f78517116217e201ec475090200044bd898512fe113422884690bd207040da82a30776045c0418527035e06cc1108163054a23ac06e803d06b60be43d6865c807b00f401f8136930b107423a889309d625fc2288469130a07041dd81170f2a08bc0d749858002260e21d85eb0bde21142fc498185861eba4bfc00110e125ee2f68979848606d2449c47f090600044494973877622e2449c61b0cae11b4438c8710e4217a2438c3bb0bd115361dd872084a70bc4233400184a621c42a6800112e625e431d848311261494313489389021f840de88b911260e644bd897d85f21eb20a0c36909aa05024bdc2cb04ea11b421c837092f321c44b98977886e1dfc32a49758a8219ca4b9c001120718ec28d865c91fb240c005487188ee196c438854d08e6120423f84eb00fa11d44b98527037a1494014867504ea0b2c45c82450d9a01dc17882e911fa0a52014c4730766225445c802892e711fc24184810a9a189430f83b3046308c445c454d8c9e153443882530ff7149c329454d868221c421d87fb0a9a079c2e64871800218ea3b1c2c30b030c143d7457f90e206ca2a6c43b0cba211432940238086025c2a68068800311dc32d80010ca6008c2918659109217343f587410c5e0fc429fc1dd0c0513b62918658804719741298023109217343f588e0863f1204328426782e6222c12bc7630fd1094e23b865a814f21242e640238a2e1962000c2530586193c4b9897505f200042e6831f0cb9000636084ed040e035c2408483045a05ac0b98171014e0d4c12b82670b0215fc2a7853f0002008a4bac47508ee11fc2418253056625cc32d846d01ae10e44ba861b0cae197440385170c5e064c266846706c61954496837092eb11dc24089730cb6035c13a867b0a2e1d7c33b497381ae08b40b588070f5a18bc18589718c0615f60ee85cc8a8310dc3bf425381ae08b42a080d70d8213b41a8825306a915060b8817302ce035c360820709da15041aa857d04cd25be0c981b292db1a5c1df86948dc70eec24681c90dc51c860e087208ebb12740c9875c90e70364439496b874e1d1a213c427044d25a61d3871c85c70b8c455496785fa22aa4b2c3a10e39258e1f784e483a704f40e9496187de257e18884e492bb11041ef495b875225661f4875292af034c3af4955864e1b7a3b2c1df0c5d14ee24e8764802f005c29d854492a70e64251495181b214da490c1911241253e0b686e88faf062410187d6929b0acc252494b8a9205940b6854292931af430149479172090a475c8eb043a00b24a2c2cf0485250e05a8084928319a42de893f91621a0a49ec49b02321f5404681ae92771b443a4c74909e524e624881c30eb124de347869d07d21a8a49ac5f10bf217d42e585f292671a5443286268e6712dc39949318c461a2c4328642925f24bc498868b07461a32498c39f07521a52497c5f10bea0e6c2f9492d8cb20ea432a492b85a6090a30ac6110a1a1852494c43709bd249e326850d0c812496316850d0c41248e35286850a221a72490c20b0fad247e182871082b313cc0ac84ee89c712f427147c184fa1f0248ec2c70e9915462a3855100d10006000801300d2020248dc3f512330c242724917896e232c3a084e107ea245617e86e8922706ec0d842af855e036a40dc1dd0c5d0ffe084881a828305041ff841507b5244604d871690871184421423d891a08f2151c3bb0545020e24d808290fb05d443e423d88d608f2027c49b009d1e8e24b87a28f1f0ad43c74077893a01da151c1c1054506d60e081b4810707040414771893a1dc21cbc48d072d1dde24e877687a723341e9490f81ea047a486c30f0511242e0fb858a9213))) (q (q (ReplayFast.packedGroup 6 0x49416e8505000204840da863c80030f4c01f847900020b7422f85130d29117e01f83d308f21a0416387bd095100fe1e9847d0c3611d409282dd000200fc08b821b037201ec21ec77700150afe0808610807f000416e812500fa11d401f847b0f860afc08b821b037206bc228845f08ca1d8c46b877d0ce500fe092803f08ea19e42448629022e086c0dc80258daa06ba000c63b07a611e432b83d308fa186c16e8001082e04941dc83d300fa11d408b83910b46118c21e865280030f4c23e861b07a601f42d1800108e6074a000c07d07a600042d1865301ae074c092811704ea11d43b1845f0f09000601283d308fa11ec092807d0f860afc33881170ac219cc3be80008ac311d4121885e804b0b74012864b0ac214143234561804a11d41e984790c8a11f430c847b0c7e09d416e864b099611c43b186430c820b1c3be443d81ae1e12109c3b9082e1dcc3e1402587a611e432b865308fa186c06b82c70049074e254802380461962012c125022e1b543c24023874e1952000c0d7024a04840008437087a201411484df09c212b444d88cb029e096c1fb82fd0a9e15ec2b085670ad605dc0128035042602040348023000a074a3c2c475118e02123b9c11704860e4a3b1c3631105049609285e88b030b243a7886a824b1604092851505b9160621d83d30b020b143b18773108a24342e9477385ba04943b985090d0d1dce3b183d30b020b1421d87730b991d8e2c087850ec6194a3c2c7a907a61604162812503ce144c3c247a9824a00040f386a68b03193c1e988d10b0217343d4865291a323441e9812508721604475867f0f8a21340f1860891d70b1c30047a3875619522c0c8d105ba160426587a307a523461e9847911a21a04163870909512356200825091a30b742c084cf09a21d3c225845b07a611f403e88d50c4223442d184a891ab11f430d82c7099e13443a7844b08b612a4468c399089a0de420b84030aee040a2c0c2dd07a604942c08663058e144c3e786688b03160446a82dd024a10dc468867f0a261dfc34148d187a6160416e88d1058e049428988390d19235e23d85130ced234646883d291ab0b741e9858111aa1e8e34387a30d212356284812491a30b1c3e745818b020b723c2c7cf0d3d16061e9847d08f611e423a8581058e1e122c0c4730d0219c42c086208f0b1f3c09285130cb116061b1858086df10e41b7427b86ce119a092c5e90c760f4c46882c5056611f423d8479024a0b7446a864f0ca2195c13d85110cb109ee13a84750a82212432a85cd06c611cc18d886b0f0a08ec233827b099e094246ac5070cb91cbe0c9872e91a30f4c09282dd0952144422648cf882e195a447c47b0ca11e7e12186750f3e19da442c04500b5049609285e88f470b1c41c412587a6194c092863a8d77134c35d412581ae0b1c254812501111e1636a861a8d77064c233469b87a618b623c86568c0320e432a458184ea220a226c3ad0cb10f4e32d803f807e11b42348001089a148c285868907a61a9a226c44d0a1a1602226c03f08d611a422645818ca6223c458803f08da193a27ec64b0b0218f2226c001089a1a9a151c3b70cba08ce4bb8658836b193c4c08658807f000401f8233054606d44c7892685470a8c2878798836b00043008785007e08cc1dd81b5111e136c27e850f110913f6000843b0d7506d631688b90a1e06d2119c2330002197c243c50b0cb108ce4478437093e13f400086010f0a00fc34d86ed09be0f744928487087611d41f883e90e7222841de82b3051608cc38d87818202183239cc6930a1a19fa34dc925090e11d431688d70a1a12cc1dd868089fb223c01f87850242000403e8341116213f4337861d0a161ce44a044fd807e1e14300849f000218b428584fd11d6189c45c8487077625b227ec785007e233c4474433859613f201fc4330a1a1e14285807d111e10dc01f894111aa01f43c284330c02142c447850d007e2504458869b0cce1e042e586648f0300fc3c2807d0866223c458850b0a1a250449483f111f51a6e1dd898306c61b543d1403f8866142c32c8785111e00fc1de8976807f11d403e86010f0a10cc285803f117225ea219c88f0f0a1804000807d087610cc468864d083a149c4c7869b0d772114337469b88ea00fc35d861593161a6a219c88f0f0a127c0008437086619bc45886890a461a8426f83f107d2241430a443380021e1430084750f021a841df8523128e22e4344867d01ae121434d811708651e0600084750f0a1804447822309b6107429682d509661e04494490582021a4a316c62d090e122434d89730cf913f636684fd00f62414370403f8a9a0eec08b803e931f149c2878688931b1434329498b890a19f23bcc98b0ef21a9a4c5c5030a1a1a1a4c4c66f0a0619b24c3c4870cad261620b8390930710dc3bf8664930310ec06b82c30f1a1db442b822910e608b44bfc0b5029e00624bdc657090a194249fc61b09121942475c627091219da46bc2cb05aa19c4244862091ab235c26f473981ae21cc39c88048c030b74287850300022354468864b0c021504321460185ba143c46a87850a06192c00088d10c0224a246ac2dd0a1a142c28188d50d0e1a0c47585410cfd23ae46a82dd0a1a1e1428586830a061a1c49483f111cd235616e850b0cb2223c3c281c1119f0484449c0d710e6) (ReplayFast.packedGroup 6 0x115c071882a836b033c00882c102ab12a4282844c826b14c4067801108fa11ec23a81350c7e18640aa863c826b04d43278531002211f423a80cf0c36055613a847306c601c415586d508ce13fc3ea86ee826b0044067847b08f219843cf8531002205cc23d8671002211ec32340e38f9e004206fc1bf022e1ddc40740cf90820046008865a80531b540d8401781c6037c01640118022000423a85270a1e005c01481d305ba0f4c23140298002004428780290d7e0c7c32f40298022149432c81350002143c23a802908a216c41ac8071045e244a014c1350052000428780170a3611d425983990cba06d40678155090615fa067c50f0a4e01c429e80cf0acd06d6000836f0b7105561b78622826b088c09a844909021f8209ac5270a1e0a8c28d8135000200a400b81b508da0552151c689090219c20aac13502aa12043c7866e82ab055433e41b588ea12cc1cc81b509020dbc34941b586de19ca09ac6a7090219ea014c0010a1e005c28d85250a4e0ecc44a802905a622e42e185c10b6622342db4029912a0ecc23a8135082e00a40da4017838e06f400b40118022196a092c71f0cd5004615186a50c761a6c1518011127e0eec275850b0a061b0c09281c91172186c32e85b50a821a822dac5b50d011ce60ff8169044d1a0634086688d8724fc23a86c303920b4c45046c38a06143428580010b5617042db86810b791a964c3861a8d3718ec008869b090d1a86285850d0d051a6e00882a30a061a6c2f185f90a1a17bc340c4370d02216c26f896709c115062a087388d37004415185030a1a194c0b9861b0cba1a0621b822d0196036411384df09c221ec0ff83ef122919160ef86028bf7045c0df875a85470a8c32d45df82320e522dac43710750a8e008850d00220a8c4bd84750a62070c169824510f115ae2cf874e854715ac2da83b3054516d628180108b03193c15a86508ad7004428184750a62070c45184fd886e194c327883b0cb9049600081250b810046008835888c71e6423f84830c490d661ac865e87170ea43b743598906186a154c1e90bf904d63cb84830902187a00bc5c3090616aa008c00108ea004400b86a50b7e11fc24081bf0d2e1ec433c4017871614c416d846309fa04d42278016826b0b6c27e807103821c841228771055211941ac8939026a024227ec1170a9a114449c446385b625e416e438b8382000423a838b0a620b4c038853d11661c842288939022e091221dc88d0b810e2e0e0847505ba0eec08b841712f224ac1ca839308c606cc035838a871b101c1c6878709e9049e113878b024d08ce029800a8023004432d412b8f5a0c2c38f408781a608b4403816b010d00fe0f081e90c5e20b43084017848a1dc2008c017087600fc2b582db0a46004432685e7119a192c23f8645112a190c496836e8023005c291843b007e15ac16d834108ea08cc2fd87790d4205cc2a08693112a1c6416e8399048a01c43b882a908ca0d6449c8091021200440954233802e10ec01f856b0a460b6c23a847f090216d411986990be61a542a0868b0e320e6412288c909fa199a119c5e9002e10ec291865d0466005c21d803f0ad60b6c44a8523090216d4496865d0b021a3427e86648b03160445c45b585ba19dc33d889512e915ae00085c303a6170424085b5059e22542dc85410a4616f227ec1730f5a08b409682ff061a00cc3f4859310f621fa21dc519002d105e2e184810b690e261c4853c824b16e42a085bc802f000423a803f082e005c296803f086e11d41db8125114610ec337868910761a9a21dc475007e005c29683b7024a228c32e865304cf1eb4182864e82ab22343304125876e00042db85c30b8212042da88b90249005e01f800108ea145c27e801703a60b7416983c30f29005e28b803f08ea14c400b82d300e21e542b5853c802f00fc28b84fd0a62136c000843b0bbe099c32685fb0d12262435086930cfa0ad40b983a9045a04b406580d910aa222c3f48155002d099e23a84810bda18fc33b86730fd623dc13345df8d02120432685fb0d121a840b9822d01a601642ef46818bda19c431f867702e6191e11680d30c2b01642e84581919215ae1c485678daa24e227ec517007e000423a84fd112a0ecc01481b50a6300042d844fd88ea105e0e982dd07a70b4c03882450a790b7630a847f090219d20e9c5c308fe16ea0dac92b047900a644a82d90051049644685b2807f00042984025822e0092000c69b000220f41e94001807e0b741e981b5024a045c2b08001082e19740e98659024a24a41f886f6800311d409280010ac21b6c27e84a88ac30b1432744fd8a22008a119c5410cb106d616e80010a22196401f865d0a8206d42398654836b0f4c16e803f024a045c000807d08ea13f419b82c904ea1c0c32e85610832105c1198275036a1d8a2b0c125022e11d436d8561077208ca2b0c57711e913f623d85610ce61b3c121877d0cee0ee420b8392836b13443618580807f0b74283800180020f4c23c803f036a199c34082c50f5e0c1418388f8836b194c01f83d308fa000416381b50c3a1ebc182830708bf23bc31541b587a60b1c01f82dd024a11d408b821b037206bc0cb851311a6074a01fc65307a60b1c000803f09fa06d4327403f87a600fc31d81b588760b1c092812101ae1e343b6822d10ae08a401a897e807f)) (q (ReplayFast.packedGroup 6 0x193c2c08450802312440e1803d0022086a095c38d0256199c33a8801056a0c9c31786df03c2175a095c491038611a428b84b3073e07841cc84db063a0f4c46e840b02e610ac2178743109e098c12a812a87a70ad4228439f87a618ba1c6c2450922070c1b7c0710a790bd6355874c804f194c013863a81cf02d415040878c921cd431e403f85ea0a02013c0e70bee009c02c836e804f039c335803f01ce17dc0138697010e176c02986d5001624f40fa87dd0c22077431784c30316201c06580d909e2073c2c987eb0fc5039e07380270be60cec2f5805900aa171400580d3032a224449e421b80e213fa073c027007a039c19d87a109460e6432780590b9a1b5410d865100aa127403886e104ea002c1558321071a15da10dc74b0d31039e07381ab8f421942073c027093a039c02c805504ea1b5400581ab04360e2641785cc843707d40fe893d0c6906ae144836b06ce230434540e78676193a013c0270d0a22f42f7408d8b26132c11484fd0459009e0d5802701ce115c0738027011a00f40af88bd0a61057e24e807104ea1b540af81b081cf009c02c80e7043617da073c02700b20dec01e8389073e1e84073439f893a01c412286e08713009c02a8059011a06dc3d085ed063b1744069876903be181a0dbc193093a01c413a896f001603e4144417d86ba0e7c42640e78cf61d2c2e84027863a06dc317866b03fa130c2fb818b105a201c0be80cb01b2014c2788411004e002c39f840f0abe039c09e41b7836e0cee160874c863b02341bd831d097e19e433582b5064e0cec1c485da897f0dec046831d0ae61d3218ec49d00e20c74077896e868f00fc335408d811a06ae2f388bd0c9102360d5808d0cd60d1c22bc62f03fa016441785da868f06ac046866b0bee016410dc5db01a6086c1a2c74b0d450a8e23d8593096e1eb426f830905fa159c124408d835602340dbc8bd0bca17ac403805901a61712046c193035622f42f5808d00b201542e2800b0f4217b424e82a3036d0a26266847108cd06ae0d586491176179a0d5c08d007a1cd41a3862f098607f440088070cf2127427981ab06420d1439d8288868f1cd42fb83890bb6034c1838769068e18421c4c88d0e6106de07781b6868f077c3d686a28547034c44841ab83fa130c2798347100d05fe19d85da82fb0a8c2fb403d8cbe194c1c48491007a06fc047870b0c760b6416982b3046610e20adc1ab026e056c0be802d02fe234c1db443988a2193a1dbc673129219da1c4c94d0cb50d663858232825712fc2608880819f01c40df80530daa1274067403d8c76194c4a6803d0256197a18ec19312de1fe40d8412b863a04ac16c864e825719ac09586a2863b0a0c21c803f05a60c74317888d076d0c7615982d30922070c141888d0712115a01fc88d0d4500f632f85e9129a0c7401f85b9007a0b4c16c85b506b218140ef8448807b19ac166867906b200f422445b98bb60b642e7403f856600fc16984508b6b19e416c8660863b0c740f0862f105a20040f4860682bb0574487431d929a0b4c166831c8b231d2c336457f83ba18122b3c8970ed100ce01982ae8153130c0c58807104a02a415781fd006e089a2a0c2b30e9914c62f288010bd9149e4148868887310e42fc4511837e045c038877709ff073400544fd82e2200a265c0c701a21512256c1dd0c1111ee103885888cb0c9c43741cd89360732231c88d0cb9115e33d866d12aa1772228c65112aa1732224c8010c5d10e644685ea8713064c0f081dd0cf60e2430944378b2615920acc1590aca13ba20bc145020508f61d9823c87a720043f58676876f200433d43898cda05ac193822703ea06c402f84f686df176c3a580870d450d66069876886771b7c335431f87ee1d4a18ec66b007f00fc151c5db01a6201c317883f0d46086e0ef87690c2100fe446803f0d45084e261818b03fa07420dac3b70a5905561b585de802301d41c4877680030004316801081c7015406fc6d5019f1c940054001802211f430d80df019e11d40008117036a0cdc2988071037e0b4446140df802211f430d853108ea038c03880df000300042f440e38a620004067801108f611d42f682130cee055433983a701c50556469806b0bf504d6035800a800300040678515026a14c400080cf08ea086c0aa807112261f5436941d3835e01ac2c841558022000406788d7075a038e35584a88003000407181b502aa0b442d8415581c6055429881b5059a13f20aac0cf01c60acc0aa801081c718ec29880e3026a033c0da833700e21c0c2328511002211d4226865902e620cc3f441b5911e0042071c531086e06d432080e30c961384182830b0e59038e07181b50c8600441d5864108fa186423d863f0a62033c0e9863d058212a20e9c4cb04ea11c402a800b0daa1e720dac1b501c6194c00882c10c0106d629881b50ca6193c02c85cd095a19720dac1b501c614c400880cf08fa074c30e862100b2173443081730a0a189a0e9c0cf09960044090843908ea01c40e987c50cfe198c13a847105560dc419d831d04a20da444141d383a61734069875f019e141432c41d3813e1ca20dac0e30a62004423d8673036a15cc41c41b5802211ec33881b50cf612b430a41b58022033c23d80590ba221840b985050ced04d641e801081c704d4071828309f9038e0678011036a) (ReplayFast.packedGroup 6 0xfde1fb849100760ffc2de82db0e320e6441f85d90b7a124401d834100a6002c0ca80a902d61f740fa876f035d0ffe0b987ed0c5e1d041f88603107e15f21fbc93509220fdc34f86990d221fac31782578326095c2cb43f7925e0fdc34a89590d150fde497803b06820fdc346883f063e02a630785d903ba02a431743f782e61fb431788e50e820fc4305883f03ba17521e1c4b30a460f0a1e9c2db11290f3624882db11410e5e12287d30ca1013e08b84910a9a0b3c4a28397009e1b54373438d85fe13821c1c8d30202014c0f9427389361dea01dc4eb0506088c01d422181aa150a046c92107fe13c203ac27d00ea0aaa034c3630daa088201dc63b002201a401d85b30cc619b436081fd0c5e081410388050e961eb42e7830905fa15fc45a894e810309cc223403b80d200ec1c1808d0d0e0e34101862103fa18bc0c9849103ea0f3406a83eb045a17bc01a81c1106a02021e6c7ad061e174c17f874104b607f43178205040e1ba445a84ac871b12dc2788229044e1d043d6815101aa0e321dbc4b709e208a42c983eb0e821eb41c6c0c90a86096c1e382ff0a91023601d8069070622c406b88070c5e1b040fa82030c5612440c9808d0bf207040d8805f0ed90236103820311620b0c1db85dd011a0e343b643b79162035c3b48613100e206a1cfc4b7045a03543d684c510f6229a1c1c011087616da034c03b09b601a446e80690cc600442d980d71012077c0f088d9102101a6329803b07060b0c06b88070c5e0e7c101820703be07841db822d0eda022401a88030a9e01a428b85d8876f081c10182c310e61d943b688030b8e0e362a78069871a0c1c034439f8d820e0e00885b08077004401d85b30cc62474335403b807600441c188310d090e0e21d88b105861294351403b80220e0c2df86850cd6035c403862f00760c1c1c2c1e10bb500ee00883830b7e1a1433582c301ae11ec360822d0eda0d44101803b064e153c034c7e500d10e0e00883831062198a1c1c011094a0b1c3e385b287030724450433b90b6252c44c432587ee139214dc1670dd10046008865e847f12dc101823f0b160a6c3d342f5896e08fe0c48203088e0e043eb41b788160e120dac0fd0ddd00460088652810f05bc3f64011802218ea021c043117100461928010807b08fc4354011836e18f4008861d040600f433680870e661982043c011036e187431e803d010e0bd433581c905a6123c4508665091e18f433684b706de0edc227835d036a199a17ac66d096e080c3a684e106861e9a0dbc03d08c5010e1df852c807b193c31d839f040600f4417833b0b9900f61cf8203105e0e7c01e807d00862384228403d810e00f40e4839f036e145c17a81c9091e228428b838303c2077c2ec85d70baa1af42e34383852e01f41e641b780fa0b4c49580430c5e07840db85d086770ad403e83d285eb0eec24687948087200402141b784060c9c3eb846509ea04242038383072e195a01ec33b036e00f431e839f00fa0bd42e781e1008618c20dbc1b706770cec32d43d383c20f3631780438986062410186d103a22054279804305ce1f7a1dbc1890a720dba1cfc0110c350e3619382b50dbd021e04386528413080c104438b8e92162a1c4c85d09e5021e043863a836b12340da436f840624ea195c36b06550d1e13d800a865706641444087810e0c9600880590c36080c1c440878c76021c2f4421384da09c40334087810e0bd4043801104260aa63a5862a8427034c40387690039021e04385cc841315c422186c6810f193c043846281c7066c2994087810e038c0f0862f0fd6236a071c2a9064e0cac19280e3040601f40c481e10c5e130c27887eb0b2a08243638347088e09c43ef8212868f0f34209859b063a201a154c0e30406078410e862e81c7004430e85c90022038c0f0862f105a0aa2119c1dd0bf9087626184f2810f021c10e80d30466080c114421d843a173c19d85da82af055c0d0421d843a0d1c1cf84a4843b08741b78203071a0e7c0f4838a873f0b04327438d86de080c0f484a507171f74308436f8022187419d862886b3129432d422b82e20344115431d8196254217ac203105d08ce00886290e6a187210ec5f7067617aa0dbc4a50cd5056e3f8839481c7223431540118022197a067c4bd0f7100f615d82b50cd5004631d803d002206dc07180cf0ca5038e2888978819f00440df81b7092200f445080cf01c60e342c040cf802206fc0db8491007a228406780e391460efc32a80e300d6195c32c88ff1291038e0df80e2819f06dc01e80cf071a10e2067c01102b6006c00880cf037e06dc24882f500de00b410e862f100219420adc011019e056c02c858082b7016401e8011036e06fc24880cf05ea017c02988a102b60c9c27b864e82b701bc24881bf0cea08cc03d80fb02b60efc1db42f5837e12441ac421b92ba0a820d9c117093606fc0e686d3036506de0db865b0022144417a41d384da0ad415041b78cb606dc24e82f4805306fc0388028836f00440df803d048a0dbc32d86ab094906d60da84b280230044329412b871606ba013c1d30361004631d8011004e01642e6874b0cb9009e2f48027002200f409585170ca211240f0865902bf255c2e6412b838601540db815e80230044231864e802317a401e8027038604ac24884690966145c008839f03c2)))) (q (q (ReplayFast.packedGroup 6 0x12dc000827506dd01461ce8654804b19ec03885c0802b00040288015004a18bc40384c3010e062c06680c90e7e074440e84f109e60b9c11084090aa50146405801580a2000402e8015000e0e1202ec025050601f404f805c80a311dc0278024807f014401f4015883a000400a402580020ed4012803b068210740db80a3002902ae05582ae8147173435481e9044e05a405140ab8156207c22181a2814306442618209124100960db86a9044e08a43f480c7004a05a40ba803b068206dc3a3842309ea13c42608427056e1abc1984025818e05a40ba80a100760d040db80070c5218440c486d10996150c29b854f0ab2163c10987d7004a108c27a84f1098204b414c8330804b17dc012810f020203ac347835f0982111a012c40b004a15c2050c1b700760d0405083b5044e05a405740a3814617fa057c62f014702bc10e40a1846610740db822702de02843a386f70045028620e8255036e089c11480c7006e08cc003862f0986062c3fa86970936045c0e884f10146025405084070842109420686db04ba08d43474233883a09540db8233044e05cc2f284c309e2108c2514233836e001c11940af8452089c01b80ae876b107412a4069893601a2067c001019d0e2e000838a80d30ed40344029893a00a211fc481047d10ee24e8878884f000425243ff8002242a1e6c0010f110e7e24b86ba8707000439a42f58002162a167c0010ad90afe00087b280eb127403a429d892e1cba0aac49b02a9099623686e284ab06dc00a86a90c8908ce3f485f6836f080c30d81fd0c5e06dc2d881f5032608cc3ae81f50b6206fc13984a30aba0e8433a423389460eb42f441b7800e196a068c0d1045904b62208526802b005432e402589ea06dc22184c103460a7419840158cb212dc0128255000e22dc30882cf00290096132804f04ca080c0fe84b7002a009430b86cb116e08cc2e4402583fa07d4378812d0b5a18d40df849b004904b60fa86f1025a1292132c015000e09942df82bf0c220b3e3a08101126d0afe103820502de0e7a132c1fd0c5e001c1018629032607d40df82730d2e172c34788b7057d0956251842709bd04b615b828303261d542d881bf0eba06bc08b8674802b005434f85f9000e1ecc3514015800e00542fa87bb0d39005600a84b70f5a131417f82270452207c43e404f858a129200ac5e9025a1ecc0b98207040a07f4003803b068218bc41f85db0ebe0abc01881dd0e1a1842009c49d0eb1001e01d852300761464009803b000e0954235801500fa099434c804f0c56080c21d869e802700541328255000e12dc16782f5040622b43ec87d709e2004c08484070db61a5217ac62711e21d02167c01500fa0994003825508d60ffc01d401584ca0954003803b09d60a0c00a85c1059e1a6200ac28309d600ec003825504ca0bd400a81c90b7a22dc08085a885eb1a5445b8780859f072400a42658076148c01d8519059e1964132865c859f001c227800704aa0ef4235803b059e0e0c34f843905ea19da1c1c03b000e09541c188df0cb90e0e1e6822304060e0c2d543cd879a16c2227c1c9038216f42e085ab0406237a17ac26d05e910ee35481010c2510e631383cd0b790b3e24782cf09650ffe027865684ab095428c803a84ab09541ff426584ca237a217c40709e1104e2e5865c87ff19641ff8654809f07040274221819208821ffc8890cb90eee30685a905b612341dd84b2800f00ec28c800687ef07a430143c390c6186a1dbc7d70216080c11384f309e205c405b8598800f0954003436183ba183212ac523007502be05782ae847b070c1e14007800e197206ac7e9091a07d40fe82030c5e03543154007800e1962054c5f50d1a1c540544007896e001c132874109e210841134209839e03a40874015912a251411e4007896e001c01d80150b4e08243a0858d07a6070c2f184f108421b92104c48d03ea07f4101862f0bc603560e180278326009a00ac7e90406186c003803b002a070c41f85a503fa18bc45b86b0802b07f4317819303ea12340d7811b02320052039c30d12c500560fa81fd0c5e064c0d88341002a00bc039802c802b20fc1ff400787ee001c2fc869f0d32082431581c30b8205cc113840b074605cc215842f04aa00ec1a081730746102c10282070029001e1fb84b7000e17d42f980d50ae2099625b820708260e34455874081ab12dc2d381c308ae178a009c4b7098a080c37287390452138443d81750192229a003c3f704ca1a544328627038616f421c836d076e124401d834103fa0814103862f03261eb418682ff000e05c41128803110214dc2b7840f0b1e12dc277833105721c1c4288238800f1eb417f830d040e081421d822d01aa200c440853706c2163c25b803b068213bc198826d0572111c00380130ffe049a21dc7ad061a103c25b822d01aa0e34440426587ee113c0e1843b0b760edc096c17308250056096842f002a09921fbc3f708a217e434f8699041218aa228c3f7096e11442f185f50be6115e101857088a30fdc499844f887611264318624887705cc3f48205040e0e7c20583a302e620fc01d8341045a0ffc01c842e87ef17a41fb8658887312dc497868d0ea60edc1f283f5040a081c1f588a709c10fde1fb865d02e61fa4209c205040e0e7a1fbc5e907ee19721ffc1730b261fa41168207055d) (q (ReplayFast.packedGroup 6 0x7f40b18100808707f4025807d09d6088c24881c1008601a42c282dd0d8219c4005804111ce201c0fe8227104e204c25b8165044213cc37f832d012e09fa025c04b01d60b2c06e405d8596017431040eb8096040407581638e66219c30f41018ce222bc310404b877a11ac03e84eb044612440e0852d00861614080804b0e661d2c47685d0809701f42c2819303ea058c22d83650095058e36e84d509ae1d3c4438378820301f423583bd092207042c2819302d2116c1b2804b03ea1dd40b1404b832606c40d7804b03aa04040a14169801609e423384d509ae1d3c128815588020de203bc0cf000e02a40138155034e068c23584eb044612440c9816904ea01dc1d9836308ce14b426a84d70e9e235438d4077892209d40c9846b048a1b8403b804509ae0d1a0b4c4eb0446090c0b48193092211ac1d98363071e14b421884150e361d3c26b8186836f194c15e865082ab033c00380a9004e05540d3c2a50c5d05560aa81a381d61b220bec4d70e9d055636482cb02aa05a424882cb04860ecc1b184eb03ea0f641c78415080e12dc235817d109e19420bec001096e174c3a087ad09de0f7417c83210e360a44488874e82d317a425b836d0ca619441938657109e0f7c20782a282ab1d2c32940cf8152001c06781011212043e11181f281d7080c30d40cf800e0b54054802700fa088c067862f02aa072c291889501d6043a0aac81303fa000425b852302aa0ecc0be81690bb105f61d981fd000212dc3f585c502d323b4217857682ab148c32c80eb8fea1fac2f940cf800e0b54054802700fa088c06781cb0a462254075810f926617d2075c00705aa02a4111802700fa033c0e5889501d6237c22485f281d7001c16a80a90446009c03e80cf0396225410180eb0c49033e16a846b09d612440c98523019e0ecc1b18895021e090c1ca81a707b1043e13a846709aa1b1405740cf8a4619641b6810f116e033c46f8360819f237c2f980cf0bad043e0138155021e05a20bac3a30bd105a645b860282ab03ac2f988490bad03ae2f484b707d61d041f783e111021eb417083de811b120c04640a98cba195400381690596017430d800702d20554165846d09d602a40758871048902a6165846d015105a632a802702d21944457861a82d305a4013849102ea17a4328865303820af439981f503fa18bc0c981b100be1daa0bac169000e11b416a80a98bd21534054865682d319540aac02702aa194c1f5859308f6245a0b1c8ed0ba5055644484ec825b130c1c48594821f07f440d40eb88da0b2c13a86cd00ee092c174803c81ab127403885fb0489033e25b80010e82138444e84f104b60f1c3f487dd049102ae1d881550015021e00086e504520b3c01b814d0155009e32d801d89d6088c2d88087000e11b400e80270392099445084750022148c28c80cf0d2a1a6445b81010775033e1de88b9019e10e433b823f0d3d033e32e83bd08da1c8425b84570c35009e00e8007044613ac2d880870002004401380cf01aa178c2f98203091a0ecc1b1851901d617e206ac223000213ac00885230446000427580110a32088c275808701aa1a5434f8627091a0ecc1b1820301d7017412188a481ab088c275808701aa18ac101805500161f7407f861281ab035414b8243023a112206ac0d501bb017430d40d582e61b9430f40cf800213ac111801103860f4c32b40278b62000427582230022146432e85e90b62001c00e8027000213ac11180110786033a013c00109d6088c008846d010e12440e185231146009c32c40cd852a0ddc23340af88ba135426b874f0529009e1bd84b70fd21fac45b81f50c5e064c0d881af00d6057430180af10ee0a5402c823b06ee058c04e401d803a16c400084eb0446004401385190d21007601385b1000e007400084eb0446004429182650a321a6434f86bd0df2184a00ec5b1004e007400084eb0446004428c85230bf21a6406a869e803b009c2d8800109d6088c00880cd003a037429185f481bb088c00084eb0022033e06785230a96189a067c20301b900762d88027019a1af400e85f90bc2077c3fa862e803b1af443187eb003a18aa066c00109d6088c00884910386146429185f90d3e1fac12b8638804f16c40038027019a000427582230022148c34688b70df2182a066c5b1000e000427582230022009c2918265019a222434a40cd800213ac11180110153148c051c5cb0cb1009e2d88007000213ac1118011014617c4054868b004e148c346402782e6009c3728622804f12340e187e903ea07f4013862e815317c4236822309d6021c1bd8931092208f2051c5b1000213ac1118011019a148c051858d0e81028e00084eb0446004444486950146123431381c3019e02a444484b700021d0444e84f107ea232c21b40a9868202a2067c1f503fa009c31b40cd8b62001c00084eb04460044291835d06f612dc275822308da021c49785cb0bea21940be86270c1e12440e180cd019e21dc1b840cf82fa183c1ae826b04ea033c33b863701d607742ec40eb896e000439e88cb0f4e10441fa822b065d0336275822306ba0dec000801103ea07f431b8193036206bc037806b02ba02bc1b88315062e0c6c176825109aa0752057c46108ba077404e40a3896e080c000886311960edc17a40078002001c327408785b60004008405d891e) (ReplayFast.packedGroup 6 0x5ae000816a84af06fc11e42558a96082c471424584ea07e4233424183860b4c21d42278a4a12bc113423f88ee001a093c1270cad029e0538656811b023432b40ab8156195a089c1130cad08f613986568467240432b415b82b6195a08ec11d0cad07360e6865684571c6c32b41b38366195a114c2650cad05761bd815c8283050432b42278fe6195a110c8bf0cad087644a8656843715dc32b420f86f61c2208dc11b0cad046608c8656841b106432b4209882a195a103c36b0cad045e08b8656840b0ecc32b41fd8926195a0fcc4990cad07a6246865683c30ee432b41df8936195a08fc37b023d07761c98656839f0e4432b41c1872a195a0dbc38f0cad06c61b48656835f0d8c32b41a786f60f020d2c37b0489021e1d8865680e721ec03980871131068e26186ea80670034019405d89c2017426f41878756053a036c27d00da0ab20bec30b0f6d019e0d281a1016a019a0bbc1d70c5d034643d889d12c21ba443e80d082db120410d416b89860fea0b4c1c300e20a720b2c4d502f9058e26a846682ab002402d4151800e11dc0a84085892e0212059c20f03a202cc27940c7913a089c11480c710f9054e00081518b4612920a7c0010945035e1f480d6827b08340e7815309e1049e2498984821f000438040d7874e1d4a032c2a1053e019412040c9910a0aaa05bc4d105ed02c610f82150d4e001c32540ad816e0bd2052c5010a1a0cf203fc22900fe0bd2044c2c7084d00d632d8503006901ee1488842806b00d42f4403b8616139201ac04f011201ec056865d09d6196c21481c10a1a06dc03e85850c5e00d40a280a501ae08b4388830905fa209c114887d0075029632d850b0a1a18bc47680a4815b196c0278089038213ac21488b9116610ca052c7fd0ba602c4341407b8cb6022427584290382087c03d88f50539022632d84eb0a161434052862f011202b2058c0b10451022606b8229104e07dc31580890c4d02b63bc81510d0608a406480ac814b13ac32d850b0a1a00d40ee80a50cba224c32c40a58ffa1de43108683014a174a080c43f0555039e1998352816307ec388822d06220c0443e40ad831612f438881d1044e0b8c26f40898e2208b418482fd10f900ee0fd81f9045a00ec04440a58eea0804116889d1156257c43e40998e9e0552041c0b10f9500d601a85030cb500d6087865b0a06180c2f4865b006a020c28587b50d3e0fb4348408381fa23b40564035806a196c027850b09d602643b281c1033e029404188b8814b1a7c33b86b7014902b600684eb0a161bb43b28668814b201415e80d7000205b40b2822909be0ca42b4844101cd00d605285030069013e006864e806b0294308804f0d0a1d9401a404f8c520784317800d009e0ffa052c61b0c06026432e80d7100a08a40b685628133263432d408387320efc1de869f0d1a1ed43a9404f8cd6017c0318679120e0b24382400d8106197c00680990a06141c3608001009e1a1204cc1010cb9021610f81ae801b020c32f81270a060032030c5070ca50036000800d05720d62006c1270a0e049c030800d01ae058a030c2c50586141c342400d82d201840008735024e08b40a7800d006b141434e400d8112021405680010132062c1168767006a150c29b8551001a0dd437a800504e204f41e884468133020c439856880c305a409381f703fe0804042806105f6022400084a5045a18bc01a85430dfe0264052838482d3049c2838163884e1a12093c1270cb9003606b808302e600320a8c63303ee188207cc26306ad02ee0fb862a803303e40048782801b151c2c482fb01120ccc1aa8019001a0a2c22084450175029618380a4824f0404041865e820322c43298001009e143432d40ad815a250a06ec30d07f21392043c4bb0719020e4108006807700d435a4033806600ec28e80828067197441f8033096e001c23b8015006e0db406e87410f5a0bfc186828512e2092431783c90f7100ce41f80870bd21f7401d85b1010e17a41a08205040e080c0fe81010c5e186c328819300e212740194101800e11dc379403382d61da40198126810f1974080803b0682021c2d8800708ee037415982b70ca201c40d98737072d021e30d84b70d96021a080c20303fa07d42d8800701ba0adc317861b0eba194206ec74d000d036e17f80a8806f193c32a803700761474003847700ef008c251403780ee040401d80dd0cba0d040038477096e005411382290e2a00dc278881f02a2036a080c00708ee2302075c3f70b99036e0bb855701b5037641f865c819f25ac003403b800e11dc2758223002200ec2d9407780ee1952054c5491046056203bc20303fa07d400385b1015218bc30d819300ed02a63a3800680ef0e741d58657118a17a2003c0070cb501a63548658804f22541224007804e01a400380a900ee069a054c519000d020e32780150cb101de0f087750b9901a6003802703ea07f4101862f00d2020c03b40a786560a2404bc19b0015020e30d83bd08d212440e0819303c21c840d885190ffa0acc40b4077804e001c0fe862f03c2145c32c80a70bd101a603482030caa186c0f080830a2e195c32c86bd0c8901a632285e902d6078436b85cc80bb0bf4021404b8e821eb445a825b0625010e1fc83e70af5001e32d865d0152009c00380cf00ee012c31781fd008601a4360805c80d3))) (q (q (ReplayFast.packedGroup 6 0x180a082c14503d903ee37c8602812309d4166809081f30b0439540b985921c0a056c24b0c0502a605c80ac811b03ec301407382c2047a032c221032e119a02ec4030c05016e02d87a300b6113408681af02120e64093806500ba0a5c02d82430cbe07743d0840700e60a8431d4073896e11f410184f080cb017402d844d0cba1e84145405d80b60eb43d1865900ba004432e405d80b6042408683ab075a017432f847d00ca03e432840658ca218ec02d810d02120eb41cc81af03f201941d5805d0cbe12dc23e808d09e213bc3178211094a11f40eb8603096e22d43d6874105c20d0c12d80a880b7041402d80730cb6146c3fd864f11621972082c05b0cb60e64118865b00b604340f483990212090c0e081af0a4a24b2039c073021a196c1cc812100b624b40f4819f08d604742d881c7125612ca02dc2ed00b6197a039c05b02a2149432d405b80e6196a024c04900b501ce4c68115073204340fe8109020a06bc0e78121033e044411184f90a0609cc275812f05661c640e58399021a04240d781cf080e048c085886d045a216c29b834d069201cc3348989085a138443d83ef09762262039c2b3056a196403987c10cba002c02180fe80e701cc33d412f8cba03943a2864e822b0e6408681fd021204140d78121033e070408882230246251c0e588610d6504463c8865a820b196c32a83a9090d03e625b820300ca13c202ec65504e61962021c8b500ba12ec021889881cb193c182865c81bf08cc46940d987aa06da06ac1770c05032e44285a08187075c30140bd83c6180a051c0cb01b2150a04ac1e70c75010624e804081270bcc05e82dc812307e41c5408b83fe055a040c0d901f100de006803680db0834280406b86ce0664233405384ee0b2416b85a10db21c5a020c19504f500b60ef81b102c500a6102822a80370b243704013837e1944038849d0e16004c0d281170879004e014865100360b3416982b30026010424e807105620c84016805302fe00b432881bf0eee00bc08b402d8ca201c424e81bf01bd00a632881bf093a01c438587da803706fc328849d00e21c2c03680d50ca1004e014865100e206fc16886d50026045408b801b005a030c0d287d28037006c0728090805300a43284041802e18ea017c14f073a195407e800b0742196400b863b00aa193c019865f070620da00bc017011604c200bc017037e08640c2813704ae028c0178041073211e42534041802e06fc10c8185026e028c24f8257008203f415081a68083010409a826480830acc00b81bf0432061409b83990146095c23c84a0802f1c4c11781bf0082131c00b404182221b4a00bc0170222002c02985cc802f244c22a81bf0a76045400b812f01220acc099802f01460104142865d107e197a020c49f060e010417481e509d204143b0846e8083147c0f583070f5a13ec33d402f837e0bd40bd801704ba0bdc0058041032e01ac04884c700a6173c14f866f0566095c051847903ea085c10a802f0c62062c26185710cd2074404a809305421fdc278813d09420df40408544853f0acc0df84c70146095c29d8661053e19bc16286690a3e164217bc6ef04bb06fc0778727030a086610c825c84cb06fc13242f58c9e015400580fd0146095c24f8655034e144c32f8055001603ec301871504ff147c32e40a384ae196c17a864f04fe146c292865501461972132c45904c90bd632d851b0a1e1fec32e888d0cbd04c60df81310036085c0d642c587421214250429f85420a1424f84c705d20a7c32742578daa08bc12b407780020db403b4279859209d424a82c484db008c0a7422184f2002a0f9c14503e501960848399080e0dfc0fc8220807300e4136806480730d4401c834e85cf0814110c1af039d07860f08117044107ae0c186a6836706cc03588d2832305140f5404380862462050c191098602840e8855b05ce160c19841fb83f62162162c2b9054d08fe11f87a68493080c03f41418a5e0dca081c25b078e0922078c1af04120ff426a83db02820024078404b8ac20bd416282c7056601f445e865f0d9e1f4403e812112fa07e413a86590e8e0e64239836d10d6012c3a783c5044203bc08188ed028a05042e6862f0e221adc18883010491012e16f82d70b42011402d800b013e012c07fc0ff0c050bd632f87a30e8d0bbe24a84cf0b390bb6003863a806700cc32740098012040a119c233022e1ddc121425385de094a096c4830259028610580a080cb122403242278a1e089a09ec4c3027902ce26180b28497088c2aa40998496026213fc1c904fd068e24181a28023147c00842e9868214aa171c341067d0b761a0833c85b70d6c32940e581ca194a16bc3350ca50b5618a865285930b2432942d185a2194a161c3390ca50ae619b865284d309a432942a5862e194a151c31b0ca50a862948652853f0b5c32942918632194a145c51d0ca50a2628a8652850b148432940118a0a147400841538a06146c28c80118022054631d80070cbd00460008011050a054c0a885c2850b0004008864d0ca624742d7408d8416023213fc3bd09220b6438c424180d60a720a9c07d02a5009e0e182d3004e090213ec193010909ce04381af024d09c600084b70f4e13c445a87ad0e820b8412d856484d707840ee4265802e0242131c20703be0654233406d80da002a12ec06f0359) (ReplayFast.packedGroup 6 0x5cc402898c80d3006c3a640678b7e04dc2de40478022196201cc0890b61008648d889f008d007e04f8110801f11cc1268098800b021c1b28209039d000e00281f70005001609b8068800704dc32c816f0c9e01f411681ff040221cc0218537010218bc003865f0916063400181ff040221cc0b78861045a14dc2a180810dea0f2c002801f001e0a3c146834d04de01fc19d40058a861bd41e5808b0042091c09f400383fe08042a2854f0ade06240b7886103ea197c2698001001a000c002808b027203a409d80ed03aa0f340338213052e0ad42238093050e01d413085010072101c1c38238811705240a383f3004102063f7834b00ff0f8c21683cf029101f61c1864e80eb0b9426485470a6a0c0c040406d83420534051405b896e001c23b820309c2040c25b800708ee080c2788189059e022c1bf827080a720dc32f40518036109a026c2b90cbd012e0f382c10b9a0c1c3d5404984fa048c0c7404785362262022c253052601d2020c1c7125900f6145865c805b06ec03881cd0ddd008e3a3802d004617a400d85b10e2a19543d6874107e219640da84db01ca0a82011c1890e2a19541cc84b709b6000400d85b1024211341d283ad00b61eb417c8921079a06843a088b50c5e02d41ee83f90046193c07282b701b5008e0d78001056611cc02a822b01e202bc005823b04a2066416f824500460562016c747003616c4056864f005a049c3d1402d8e8e06140c4800101aa082c2ca8921016604f40b581a305320dfc05040238532194200dc2c70ac2006c06282d504a20be4020865d00fa1b3c0118655005a011432f402d808219744be801a804701f43df847304ea125415c82790172133c17781a5009a01b200dc02d0cbe006c30d82c7049218ec011871d074206a2011c0c50ac20b1c00d807d0d9e0acc30d802d0cbe092431d803d0c5e014c12881d9004500f613a8078804706c4163856100fa006c30d802d0cbe092431d86cf01920124239871d0542008a016c07d0036186c06286cf0ac209d41638141092a0ae413c80b90c76069436c80b704a2133c03681f500fd006e020865d018a01f4367856104ea0b1c00d802d0cbe09e407081a504c620dc239865901ae1952016c0410cba13ac00d802d0caa012c07e85e8805b010432e84eb0036065403e86cf093a03142b08275058e0acc1b6803d0896012c0e885e9011a094200dc02d00350116020865d058e20dc06b8658805b01f42b086cf058e00b40ab800a805b01f42b084730d9e1274020865d018a0b1c15c82d70cbe0144128401b80fa1b3c24e80c50ac209d416382b3007a0a5447686d5001622142e6815700360ae416b81a50cbe09442b5802d017e18bc409863a8083031403e86cf0ac209d416382b3052211c401e829509ce011430d849d0daa01042b5800b05ae011a022c2c70ac201f436782b3018a0a44238803d012a09d4086800b008a168415c865f050a092431d410d80fa055204ac4e70ac211c403e86cf04ea0b1c47680950082186c124806180c2197a062c07d0d9e158413a82c70566075c06280cb822a1972062c12d0c760434159856100fa1b3c13a82c703ae195415280cb01ae196413482db106e197c06287150a7e2022065c07d0d9e158413a82b3021a032a096c2b30ac201f436782c70282197c096865d04ea075c25b86550efe06a61508658825b0acc2b0807d0d9e09d416381d7022b04b432a410d858e01f436782b30ac209d40eb865503520b1c03e86cf0572197c16183210566158413a81d70caa035c38a8659022a09a438a810d096e11dc277840712a610d20ebc47303ad023632a82d702ae1c5404641d18b3e0146275804b0e8e17a402881e100450326229856104ea0acc03e80c9034a1e6a064c07d0c36050432f84530ac209d416382b3050a19740e885cd01921e6a0e8c44b04ea0acc15180790c5e14fc05787150ca9032615982c70ac209d4225807d050a0a8432c81d10caa075c04f81f9017e094416b80c8817f0b1c142865d028202fc32f41d7854a1d420e8c65d096a1dfa0d4c65d025b0a2c03b40498092091205fc07d0ac206943d6831106020f1404f84b704ea11dc15984d50c5e1adc44285a1029e0c84277841f02b101e6105812c809b02fc0d4804d00f106fe087865482830b1c14441318262192a068c4db06da19240e3869d126e1adc31780d10d5205bc192884b028208040ff822d097612e412c81bf0dd1034632481c70d3a14fc0684037806e193a0e5c0330c75071e09b865a837f00c40a541b98506013a0d3c3f110e9067e003864883170484083408d811a002a0a1c1430cbe127c00387fb0c7506163a580bc8287197c0a1888d0cbe127c0bdc007120505460a8862e8287197c24f80070c76146c32e81430ff605ec3274181826e19620bfc17709c905ee32f81798f5a05de18586b281a31734063c73912c2034410080c6817b02f42e6416383b2173206fc1b901bd058606187c882af0b2403a41038e8212dc278823f05c2040a0a8c4c3109d051612782810059010e18e80428287127c0a841378a16127c2928150826b214c4174133809e18ea098c5c1001a19b2027c04f0b6104be4068602824f1bf43014009828a0022091c1450285047e37d8602823b1554301411582f2180a083c145020d04460a281f0821b1014301410b8302)) (q (ReplayFast.packedGroup 6 0x30c317865500b6009418784e307d201d2012c65d001a000c026802480b7013432780030196013401b800d02390136001804d00b60bb2026c05b00ea1954026895b001a016c3fd87e680b70314026c04d00061954067800d00b618ec02fc8f30cb9016e026800311121952026c04d0bd1013e03485b0809b013400680fa809b060432d80418b6200f6034800280770bac01cc0af054d00be01780390c9d00be017865c80730c143d68002805f00340018025806e04ba009c0bd001b004c0df800d0cb605ec0014013801a016c0128013005d00c648e85c0805f00bc13f8030805f09b403a4025801a062c32c803d004a01d4001891d0b61009632c803d00ea196401880250a3e117c07c802e8063000c023863a804b005c40c40138e96000a006c6550e2a000e0188013001a000c012830b02c100d60b185ac8027004c32e40258062004c0068655004a1972018c035006200e40064035807600c600180930cb50096185832480270264001c63b0026003432a8003021e00c401a808a8007004c0018041013d000e01286550006026c03b403b81920032012c041000700940458003001a004c32a803580fa19740bb8324804b000c0068025011216ba012c0030c961ca40c1800c800701d431d80030caa00d432d80250b62104c114402580260414001800d004a196c31d864f0372072432a803b0326028411e839b063e197201dc3ed10ea18aa012c6550c760fb400e865c8027004c012803181361962012c0130caa043c03f865a802718ec01a865d0c76000c0068655004a013402780750b62196408586b3002600041858659073a028c1cc818900760f741f283f5086a097c25282bb10b6227c2a488990b0e00c407340138f42004a027c14f00e9013603e80748063089403640258caa035c01240138026186a012c5b10caa00941cd8003001a1c8c32782290cb500964ac8654800717a408380030c7619540758187000600344ab807f01361a72001c003004300d431d40038bd218ec00180210caa0004460800d0b821a8c09b869f12ae1aca010c63b000619540338655001a1acc018875307ea0f9444f886d105e21840b380830dd1000e327800d0006008403e865a804300342fc8305026e16342724003801a01f4001863b0c9e003432a8001004204c4351813703861a7c1d48173009a18bc09487e910e620940fd810903ea150c0d6835f00be009419181d2809b1a8c09b869f038601cc0588193025500861828325060a1c44317897101a61c3c1168235046e059c0b8813480071954006863b00fa013c006864f026e013409b800d0c761954001869f0042189a001c00d0c9e18ec00187e8809f1a8c2fb8629004321b40104003809e04dc0268173000621844b8404f8c5e247c05d404d8bf2163443a404182a6196a017c6b30cd90036052863b006a16c4020800d01aa1954027810f0cb2186c026802e809f010432a805312d21962020c0410199003632a804f05161964087863b0c9e00342d880418082196a017c243005e02e2027c63b012a013a042c001010a129204ac65501aa18ec06c829700260254068805300ed0366327800d012a014c32c85b101b2036c32d40d981b2034206dc013056e1e9206cc7c30e01034635180d10c5102e608b80b881ab03542f44067830e019a06ac655012a018402980d50d460afc34f40d5830e02544ad8922819b022c31d4067806a256c033405b807a1962026c0710099001e003805b0e390326359807c818b00c40a7406586ca03fc032811e817702ec31c40478cba1954067804681831acc2d840238046186a042c5610b610206042808104a102fe10380f68173028c135404d84ea0b2402685a0816f07a410280d9005102be15680c1015d027e04f81f2816b027c0c8405780ae1732059c4eb09b102be27582e2815b13ac20d40a58512197a051c8cf0cbd028610f865e813b144c32f409b8a0a197a04cc5090cbd024e287865e811f07f432f408589a2197a040c4cf0cbd01ce24b865e80df134c32f4045832e011202cc4730199012625582268087135c0714041931a050a014c46b005100fe0f482e680631e8c02040278a1e050a00ec739006a05bc354814b045a08040188043055d006601a801d0852020404580990032173401383bd03920e0445182b30c9e0c1c3a2865c804f009c00c85cd030200fc04c80190b9a034c0c080810ebe17e201fc0a10132060400c815e804f02041118019006a007432f8429011607bc0e1802708d6134c0c9821f04fa0a74120800b06ce01ac07a809d007e075200cc08b006a0074214865f014601640e1829d0032023c1c04019806a007432f84290116026405180590a7e070c120818d010a087c0b4846b00de0b6400c81af028a0e7c01f80488033134c0ae81d50136024c00c80730a0101be0c08035003a197c21480810116028c02c853f02de070c14e806f031a021410f816909a608740ba815d03aa026c052840708560fc432e40598116016405181810102026429f80038c9e069c001862a8147020432e862f0146026448f864e8147016404540a1818e178a04cc035003a02564c6865e811b1d5c317408b806a16c2040c035003a01fe281865e80eb060432d40219196216c010403580ea04dc01a865880eb014401a869d00a2071a01ac0510cb60144003865f006a) (ReplayFast.packedGroup 6 0x180010cb5000e0018005000e128a001c4790005001e1d08002800b0014004807d0cb200140198052800b000432d80070bd20134002400180020062004c0010c7500162d88021000300140498005004e00143fd8001000a16c432788b102a61972000c003001a102c0d28005001206f40058651064e000432e81db02a10006001840b000223a2006c1810009002e24886cd04ea0b2c45c803900760bc436a80588013000c0028137034a22a432c861b0b6219441938063057a05b2002c65b000a02940018009074a1d1a004c00d001617a400b80088017000c005800d83520016002865a8017006c3e6400580061ab432c809d0cb600140258463000b196c001800f000a005c02840058006001400680110026002c314401380060014006800f00230044026866a80230044004c0090c35004628f8658801b013c32d4005800a00341a2800f00050036006812500060014007c47f041e128a006c0050cb6000c00d820f0951001600282670cd90016026800d000a0d12006c0350121002e12a85f6801325940014007917a000e00180190006146c001801900061fec005865d0006223404940038cb60024003800300f60032001c0030266001c00485b10006009428f808909b900260048007002a000c03e8053000200b2004c011000e005400b800f013a0022007c015000e003c00b82a10115003e32e81830015001e32d8007001e0184003800f003a000c1458012803b001c142800e802b000c04240138c9e196400a863a801f001c000801d001e014c043400f801e197430d81210016004c187871d116a22743db80dd007a15e42ba401d8cba003c001883f0c9d003e00e800f000e014c004401d8006072c011865c801f001c007801f0026197402986590c76186c1f8801c803f001c052800f801e004600181ca801f001c32e8013054201e2003c0070cb5002e001864e800f000c03e40058e9600c2001c003000a009c00c40058cb60014005800700c1002e00280070516003c0058089012a128a003c1ab000a001c001800f005202d4359400f800a026400580050a3e022a005c04700160154001400784ea001a006c0110011001e03b81f9014d001600f80050006027c3594005800e00fc002800d0012196a006c08f005e01dc0518075001e00dc10d81b701020034020800a803f001402180a4801302240a74007800e00a4001801f0d65001e0158029000a001c052863b00121a8c314869d07e2031c00e4009800e0024052863b0cb2197400182bf0bc6031c359402b8052001432e802b008a023432c4045811e000c0178077014601d400781b7039e02041218275048a02fc02a819c8057000c003865907e205fa004c06f011e00bc03b80470442025c233400780de023c03b80a300ea001c0158008800f01dc0db802f0226001c12140438cba00a4002809d0cb205f43598002805700bc13b804300d6002a003c09704890016003802b033e00a4002865c801301dc03a800f00b9001603c803f0a82002403a8077001e00fc0ef8003005e01c413a82ab0daa094c12884170232001201fc07b000500b603d8086805700ac32d400984860022015c0070052000c01680170486022c004c00900d900a6041800380a20064001851b00a1000e0288019005207a40398137005e01dc0de89470966024c0db804900ca093c1ea800300be1b54033402980a200640498029110e1972014c04500a207a40398137005e01dc0148057082e056c07780f3128e090c01f84b104ea091403483d7016602b4178802b0201015e014807303d200643fd802f00ee07140c080471172251c2598221001606dc024824f07ae019c0cd88b70c5e18ac423867a808b014400c87fb00b6002c02b865c8083077c017807700820114121405d80fe0942022c04500b9025623b82ec8033006431d40878112128a028c65b006b0004252801b803616c2003c65d00a200d430d8083116e001c31d4051819a00d632e8051006a01e40414051806a05e4150404d80aa013201ac0350b8201443514035810e00d432d4091808e23f201ac03500f2186c20e84b700021d2c3d68311060222d43a6854902b21b3c2c380a9052e0cc203cc4b710961962011c0230e9900d63a682b300361b3c30d827500f200d2043c0870cb501ae26b806a810f021c009808b8e8e022622685e8810f021c32e40578e96015a043c185054101960ef8077038206dc08d83d70159000e05b8002801b01940014007801a001a007c00f000500160028002803300640014083824e000a014c029000501ae035800280ff03c4001403f807e000a03dc1b3000501de0d7800280eb021c0014073840a000a036c0ab000501a60b2800280cf15ac001405f80f6000a02cc059000501763a7800280b703fc001404d91a6000a023c0fd000501061bc8002807b00341d7403780ba000a017c4730005009606f800280271bdc001400d86da000e001802f05da003402f800300261d2c012402f805e009400180130e96011a017c02f0c76010401b8655030e005c2f440378c76003402088f30026009400182a90caa1ae400180250f420034061862f0986082c0488013004a1e4c33d40138006004c17680370c9e00f40604037850600be0178025809a193c001804d006e18ec00680bd0006013401b863b001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484682 : (runProg 6 (evenMask 217) (s2484682,get4 s2484682 0) p2484682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h58 h64 h74 h82 h94 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2484682 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1559,Z2791,Z4002⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R Z2112 u97 97),(R u57 Z3011 57),Z4148⟩,⟨(R u82 Z903 82),Z2339,Z3263,(R u82 Z903 82)⟩,⟨Z1221,Z2607,Z3691,Z1221⟩⟩,⟨⟨(R Z269 u5 5),Z1603,Z2863,Z4043⟩,⟨Z654,(R Z2193 u171 171),(R (R (R Z3073 u58 58) u64 64) u188 188),Z4164⟩,⟨Z970,Z2382,(R u128 Z3306 128),Z970⟩,⟨(R (R Z1363 u28 28) u155 155),Z2652,Z3868,(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z387,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u57 Z2924 57),Z4072⟩,⟨(R u71 Z749 71),Z2235,(R u57 Z3117 57),(R u71 Z749 71)⟩,⟨Z1058,Z2435,Z3382,Z1058⟩,⟨Z1429,(R Z2694 u100 100),Z3958,Z1429⟩⟩,⟨⟨Z496,Z2025,(R u121 Z2942 121),Z4132⟩,⟨Z799,(R u37 Z2278 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z799⟩,⟨(R u71 Z1174 71),(R u57 Z2499 57),Z3525,(R u71 Z1174 71)⟩,⟨(R u94 Z1536 94),Z2755,Z3980,(R u94 Z1536 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1564,Z2808,Z4010⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z3015 57),Z4152⟩,⟨Z917,Z2343,(R u128 Z3294 128),Z917⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2630,Z3754,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2875,Z4047⟩,⟨(R u7 Z707 7),Z2218,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R u7 Z707 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2389,(R u128 Z3310 128),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨Z1379,Z2660,Z3941,Z1379⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2930 121),Z4076⟩,⟨Z764,Z2250,Z3129,Z764⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2448,Z3388,(R (R (R Z1098 u18 18) u30 30) u150 150)⟩,⟨Z1440,(R u37 Z2706 37),Z3963,Z1440⟩⟩,⟨⟨(R Z519 u3 3),Z2051,(R u121 Z2973 121),Z4136⟩,⟨(R u1 Z823 1),(R u101 Z2304 101),(R u128 (R u94 Z3199 94) 128),(R u1 Z823 1)⟩,⟨Z1191,(R u121 Z2525 121),Z3610,Z1191⟩,⟨(R u94 Z1546 94),Z2764,(R (R Z3987 u36 36) u100 100),(R u94 Z1546 94)⟩⟩⟩,⟨⟨⟨Z141,Z1572,Z2824,Z4014⟩,⟨Z597,Z2145,(R u121 Z3029 121),Z4156⟩,⟨Z945,Z2349,(R u128 Z3298 128),Z945⟩,⟨(R u57 Z1248 57),Z2642,Z3795,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z336 7),(R u128 (R u94 Z1645 94) 128),(R u128 Z2887 128),Z4056⟩,⟨(R u7 Z719 7),Z2222,(R u128 Z3097 128),(R u7 Z719 7)⟩,⟨(R u82 Z999 82),(R Z2404 u39 39),Z3321,(R u82 Z999 82)⟩,⟨Z1390,Z2674,(R (R Z3948 u36 36) u100 100),Z1390⟩⟩,⟨⟨(R u65 Z431 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2934 121),(R (R Z4106 u36 36) u100 100)⟩,⟨Z772,Z2256,(R u121 Z3143 121),Z772⟩,⟨(R u7 Z1139 7),(R (R Z2458 u64 64) u176 176),Z3427,(R u7 Z1139 7)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u37 Z2719 37),Z3972,(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z529,(R u57 Z2074 57),(R u121 Z2978 121),Z4140⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z2316 101),(R (R Z3233 u64 64) u191 191),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1199,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3645,Z1199⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2768,Z3993,(R u94 (R Z1551 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z1585,Z2843,Z4035⟩,⟨(R Z625 u5 5),Z2177,(R u121 Z3039 121),Z4160⟩,⟨Z958,Z2367,(R u128 Z3302 128),Z958⟩,⟨(R u121 Z1279 121),Z2647,Z3824,(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1735 u33 33) u36 36),(R u57 Z2920 57),Z4063⟩,⟨(R u7 Z725 7),Z2227,(R u57 Z3110 57),(R u7 Z725 7)⟩,⟨Z1023,Z2415,Z3351,Z1023⟩,⟨Z1425,Z2680,Z3954,Z1425⟩⟩,⟨⟨(R u74 Z479 74),(R u37 Z1910 37),(R u121 Z2938 121),(R (R Z4110 u36 36) u100 100)⟩,⟨Z778,Z2265,Z3155,Z778⟩,⟨(R u7 Z1149 7),(R u128 Z2471 128),Z3501,(R u7 Z1149 7)⟩,⟨(R u94 Z1529 94),(R u101 Z2742 101),Z3976,(R u94 Z1529 94)⟩⟩,⟨⟨(R Z540 u67 67),(R u121 Z2100 121),(R u57 Z3001 57),Z4144⟩,⟨(R u65 Z853 65),Z2329,(R u128 Z3245 128),(R u65 Z853 65)⟩,⟨Z1212,Z2588,Z3668,Z1212⟩,⟨Z1555,Z2773,Z3997,Z1555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1560,Z2792,(R (R Z4005 u36 36) u100 100)⟩,⟨(R (R Z568 u10 10) u140 140),Z2117,(R u57 Z3012 57),Z4149⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2340,(R u128 Z3291 128),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1224,Z2613,Z3701,Z1224⟩⟩,⟨⟨(R Z270 u5 5),Z1606,Z2866,Z4044⟩,⟨Z656,Z2205,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4165⟩,⟨Z977,Z2383,(R u128 Z3307 128),Z977⟩,⟨(R (R Z1364 u28 28) u155 155),Z2654,Z3870,(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u57 Z2925 57),Z4073⟩,⟨(R u71 Z751 71),Z2236,(R u57 Z3118 57),(R u71 Z751 71)⟩,⟨(R Z1072 u69 69),Z2436,Z3384,(R Z1072 u69 69)⟩,⟨Z1430,(R Z2696 u100 100),Z3959,Z1430⟩⟩,⟨⟨Z503,Z2031,(R u121 Z2943 121),Z4133⟩,⟨Z801,(R u37 Z2285 37),(R (R (R Z3183 u30 30) u58 58) u190 190),Z801⟩,⟨(R u71 Z1175 71),(R u121 Z2516 121),Z3545,(R u71 Z1175 71)⟩,⟨(R u94 Z1540 94),Z2757,Z3982,(R u94 Z1540 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1566,Z2811,Z4011⟩,⟨(R u74 Z574 74),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z3026 121),Z4153⟩,⟨Z922,Z2345,(R u128 Z3295 128),Z922⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2632,Z3755,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),Z4048⟩,⟨(R u7 Z710 7),Z2219,(R u128 Z3084 128),(R u7 Z710 7)⟩,⟨(R (R Z995 u28 28) u148 148),Z2392,(R u128 Z3311 128),(R (R Z995 u28 28) u148 148)⟩,⟨Z1384,Z2662,Z3943,Z1384⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1891 101),(R u121 Z2931 121),Z4077⟩,⟨Z768,Z2252,(R u121 Z3132 121),Z768⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2450,Z3390,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨(R Z1441 u90 90),(R u37 Z2710 37),Z3965,(R Z1441 u90 90)⟩⟩,⟨⟨Z522,Z2064,(R u121 Z2974 121),Z4137⟩,⟨(R u1 Z827 1),(R u101 Z2307 101),Z3211,(R u1 Z827 1)⟩,⟨Z1193,(R u121 Z2529 121),Z3612,Z1193⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2765,Z3990,(R u94 (R Z1547 u90 90) 94)⟩⟩⟩,⟨⟨⟨Z155,Z1579,(R Z2829 u39 39),Z4015⟩,⟨Z602,(R u74 Z2158 74),(R u121 Z3036 121),Z4157⟩,⟨Z947,Z2351,(R u128 Z3299 128),Z947⟩,⟨(R u121 Z1274 121),Z2643,Z3816,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z339 7),Z1712,(R u128 Z2894 128),Z4058⟩,⟨(R u7 Z720 7),Z2223,Z3102,(R u7 Z720 7)⟩,⟨(R u82 Z1000 82),(R Z2408 u39 39),Z3322,(R u82 Z1000 82)⟩,⟨Z1391,Z2675,Z3951,Z1391⟩⟩,⟨⟨(R u74 Z467 74),(R u37 Z1907 37),(R u121 Z2935 121),(R (R Z4107 u36 36) u100 100)⟩,⟨Z774,Z2259,(R u121 Z3144 121),Z774⟩,⟨(R u7 Z1145 7),(R (R Z2459 u64 64) u176 176),Z3443,(R u7 Z1145 7)⟩,⟨(R (R Z1472 u30 30) u157 157),(R Z2722 u181 181),Z3973,(R (R Z1472 u30 30) u157 157)⟩⟩,⟨⟨Z531,(R Z2086 u33 33),(R u121 Z2980 121),Z4141⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 Z2317 101),(R (R Z3234 u64 64) u191 191),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1200,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3663,Z1200⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2769,Z3994,(R u94 (R Z1552 u90 90) 94)⟩⟩⟩,⟨⟨⟨Z184,Z1586,(R Z2856 u103 103),(R (R Z4038 u36 36) u100 100)⟩,⟨Z635,Z2183,(R u121 Z3040 121),Z4161⟩,⟨Z961,Z2368,(R u128 Z3303 128),Z961⟩,⟨(R u121 Z1280 121),Z2648,Z3825,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1755,(R u57 Z2921 57),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u71 Z742 71),Z2229,(R u57 Z3111 57),(R u71 Z742 71)⟩,⟨Z1030,Z2420,Z3353,Z1030⟩,⟨Z1426,Z2682,Z3955,Z1426⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u37 Z1913 37),(R u121 Z2939 121),(R (R Z4111 u36 36) u100 100)⟩,⟨Z780,Z2268,Z3158,Z780⟩,⟨(R u71 Z1163 71),Z2483,Z3505,(R u71 Z1163 71)⟩,⟨(R u94 Z1530 94),Z2748,Z3977,(R u94 Z1530 94)⟩⟩,⟨⟨(R Z541 u67 67),(R u121 Z2102 121),(R u57 Z3002 57),Z4145⟩,⟨(R u82 Z891 82),Z2330,(R u128 Z3246 128),(R u82 Z891 82)⟩,⟨Z1213,Z2594,Z3670,Z1213⟩,⟨Z1556,Z2776,Z3998,Z1556⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1562,Z2795,Z4008⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z2118,(R u57 Z3013 57),Z4150⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2341,(R u128 Z3292 128),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1225,(R Z2615 u179 179),Z3746,Z1225⟩⟩,⟨⟨(R u7 Z304 7),Z1614,Z2869,Z4045⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z2214,(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z4166⟩,⟨Z989,Z2385,(R u128 Z3308 128),Z989⟩,⟨(R (R Z1365 u28 28) u155 155),Z2656,Z3939,(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u57 Z2926 57),Z4074⟩,⟨Z758,Z2239,(R u57 Z3123 57),Z758⟩,⟨Z1076,Z2439,Z3385,Z1076⟩,⟨Z1438,Z2700,Z3960,Z1438⟩⟩,⟨⟨Z512,(R (R Z2033 u36 36) u39 39),(R u121 Z2944 121),Z4134⟩,⟨Z802,(R u37 Z2290 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z802⟩,⟨Z1184,(R u121 Z2519 121),Z3548,Z1184⟩,⟨(R u94 Z1541 94),Z2758,Z3983,(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1568,Z2815,Z4012⟩,⟨(R u74 Z575 74),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3027 121),Z4154⟩,⟨Z926,Z2346,(R u128 Z3296 128),Z926⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2639,Z3756,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2883 u64 64) u184 184),Z4049⟩,⟨(R u7 Z713 7),Z2220,(R u128 Z3090 128),(R u7 Z713 7)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2394,(R u128 Z3314 128),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨Z1388,Z2665,Z3944,Z1388⟩⟩,⟨⟨(R u65 Z427 65),(R u101 Z1892 101),(R u121 Z2932 121),Z4078⟩,⟨Z770,Z2253,(R u121 Z3138 121),Z770⟩,⟨(R u7 Z1135 7),Z2453,Z3424,(R u7 Z1135 7)⟩,⟨Z1447,(R u37 Z2712 37),(R (R Z3968 u36 36) u100 100),Z1447⟩⟩,⟨⟨Z523,(R u57 Z2067 57),(R u121 Z2975 121),Z4138⟩,⟨(R u1 Z830 1),(R u101 Z2311 101),Z3230,(R u1 Z830 1)⟩,⟨Z1196,Z2541,Z3613,Z1196⟩,⟨(R u94 (R Z1548 u90 90) 94),Z2766,Z3991,(R u94 (R Z1548 u90 90) 94)⟩⟩⟩,⟨⟨⟨Z158,Z1580,Z2833,Z4016⟩,⟨Z609,Z2164,(R u121 Z3037 121),Z4158⟩,⟨Z948,Z2356,(R u128 Z3300 128),Z948⟩,⟨(R u121 Z1276 121),Z2644,Z3820,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1729,Z2908,Z4060⟩,⟨(R u7 Z722 7),Z2224,Z3105,(R u7 Z722 7)⟩,⟨Z1006,Z2409,Z3324,Z1006⟩,⟨Z1392,Z2677,Z3952,Z1392⟩⟩,⟨⟨(R u74 Z470 74),(R u37 Z1908 37),(R u121 Z2936 121),(R (R Z4108 u36 36) u100 100)⟩,⟨Z775,Z2261,(R u121 Z3149 121),Z775⟩,⟨(R u7 Z1146 7),(R (R Z2460 u64 64) u176 176),Z3469,(R u7 Z1146 7)⟩,⟨Z1499,(R u101 Z2729 101),Z3974,Z1499⟩⟩,⟨⟨Z535,(R u121 Z2093 121),Z2999,Z4142⟩,⟨(R u65 Z849 65),(R u101 Z2320 101),(R (R Z3235 u64 64) u191 191),(R u65 Z849 65)⟩,⟨Z1202,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3665,Z1202⟩,⟨Z1553,Z2770,Z3995,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1590,Z2859,Z4041⟩,⟨(R Z647 u69 69),Z2188,(R u121 Z3041 121),Z4162⟩,⟨(R Z964 u67 67),Z2372,(R u128 Z3304 128),(R Z964 u67 67)⟩,⟨(R Z1282 u90 90),Z2649,Z3854,(R Z1282 u90 90)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1760 u66 66) u97 97) u100 100),(R u57 Z2922 57),Z4070⟩,⟨(R u71 Z746 71),Z2230,(R u57 Z3112 57),(R u71 Z746 71)⟩,⟨(R Z1046 u5 5),(R Z2430 u103 103),Z3372,(R Z1046 u5 5)⟩,⟨Z1427,Z2688,Z3956,Z1427⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R Z1931 u166 166),(R u121 Z2940 121),(R (R Z4112 u36 36) u100 100)⟩,⟨Z788,(R Z2271 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z788⟩,⟨(R u71 Z1167 71),(R u57 Z2490 57),Z3519,(R u71 Z1167 71)⟩,⟨(R u94 Z1534 94),Z2753,Z3978,(R u94 Z1534 94)⟩⟩,⟨⟨Z546,(R u121 Z2106 121),(R u57 Z3003 57),Z4146⟩,⟨(R u82 Z894 82),Z2332,(R u128 Z3247 128),(R u82 Z894 82)⟩,⟨Z1215,Z2595,Z3689,Z1215⟩,⟨Z1557,Z2780,Z4000,Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1563,Z2806,Z4009⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R (R Z2138 u58 58) u170 170),(R u57 Z3014 57),Z4151⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2342,(R u128 Z3293 128),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1227,(R Z2616 u179 179),Z3752,Z1227⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2872,Z4046⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z2217,(R (R (R Z3076 u28 28) u58 58) u188 188),Z4167⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2388,(R u128 Z3309 128),(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨Z1372,Z2658,Z3940,Z1372⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4075⟩,⟨Z761,Z2242,(R u57 Z3124 57),Z761⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2442,Z3386,(R (R (R Z1097 u18 18) u30 30) u150 150)⟩,⟨Z1439,(R u37 Z2703 37),Z3961,Z1439⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z2034 u36 36) u39 39),(R u121 Z2945 121),Z4135⟩,⟨Z811,(R u37 Z2291 37),(R u128 (R u94 Z3188 94) 128),Z811⟩,⟨Z1187,(R u121 Z2523 121),Z3551,Z1187⟩,⟨(R u94 Z1542 94),Z2762,Z3984,(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1569,Z2817,Z4013⟩,⟨(R u74 Z576 74),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z3028 121),Z4155⟩,⟨(R Z940 u3 3),Z2348,(R u128 Z3297 128),(R Z940 u3 3)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2641,Z3757,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z334,(R u128 (R u94 Z1636 94) 128),(R (R Z2884 u64 64) u184 184),(R (R Z4053 u36 36) u100 100)⟩,⟨(R u7 Z714 7),Z2221,(R u128 Z3095 128),(R u7 Z714 7)⟩,⟨(R u82 Z997 82),Z2401,Z3318,(R u82 Z997 82)⟩,⟨Z1389,(R Z2670 u36 36),Z3945,Z1389⟩⟩,⟨⟨(R u65 Z428 65),(R u101 Z1901 101),(R u121 Z2933 121),(R (R Z4105 u36 36) u100 100)⟩,⟨Z771,Z2255,(R u121 Z3142 121),Z771⟩,⟨(R u7 Z1137 7),(R (R Z2456 u64 64) u176 176),Z3425,(R u7 Z1137 7)⟩,⟨(R (R Z1469 u30 30) u157 157),(R u37 Z2716 37),Z3971,(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨Z525,(R u57 Z2070 57),(R u121 Z2977 121),Z4139⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z2313 101),(R (R Z3232 u64 64) u191 191),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1197,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3635,Z1197⟩,⟨(R u94 (R Z1549 u90 90) 94),Z2767,Z3992,(R u94 (R Z1549 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1584,Z2837,Z4034⟩,⟨(R Z621 u5 5),Z2170,(R u121 Z3038 121),Z4159⟩,⟨Z952,Z2366,(R u128 Z3301 128),Z952⟩,⟨(R u121 Z1277 121),Z2645,Z3823,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z342 7),Z1732,(R u57 Z2919 57),Z4061⟩,⟨(R u7 Z723 7),Z2226,(R u57 Z3106 57),(R u7 Z723 7)⟩,⟨Z1021,Z2414,Z3328,Z1021⟩,⟨Z1393,Z2678,Z3953,Z1393⟩⟩,⟨⟨(R u74 Z473 74),(R u37 Z1909 37),(R u121 Z2937 121),(R (R Z4109 u36 36) u100 100)⟩,⟨Z777,Z2262,(R u121 Z3150 121),Z777⟩,⟨(R u7 Z1148 7),(R (R Z2461 u64 64) u176 176),Z3472,(R u7 Z1148 7)⟩,⟨(R u94 Z1528 94),(R u101 Z2740 101),Z3975,(R u94 Z1528 94)⟩⟩,⟨⟨Z538,(R u121 Z2096 121),(R u57 Z3000 57),Z4143⟩,⟨(R u65 Z851 65),Z2325,(R (R Z3236 u64 64) u191 191),(R u65 Z851 65)⟩,⟨Z1205,Z2570,Z3666,Z1205⟩,⟨Z1554,Z2771,Z3996,Z1554⟩⟩⟩,⟨⟨⟨Z266,Z1592,Z2860,Z4042⟩,⟨Z652,(R Z2191 u171 171),Z3052,Z4163⟩,⟨(R Z966 u67 67),Z2374,(R u128 Z3305 128),(R Z966 u67 67)⟩,⟨Z1341,Z2651,Z3866,Z1341⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1761 u66 66) u97 97) u100 100),(R u57 Z2923 57),Z4071⟩,⟨(R u71 Z748 71),Z2233,(R u57 Z3116 57),(R u71 Z748 71)⟩,⟨(R Z1049 u5 5),(R Z2432 u103 103),Z3373,(R Z1049 u5 5)⟩,⟨Z1428,Z2691,Z3957,Z1428⟩⟩,⟨⟨Z493,Z2011,(R u121 Z2941 121),(R (R Z4113 u36 36) u100 100)⟩,⟨Z790,Z2276,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z790⟩,⟨(R u71 Z1172 71),(R u57 Z2493 57),Z3524,(R u71 Z1172 71)⟩,⟨(R u94 Z1535 94),Z2754,Z3979,(R u94 Z1535 94)⟩⟩,⟨⟨Z553,(R u121 Z2109 121),(R u57 Z3010 57),Z4147⟩,⟨(R u82 Z897 82),Z2335,Z3253,(R u82 Z897 82)⟩,⟨Z1220,Z2601,Z3690,Z1220⟩,⟨Z1558,Z2783,Z4001,Z1558⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484682 ok2484682)
