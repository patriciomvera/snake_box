import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 548883) (lf 1499289) (lf 62129454243881) (lf 116559507521576)) (node (lf 14161191059) (lf 1630279) (lf 62129856946257) (lf 131956697071716)) (node (lf 12819095707) (lf 1744981) (lf 3162383) (lf 12819095707)) (node (lf 58827831877675) (lf 139103322218715) (lf 3440993) (lf 58827831877675))) (node (node (lf 13221568645) (lf 35738222026781) (lf 132506789388457) (lf 12483739706)) (node (lf 1237015) (lf 8560262138234951729288) (lf 1728691) (lf 1237015)) (node (lf 53330676293649) (lf 8191327264458147414166) (lf 3244315) (lf 53330676293649)) (node (lf 90673421238059478307602444) (lf 6510338139) (lf 3539313) (lf 90673421238059478307602444))) (node (node (lf 40134926082057) (lf 864796144030826654) (lf 62129722712165) (lf 16644571200)) (node (lf 32437673631771) (lf 14832738501) (lf 1711436585126035516) (lf 32437673631771)) (node (lf 55528357437477) (lf 119311441764553) (lf 3359035) (lf 55528357437477)) (node (lf 35737416622125) (lf 9445746397716005191840) (lf 11543830572) (lf 35737416622125))) (node (node (lf 5435957261) (lf 1613893) (lf 139104127590605) (lf 15033172047)) (node (lf 85837127663781805736280084) (lf 53331750395921) (lf 141303956250849) (lf 85837127663781805736280084)) (node (lf 10847144907794593103878) (lf 14832853147) (lf 3457357) (lf 10847144907794593103878)) (node (lf 1466531) (lf 1044961022799544484) (lf 92369446043676) (lf 1466531)))) (node (node (node (lf 1335429) (lf 2039961) (lf 57731139051561) (lf 126455112319016)) (node (lf 1220629) (lf 7896134315035445444742) (lf 13577312604388730732592) (lf 16644882534)) (node (lf 1318945) (lf 121510599237843) (lf 3293455) (lf 1318945)) (node (lf 129205167038635) (lf 123709890928845) (lf 3539297) (lf 129205167038635))) (node (node (lf 13221798021) (lf 68723839311917) (lf 132506789159081) (lf 13423263816)) (node (lf 118209782145171) (lf 1794243) (lf 827477) (lf 118209782145171)) (node (lf 8265006124671490523280) (lf 9076798001593970114710) (lf 3440925) (lf 8265006124671490523280)) (node (lf 1062944631225090188) (lf 6376054815) (lf 3219847) (lf 1062944631225090188))) (node (node (lf 24740957921293) (lf 11806208975238779502624) (lf 68726792233005) (lf 15302418532)) (node (lf 10404369013426501148690) (lf 663631) (lf 17181941980) (lf 10404369013426501148690)) (node (lf 15369281699) (lf 136903762043081) (lf 3440961) (lf 15369281699)) (node (lf 35737416605713) (lf 15772459235) (lf 1695879) (lf 35737416605713))) (node (node (lf 5436219409) (lf 55531042086981) (lf 8855504637150434525356) (lf 123159530176596)) (node (lf 88521223348365) (lf 62128917192721) (lf 3195139) (lf 88521223348365)) (node (lf 8486285992611741450374) (lf 999920078253867162) (lf 3391829) (lf 8486285992611741450374)) (node (lf 12282388627) (lf 1612349146718330950) (lf 13087506460) (lf 12282388627)))) (node (node (node (lf 1335443) (lf 1414164371881811994) (lf 128108608659657) (lf 102266124582956)) (node (lf 46731190542357) (lf 44535120437257) (lf 9445818464107210014928) (lf 46731190542357)) (node (lf 35736342732825) (lf 990910679573217428) (lf 3277079) (lf 35736342732825)) (node (lf 1417261) (lf 123709890863261) (lf 3424615) (lf 1417261))) (node (node (lf 581639) (lf 4362592303) (lf 7449976939) (lf 14362787926)) (node (lf 1253401) (lf 5436448837) (lf 16577781975) (lf 1253401)) (node (lf 2886000675) (lf 53332287348809) (lf 3424553) (lf 2886000675)) (node (lf 16040468655) (lf 1008928926440472734) (lf 3383707) (lf 16040468655))) (node (node (lf 95118293082253) (lf 1441187619047604256) (lf 139104127639781) (lf 116561655005256)) (node (lf 120409073868947) (lf 1712335) (lf 25636487262) (lf 120409073868947)) (node (lf 15369314469) (lf 136904298930377) (lf 3547567) (lf 15369314469)) (node (lf 62126769446929) (lf 15772442787) (lf 16107233392) (lf 62126769446929))) (node (node (lf 11879456905) (lf 117111478853765) (lf 7584210991) (lf 16644735060)) (node (lf 990878240020267148) (lf 132506252353737) (lf 3326211) (lf 990878240020267148)) (node (lf 10920940892388331929636) (lf 53332555816989) (lf 3424599) (lf 10920940892388331929636)) (node (lf 1351829) (lf 8781695141208057757862) (lf 125354795368476) (lf 1351829)))) (node (node (node (lf 4630585349) (lf 104466155454618) (lf 136904835915977) (lf 116559775957036)) (node (lf 10537312389) (lf 99135754527527676485861384) (lf 2023651) (lf 10537312389)) (node (lf 53330676293661) (lf 1761367) (lf 3424537) (lf 53330676293661)) (node (lf 90671650296583557193433100) (lf 139103053652125) (lf 3441009) (lf 90671650296583557193433100))) (node (node (lf 1630343) (lf 106115691405487) (lf 16040943787) (lf 16107618416)) (node (lf 10330573015638421454856) (lf 5167947789) (lf 17249018089) (lf 10330573015638421454856)) (node (lf 15235113123) (lf 53332287332377) (lf 3309867) (lf 15235113123)) (node (lf 12819226791) (lf 12986944727638820388896) (lf 3539327) (lf 12819226791))) (node (node (lf 1302673) (lf 1614019) (lf 132507057823949) (lf 126457259802696)) (node (lf 51129237069845) (lf 1712209) (lf 141304224751857) (lf 51129237069845)) (node (lf 8412490009117514285188) (lf 1794139) (lf 3195211) (lf 8412490009117514285188)) (node (lf 132503030833297) (lf 13134568226422339960868) (lf 13087473688) (lf 132503030833297))) (node (node (lf 1812111379) (lf 125908377182341) (lf 132507192090855) (lf 16644751446)) (node (lf 6375596059) (lf 14295916691) (lf 3547567) (lf 6375596059)) (node (lf 11879653541) (lf 68725987057693) (lf 3318163) (lf 11879653541)) (node (lf 105015642742935) (lf 1908841) (lf 12215189544) (lf 105015642742935))))) (node (node (node (node (lf 548899) (lf 2039991) (lf 57731273269289) (lf 117659019165736)) (node (lf 10403111059) (lf 56630687899719) (lf 62129856716849) (lf 16644866148)) (node (lf 14966579355) (lf 51132995510293) (lf 3211535) (lf 14966579355)) (node (lf 10994736874783114616866) (lf 123709890977949) (lf 3473761) (lf 10994736874783114616866))) (node (node (lf 10000375941) (lf 68723839311931) (lf 136904835899593) (lf 12886392896)) (node (lf 47830433718291) (lf 8560262142083443769480) (lf 135255098540210) (lf 47830433718291)) (node (lf 123705863954589) (lf 9076798002144061571222) (lf 3277083) (lf 123705863954589)) (node (lf 130303739125925) (lf 6510338135) (lf 3252619) (lf 130303739125925))) (node (node (lf 79791760605864921497911300) (lf 1581121) (lf 68726792478765) (lf 14227767363)) (node (lf 32437539397651) (lf 15906480325) (lf 141304224653533) (lf 32437539397651)) (node (lf 11342749859) (lf 136903762043093) (lf 3350935) (lf 11342749859)) (node (lf 35737416622121) (lf 9445746397715736690848) (lf 1490951) (lf 35737416622121))) (node (node (lf 2214731785) (lf 46734412161093) (lf 139104127590573) (lf 16107823216)) (node (lf 85837127663781805736280076) (lf 62128917192777) (lf 1157563659344150720) (lf 85837127663781805736280076)) (node (lf 127005875298467) (lf 14967070931) (lf 3178833) (lf 127005875298467)) (node (lf 1466515) (lf 1062975421309026468) (lf 94568469331996) (lf 1466515)))) (node (node (node (lf 1597573) (lf 1116998272919339160) (lf 62129453998121) (lf 131952670539816)) (node (lf 15944596496403) (lf 8486430125394151096454) (lf 141303419363565) (lf 16644964464)) (node (lf 35736342749209) (lf 119311307530437) (lf 3326223) (lf 35736342749209)) (node (lf 129205167055019) (lf 139103322218709) (lf 3391845) (lf 129205167055019))) (node (node (lf 73735) (lf 68723839311901) (lf 9150634525732254580904) (lf 1491023)) (node (lf 118209782210711) (lf 1925339) (lf 16712130791) (lf 118209782210711)) (node (lf 1335331) (lf 1777753) (lf 3522845) (lf 1335331)) (node (lf 1062946280693858444) (lf 105784551419033653416149022) (lf 3391869) (lf 1062946280693858444))) (node (node (lf 42334217805837) (lf 1441187619047702576) (lf 132507057873125) (lf 16107724912)) (node (lf 102815008792731) (lf 647239) (lf 16980476124) (lf 102815008792731)) (node (lf 11611218085) (lf 123709622493385) (lf 3473729) (lf 11611218085)) (node (lf 62126769446957) (lf 15369789603) (lf 14227767303) (lf 62126769446957))) (node (node (lf 82209907429036952849055752) (lf 117111747322053) (lf 1957999) (lf 125358553464916)) (node (lf 121506572181645) (lf 101553310987325458780586000) (lf 3227907) (lf 121506572181645)) (node (lf 1384489) (lf 1810525) (lf 3424597) (lf 1384489)) (node (lf 12550824099) (lf 1612349146718330918) (lf 13892812828) (lf 12550824099)))) (node (node (node (lf 1597587) (lf 11584834534455803985946) (lf 136905372803303) (lf 11543273516)) (node (lf 46730922074117) (lf 99135754527527676485877828) (lf 8892402629997261095088) (lf 46730922074117)) (node (lf 53328528777241) (lf 972894631594852500) (lf 3326231) (lf 53328528777241)) (node (lf 33538393350181) (lf 139103322218653) (lf 3506535) (lf 33538393350181))) (node (node (lf 1122439) (lf 4362592287) (lf 7449960491) (lf 15033876576)) (node (lf 10330320810210796666888) (lf 6241787981) (lf 16577781943) (lf 10330320810210796666888)) (node (lf 11208532131) (lf 53332287348761) (lf 3457321) (lf 11208532131)) (node (lf 11745452199) (lf 1843297) (lf 3408255) (lf 11745452199))) (node (node (lf 95118293049477) (lf 1441187618913386528) (lf 130307900350637) (lf 117661166649416)) (node (lf 981871590655615122) (lf 1695943) (lf 25636487230) (lf 981871590655615122)) (node (lf 11611185285) (lf 9150562459341049888920) (lf 3342663) (lf 11611185285)) (node (lf 91882494582086001678942224) (lf 8634112179769926238370) (lf 2031623) (lf 91882494582086001678942224))) (node (node (lf 14026940553) (lf 125907571875973) (lf 7449960551) (lf 138552693194836)) (node (lf 990879889489035404) (lf 8855378520966094717072) (lf 3350935) (lf 990879889489035404)) (node (lf 10920940888539839889416) (lf 51133398294557) (lf 3490135) (lf 10920940888539839889416)) (node (lf 11946721428) (lf 9076843046387410583718) (lf 131951865233436) (lf 11946721428)))) (node (node (node (lf 1409392645) (lf 104466155389082) (lf 128108608430249) (lf 125355869110316)) (node (lf 14295474325) (lf 128106595147973) (lf 2023635) (lf 14295474325)) (node (lf 35736342700049) (lf 1540282755513507910) (lf 3473689) (lf 35736342700049)) (node (lf 90673421238059478307651620) (lf 8265136760400524181660) (lf 3457393) (lf 90673421238059478307651620))) (node (node (lf 22541666164741) (lf 106115691405471) (lf 15772442795) (lf 2031798)) (node (lf 10330573015638421438472) (lf 100344827939109294114897932) (lf 17249018073) (lf 10330573015638421438472)) (node (lf 8338730055520019054755) (lf 48933972287513) (lf 3391789) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 141302345490653) (lf 10201653272) (lf 16040452263))) (node (node (lf 1433759) (lf 1630403) (lf 132507057823917) (lf 131954818023496)) (node (lf 51129237020685) (lf 53331750395977) (lf 141304224751841) (lf 51129237020685)) (node (lf 1368103) (lf 6376087579) (lf 3244363) (lf 1368103)) (node (lf 8855301943827497287824) (lf 130307766132963) (lf 126454038577176) (lf 8855301943827497287824))) (node (node (lf 1812127763) (lf 7822338331541218279556) (lf 1080995317913600174) (lf 131956428636256)) (node (lf 6375596055) (lf 14698602707) (lf 3326217) (lf 6375596055)) (node (lf 1400875) (lf 51132995575837) (lf 3342687) (lf 1400875)) (node (lf 9076653868811560468630) (lf 62129454243941) (lf 13087604776) (lf 9076653868811560468630))))) (node (node (node (node (lf 9518817198302440767492) (lf 2040001) (lf 62129454227529) (lf 123156577386536)) (node (lf 14161240211) (lf 98530627489893313900199942) (lf 13577312605488510992432) (lf 138553766936676)) (node (lf 14966579351) (lf 6241820693) (lf 3244303) (lf 14966579351)) (node (lf 102816082665643) (lf 139103053766869) (lf 3490145) (lf 102816082665643))) (node (node (lf 13221601413) (lf 33539064438813) (lf 128108474212521) (lf 1491011)) (node (lf 47830836387863) (lf 12175328519692063703106) (lf 1024101) (lf 47830836387863)) (node (lf 123705863938193) (lf 9076770979996205891734) (lf 3326235) (lf 123705863938193)) (node (lf 130303739076749) (lf 6510338079) (lf 3449251) (lf 130303739076749))) (node (node (lf 6198790635083801870468) (lf 35738356260913) (lf 62129722662957) (lf 14228676692)) (node (lf 50031738724379) (lf 13758931085) (lf 140754468831452) (lf 50031738724379)) (node (lf 11611185315) (lf 123709622509769) (lf 3375425) (lf 11611185315)) (node (lf 35737416605737) (lf 9445746396616225063072) (lf 1491079) (lf 35737416605737))) (node (node (lf 3288473609) (lf 55530505183301) (lf 130307497500845) (lf 2031695)) (node (lf 85837127663781805736230924) (lf 53331750363153) (lf 1157563658807279808) (lf 85837127663781805736230924)) (node (lf 127005875364007) (lf 14967070875) (lf 3211601) (lf 127005875364007)) (node (lf 12550856883) (lf 1062977070777794724) (lf 12215091228) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 1531963) (lf 132506789404901) (lf 16644374568)) (node (lf 46730922074131) (lf 8486466157489704943750) (lf 141303419347153) (lf 16913465468)) (node (lf 53330676293663) (lf 117112149942421) (lf 3490065) (lf 53330676293663)) (node (lf 129205167022243) (lf 123709890928797) (lf 3424613) (lf 129205167022243))) (node (node (lf 188423) (lf 1564735) (lf 9150666052578913616040) (lf 1695926)) (node (lf 6715326495144419672198) (lf 1053962173398220994) (lf 16712130775) (lf 6715326495144419672198)) (node (lf 2617548835) (lf 53332287348821) (lf 3227943) (lf 2617548835)) (node (lf 7449485359) (lf 123710025195735) (lf 3416479) (lf 7449485359))) (node (node (lf 9887797112474236461060) (lf 1441187619047702560) (lf 139104396091627) (lf 2031683)) (node (lf 102814874558611) (lf 778319) (lf 140754468831452) (lf 102814874558611)) (node (lf 125905692598437) (lf 136904298930389) (lf 3506497) (lf 125905692598437)) (node (lf 35737416572945) (lf 15772475619) (lf 14228185172) (lf 35737416572945))) (node (node (lf 14026940557) (lf 125907840344261) (lf 7584211051) (lf 126458065109076)) (node (lf 990879889489084564) (lf 101553901283135817486237712) (lf 3252619) (lf 990879889489084564)) (node (lf 26940786647049) (lf 53332555817045) (lf 3539285) (lf 26940786647049)) (node (lf 12550824083) (lf 9076870068535266394310) (lf 116558702215196) (lf 12550824083)))) (node (node (node (lf 1597603) (lf 1414164371814563866) (lf 132506789404873) (lf 13087637548)) (node (lf 10537312403) (lf 99135754527523827993837576) (lf 9445818464106941382832) (lf 10537312403)) (node (lf 35736342732817) (lf 990909030104334484) (lf 3375385) (lf 35736342732817)) (node (lf 33538393350157) (lf 139103053717709) (lf 3285391) (lf 33538393350157))) (node (node (lf 1237127) (lf 4228341807) (lf 16040960235) (lf 15302312036)) (node (lf 10330573015638421454868) (lf 7315529805) (lf 16577650871) (lf 10330573015638421454868)) (node (lf 15235063971) (lf 48934106505241) (lf 3506473) (lf 15235063971)) (node (lf 12819226795) (lf 12986944728738600517664) (lf 3441023) (lf 12819226795))) (node (node (lf 112711552966797) (lf 565315) (lf 139104127639725) (lf 123158724870216)) (node (lf 1286173) (lf 1827023) (lf 25636356158) (lf 1286173)) (node (lf 15369347237) (lf 9150593986187843141784) (lf 3424585) (lf 15369347237)) (node (lf 132503030849709) (lf 1876069) (lf 2031751) (lf 132503030849709))) (node (node (lf 14027071633) (lf 125908377247941) (lf 7449960495) (lf 123159664394326)) (node (lf 2080595991) (lf 14430150867) (lf 3449251) (lf 2080595991)) (node (lf 10920940892388331929608) (lf 53332555767885) (lf 3211615) (lf 10920940892388331929608)) (node (lf 12819292311) (lf 9076870068535266164902) (lf 16644276252) (lf 12819292311)))) (node (node (node (lf 4630618117) (lf 102816283967642) (lf 136905372803301) (lf 131952938975276)) (node (lf 14295408773) (lf 128107668906183) (lf 1859795) (lf 14295408773)) (node (lf 53328528744465) (lf 1540282755513507862) (lf 3522841) (lf 53328528744465)) (node (lf 90673421238059478307651596) (lf 1826911) (lf 3482023) (lf 90673421238059478307651596))) (node (node (lf 22541666230281) (lf 105015911309487) (lf 1071986469458690218) (lf 16912924796)) (node (lf 10805780617) (lf 14027432133) (lf 1153058410315186392) (lf 10805780617)) (node (lf 1351717) (lf 53332287234073) (lf 3178801) (lf 1351717)) (node (lf 16040583343) (lf 9445746397716005191888) (lf 10470088732) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 1728707) (lf 139104396091597) (lf 16644636744)) (node (lf 85835946946058649289785356) (lf 44535388905489) (lf 141304224751809) (lf 85835946946058649289785356)) (node (lf 56627600613411) (lf 14967087323) (lf 3342667) (lf 56627600613411)) (node (lf 1499315) (lf 1062977070778040516) (lf 131951596797976) (lf 1499315))) (node (node (lf 10134659219) (lf 8412634141899923931268) (lf 1076488969238724782) (lf 16644833376)) (node (lf 12819112095) (lf 14430134419) (lf 3178765) (lf 12819112095)) (node (lf 32438747504683) (lf 68725718491165) (lf 3375457) (lf 32438747504683)) (node (lf 1581239) (lf 57731273498665) (lf 109962437656616) (lf 1581239))))) (node (node (node (node (lf 1204357) (lf 2039977) (lf 62129454227497) (lf 125355600674856)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 13577312605488242360368) (lf 131956831289446)) (node (lf 14966841503) (lf 12544200349672429617172) (lf 3260687) (lf 14966841503)) (node (lf 102815948431523) (lf 139103053766813) (lf 3514795) (lf 102815948431523))) (node (node (lf 13221666949) (lf 35738221912093) (lf 136905372803273) (lf 1597622)) (node (lf 10256777031044682629126) (lf 1925325) (lf 1024085) (lf 10256777031044682629126)) (node (lf 8265006124671624773784) (lf 9076798002144061472918) (lf 3391773) (lf 8265006124671624773784)) (node (lf 1062946280693907620) (lf 6376087639) (lf 3187075) (lf 1062946280693907620))) (node (node (lf 1155085) (lf 35738356260897) (lf 68727060930605) (lf 15301640259)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 17181941996) (lf 10404368998033204142098)) (node (lf 125905692565667) (lf 136904298930391) (lf 3408193) (lf 125905692565667)) (node (lf 26941055115281) (lf 15504023779) (lf 1597575) (lf 26941055115281))) (node (node (lf 5435957257) (lf 55531042054213) (lf 139104127393965) (lf 2031823)) (node (lf 121506572230805) (lf 62127843385361) (lf 1157561459784024256) (lf 121506572230805)) (node (lf 6715398561535624495238) (lf 14698569883) (lf 3342673) (lf 6715398561535624495238)) (node (lf 12282388643) (lf 1892455) (lf 102265050841116) (lf 12282388643)))) (node (node (node (lf 1335431) (lf 1414164371881812010) (lf 136904835916005) (lf 12215222316)) (node (lf 15944596496389) (lf 1646665) (lf 141303419314353) (lf 15944596496389)) (node (lf 18143888220177) (lf 990910679573217476) (lf 3211543) (lf 18143888220177)) (node (lf 1053937981860438178) (lf 139103322218701) (lf 3359079) (lf 1053937981860438178))) (node (node (lf 319495) (lf 4362592315) (lf 1925227) (lf 14228570196)) (node (lf 7895918115861830975622) (lf 1679437) (lf 16712130743) (lf 7895918115861830975622)) (node (lf 2885984291) (lf 48934106603545) (lf 3309863) (lf 2885984291)) (node (lf 7449468971) (lf 1008928926708908190) (lf 3359103) (lf 7449468971))) (node (node (lf 9887797121270329483268) (lf 11806208975238779502624) (lf 132507057873069) (lf 2031811)) (node (lf 120409073885339) (lf 909391) (lf 7449862207) (lf 120409073885339)) (node (lf 11342749829) (lf 136903762026697) (lf 3522881) (lf 11342749829)) (node (lf 62126769446953) (lf 15504007331) (lf 15301927012) (lf 62126769446953))) (node (node (lf 10805715081) (lf 125908377215173) (lf 7584211047) (lf 131955623329876)) (node (lf 990879889489084556) (lf 132505178579145) (lf 3293443) (lf 990879889489084556)) (node (lf 10920688686960707141640) (lf 68725987057755) (lf 3359063) (lf 10920688686960707141640)) (node (lf 1466533) (lf 9076870068535266394278) (lf 123155772080156) (lf 1466533)))) (node (node (node (lf 873787397950718084) (lf 104466155454634) (lf 132506789404841) (lf 13892943916)) (node (lf 14295408787) (lf 99135754527527676485877768) (lf 9445818463007429755056) (lf 14295408787)) (node (lf 53328528777233) (lf 990910679573102740) (lf 3408153) (lf 53328528777233)) (node (lf 59927477755949) (lf 139103053717661) (lf 3375473) (lf 59927477755949))) (node (node (lf 1368199) (lf 4228341791) (lf 15906726059) (lf 15436529766)) (node (lf 10330573011789929414664) (lf 5436448781) (lf 17249018103) (lf 10330573011789929414664)) (node (lf 11476983971) (lf 53332287332425) (lf 3522857) (lf 11476983971)) (node (lf 16040452267) (lf 12986944728738332016672) (lf 3506559) (lf 16040452267))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 139104396091621) (lf 125357748158536)) (node (lf 15944730714125) (lf 1958095) (lf 210014103650366) (lf 15944730714125)) (node (lf 15369281669) (lf 9150593986187708924056) (lf 3457353) (lf 15369281669)) (node (lf 132503030833321) (lf 59930162274341) (lf 12215058456) (lf 132503030833321))) (node (node (lf 1543675923) (lf 125907840311429) (lf 7449927727) (lf 126458199326806)) (node (lf 4228112411) (lf 14698586323) (lf 3482023) (lf 4228112411)) (node (lf 10920940892388331913224) (lf 53332555767837) (lf 3277151) (lf 10920940892388331913224)) (node (lf 12282290327) (lf 9076870067985174806694) (lf 94569274638376) (lf 12282290327)))) (node (node (node (lf 2483200005) (lf 35738222026797) (lf 132506789388489) (lf 16644407340)) (node (lf 7822122132367603810436) (lf 8560262142083443769540) (lf 1859763) (lf 7822122132367603810436)) (node (lf 53330676293657) (lf 9076798002144061571270) (lf 3195163) (lf 53330676293657)) (node (lf 90673421238057828838834188) (lf 53332690034775) (lf 3506545) (lf 90673421238057828838834188))) (node (node (lf 40133852274697) (lf 105015911309471) (lf 1941613) (lf 16644522042)) (node (lf 1269787) (lf 14832771277) (lf 2072701) (lf 1269787)) (node (lf 24741763391523) (lf 123709622509781) (lf 3309873) (lf 24741763391523)) (node (lf 1450033) (lf 8302034753247350751392) (lf 11275395112) (lf 1450033))) (node (node (lf 1187857) (lf 1859779) (lf 139104396091565) (lf 14228774996)) (node (lf 85837127537679366701088780) (lf 62128917192781) (lf 141304224686305) (lf 85837127537679366701088780)) (node (lf 56628003282983) (lf 14832853203) (lf 3391821) (lf 56628003282983)) (node (lf 1532083) (lf 1062977070778040484) (lf 16644243480) (lf 1532083))) (node (node (lf 10403094675) (lf 8412670172895966150788) (lf 1974385) (lf 126459138850916)) (node (lf 10671579287) (lf 8043744303020015894674) (lf 3195149) (lf 10671579287)) (node (lf 32438613270563) (lf 123709890978005) (lf 3408225) (lf 32438613270563)) (node (lf 1499305) (lf 62129454243913) (lf 13892911144) (lf 1499305))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12f2313c041039e102c38f4615800a14e40c14533895614ca308c11f05310b2e009801505950c0e24e831e85330ce4020840b05c60cec14c8303077117ee0e2870e8a87005400985428bd3010419e870a8aab00542aa45e789521a0a2f1c015002615622ecc4a90c6917262e485e3043e179a2e8c4a90c0d173e25584ad0ced173620783c707c20f7c161827a8b93088411386108b8f05f410745c18e1a02ea2dec4ab09b216ee20984bc8b5b0124172806a8b5305040bb457b89e615ea2d3c1ed019a08622d2c321064612c412b45a38792128a154c1ed03d60aa22cec2c705860c522cdc5730431161e0f686d88af307ac10e43f589420c521f8c3f109320fd22b9c0d10551155600985548ac3096418a40178ba2005a2afc5bb0ae515662ea85608aaf17142af45558b9a19122a1c5bd0ab10b4e2e7855685a316fc2aa42cb8b82150a156c5c90559096e01c825a851b0b4c168428b85a60a32144c2d30511095e169828a80630b2c12b8030855b171c1564015802a0ab2005c00b0559004e00982ac802f192c00b45738bb2005a2b0c64f002d157e31380168ab317a400b45578c92005a2aac5fb002d150e30a801685530aa400b425b84b6005a12ec25d002d096612c801684bf097c00b43af8a860eba292c5430a49144e2a1851289f7150c27d40578af2015a002c579000914b62d1852c8aa316a42ac44e98b5213a227fc5a909fd13be2d384ee8a6f154429b450d8b4a1552278c5ad09e101ae2c3806a8a13161c2b942bb8b3a0aea282c59d0b3514062ce85568577158415d44f18abe0aea035c50d00d5015e284805689df140402b44958a0a015a002c4ef00090ebe2788004866f1cf424a418583ca061216bc3370e21049e16b81268757097c34a42f385ee1cd20b0c1e10ddd00be017816085db0b241764285859a0eaa021c02b008500c6018828485d70b2417540a7805a029a168c25b0dcd09ee12c827a808b00cc022416985a20bca057c035015d02b601a80ac806f00dc0b44167806e059a16ac2d5075d0bfe12e82fe84fb096413e447b85ae11ea1e9c25f07a50ec616a83b0851b096c146428984b60a2223ec2d708f90a2e12d828a8d67039c382410385aa040a2d8c0350d65141e283805686cb00141b2850e89d313a40024541881a0fb20ecc5b10a8107560ec81d500b914860c3821689d7031c00284eb0a411d0e0f28189042d0c9e22d83e486430c8424d83268b2b12c414383268a0f1654283473f86c2086224ac73f092909fe12c827e8e830a1c18f4495892a125c163843505590afe16082bf053d1cfe12c825b053d1cf616b82d1092915c620f83dc873f0e7c18d455d879e128a27ac3b509ea15c2152c55d05491cee0ef81f28e7302e439bc70d04a51cd61c283688e670e341a583168e6310e4249472f86261cb625081f28a7b056c0ba451d8a7a015a28cc5a50a3113e627c851c8a07140c02b472b85060fa2299c419097913de27b85328e53015c2b185a70a01156e0bf855a8d331a640bb45318b4a14c2393c15503e51c9620683de8e23024438847238d860ee2390c17704a21a6634c85308e3f0b8c08f829904a21c7634c85548e370b8c1dc4719844204441264717866e099c183471182261c4238ac3510e27108c25e433b86761c4602080ba8e1f087c125469587921a54262470d8d321462385c40b05c60a5a384c3c709620a1c20883f28e0f0e2c1a683168adf16c42b7470580fe0d840694703878e09bc20883e08e030eb417d831e8dff0f241ee46f788de0e8c26b43658b5213a2094c1d105d21222093c43508f606f40db821680cb049c02c812880c7019403182508207040c1b283ae8ad716942b54185830a0174065c0cb047e08620c2c1850ded1bf613783dc8df70a1c19446f987960f7a2acc55905491bde11e82168deb061c10e423b872e0bd41884239847208ea379c3a309a903f610c821d01fa1bca368c49d0621163e368858e8de706d402e46f1878e0f72377c14503e51bb60aa846307bd149e2d685268dd7115c1ef46e9850e12c419246e7895612b414646e584de0f8211dc23b00b914ae27c852a8b1716b42c546e388be131a27ac4f50b011b86287851f8b52147a36fc5470a7716b429d469d8d3a162a36ec463098d1b6e34e85268c8b191400b46d985f2021a2c6c5a50b191aa6354824a8daf12ac20784bc849f16bc12746d58b6a15f2369c3cb07c11b462d885968d9f015c15285030b521562366c26106250c2e24e830b07c11b2e1c683108d93107425e46c785861332362c39709911b0e2a685858b0e1612360c2f506491afe1fc86ae8d7b121426886bb8b6a165a354c5af09a51a9612885af8d4a16ba2a7c54f0d52135235cc37702320ed235bc0bf042116d62d885ae8b2316442d285b48d6b080c31446b18d6218a2359c0ff010602b2358c2030cb91abe23784848d5b0e8c1da46ab8222094a354c4f90b711a9e08f82508d4b16c42a246a385ea0c7a2a9c09b03e5142e2a984f380ae13cc28546a186f20ed234fc45b02aa0f7a34ec5ad0a8d16ae2d685aa8d3716c42c746998b4a1522276c00500ae13a42d4850289d713b4275469789f2153a2b4c5ad0ad11a561c0838f0559156e00282a509d6168c2ad4693819e087229ec5010b4e14f2091c12502460172348c371073e0ed2347c26f061d) (ReplayFast.packedGroup 6 0xa223e2c3ff08de0cc23e1c26107c10ca617e80a906511bae1728121077103c606680f08b1f03342c342c186260c44160827c815f163c2424083810602ba23bc23108ee134a2f5c1510dd50a76188830f012e09620dac1b5031d03fe08f81b8815f03fc057427f87de0a741fb4021804209fa2a1c1df043114262f5854286630a0c19883a30a11023e17a833f0716023a3e0c66708a2118410a445d8cce117422682148373010419e80ba827706d40dc813a844b0894108437186e20e841da47bf881a1bc23bfc40d0efd1ef61cc845d099506c613d82a703611eee17a8343062116be08f8252878711cc36743378b5e197a038c13d07c101be1a884e105e20a7c1518021008a01bc03883c507860d7419b47b989aa1b541da47b785ea0d0c256850b0d821e9408283110f6b0d7416a464989c21922365c09b0d9513a6046809309d11cb604d872d0d951ece04480b286b31c1423783588b7712ac2dd47b188e211b436747af849a1c3405c411382261a823d6c13d0e911cae237872a8f57026c18846d3883a1b4a3d4c2290495079e0f384b302c607ea3d3c2e3076d1e96192831f020a01f405647a38b6a1c12241c48309a51b0e36183b68f431d143d083dc809b13bc27e804c88830ba409081d108820eda24bc2f5061d11f61c28310836310741ee82bd092e12440d8847c8c8b109c32247a1805209ea3cfc6c304a1164e12885af0ded14261f485930a120c6a322c4ad0c891cde0e781110e6d1e7619e879c89ff010427f479d823e073c02082e3081602ec28d85190a0a15242c0848704a2133c1db479b8b6a1bca3ccc4d908ae131a39bc7370f1109262a482488f2f0e2c26d84c88c4f0cf431345018a02160a3a4c1cf0d2918fe3a4863e8f2b02841ce85a48d331a64129442188421baa290c5050a95142e25683430d4513fe28c80ba882706cc20944bd83d61482209c137031d0fae27084bd0826109c12b40f781c2039407b804f09fe140a0afc2030c7900c61f583e902be142c018408f861e0c44013827c807700ec04780ba8f27079c0f482588f2309bc1f0878f893a0c4a3c6c3a309a11e2e25583f307da06ee0dd81668c9312b4324432782aa0c9a1e2c4e105e20d441e247898122044419d47878bca02642ab478581520bf43744783812a07ca355c1cf0d551e060f181e10ab11dfe1e3869e8ef302243bc477d838608c41254415882a1dee25983cf02c60fba3bcc1550ec911d623a84d28eef073408d82528df712c437d4775818e084224ac11b09291ca639480b88ee70f2c12f475787960f8a096c177025a05d2017c02f02e91ca63ab817485d71ca4175465f823e09322aac65f0aa9131622b84c4821f00f408780ba8cc7117c23386628ee3115c23086638cc600540058013002d1d8622f87608edf187422b861a8edb088408c824c8ed70db41da4769805a00ac05c476583e60774105476385660ac4183476188c61a0239ac25d04be128a35ec2c9059a0eda35dc4b108221cd21b2c365014d184616782cd09a108de1d28236846b08d423884d2808f011c30685ff840617e22cfc5ff0016005400982d08ae308bc3824047808e18f4101868c8883167c24342998a5a00ba023c299008d0f6e2368441090908de11b84d484db09b42b840478c76011c0fe864083b7100423786bc808f19c4023868b0996115c2f3405b88be132a023c63b0ce2011c2f3405980b601640ed43598d761212023c63f0ebe187c10f875b008e073c3b181dd0102132c1fc854b0a0a073c333843f08c20f6c24484a3042a0b6417d83630eca177c338865d06a618441df867c8103114426540478ce2177c1ac813d039e087c3b1875b0a8e14ec3b081dd03e6175433383c707c20f7c1618027087e1144251821501020d9c12c809f01de058c023813b0ecf05ec0ce4359839e087c3b183588ecb10443b0476389661d821acc1dd0996073c3ad85490a32151c29d821f0cce10fc23084510342066c10a817d03020d6425183c70ec31c4c344435986b2011c33285d30c9a0bec1b3867901de0cbc2fa81110122071c02580b5054a0294279475f88c6132a14cc2990ebb080c317475b845e17ea2aac00b0aa91d6611787188eaf056c05081fa8a87002c2a140ab81560c923aac5450b6a135a3a9c231046612523a8c5450b6a1d3a16bc09106ee0b5c28b85690e2d0a6614c84c88e9f08bc37945ef823e04442f7474d8c5a005400580130aad1d2e0e7811f0c22094214cc4d90532080c31c429985321d26101862089bb16141da429989ba0a64311c2030c4502ae05582d5063d167e2c2859e8533136c38781cf053212ac25786370c66047c11786a58d4a1c1214cc70f04060a623a2c3c7081e0f7a308c54d0b0a152428685190c210a660e784db0c66047c11782510a8a15242a685b50a3214342c28705053218dc31487450e8f1bcc31847458832136439a85d88e7b0fb41f981bb08f51cd614383c70e120fb40dd847b02ce10d409983de8e3f10fc23584848e2708bc388c24b0b5e1c12387c2030bad1c2e17282db0ddd1c1623784d28bc70d24389453988320fba10ac00b0bc5060e02b85070a72148c0c180c704291bbe1d083a50d9d1b9e01e811d01751a56020840b02ed071e0e380490341193e30b861d08ba0b2e00582ca8c97026404a85588c930d1c25e46458692)) (q (ReplayFast.packedGroup 6 0xf1c2f5410d874a043202bc251077206b402b41218242094403483b8829b053423184cb0f260f2436e842109cd0b3e16782cd09ad046608c82270499041625687bb062609bc12b850b064a04143da40d3842e034c10e47f78dc618e20f5c3cf03d6128a39ec40f078e12ac0dd873d08a21d123fac27307c9040637784d281a70404069403188de073c1d183a504a210f42a282e305d21a6c0184755839e11bc3aa82508fe7136436447cd89921f5c2638387089a1552004c289001107b60f680cd0f9a004a3c1c18903461924265453f89b21e0c26444838772018406f405780d2015c241853f03a50cb61d1832c8fe3117427341c98242072412846e982c2054c2ac41b58b2a1ba408184a103691f6603383b88d770a1c2588411078e1aec0dd87d88f3f073c3cf87a68fdf10441e386ec8fdb0714113824a8fd7158433847e187461ee213ec1490fc10096012827c801312ac20780088fd31a24201865c8f5307143d4476f819e1dba0ddc3f307da04cc0dd47e383be128a2e6c2090fc500261e3878b07e6002409985cc8fcf11ac3f2c15b07e11f8e100863a8fc3055c2ab4621845e1882367c5e70ce113b60ab81490ab1116e17e84ec858306fc0e2861f0e4e116c0aa81ab00a61e02014c2c100520c4a1b3c4c9098e1e943c9432d865a1ae217fc36705fd086623584d6836b06d410c469185661a4436747df84de107c14f45ed8af217b201bc1e5006d1dae1d0876a8fbb117c0d54561894e1a320f4c25d0ac1053e0f4814e8fb7134c23b84730b59091e12383b4826f132c264845709cd00de09b80368fb3115c20f83de826f07ec09b82168edf0e1c076403783f6085c0d980368e4b1324265845f09cd08e60f28238821b04341da427b8ede115c13d80290e490a36207828c8ea308bc3a8876c8fab0bec194c45d0995053e17e80a9010e040c19441438286053c2ac471383d20bf40548713010d1e6e1e7879a891b132424684ca8477026c11d47c7812e027439a44ed819a021a00ac00b002a13b2013c02707c5157e1e783f689db004c2af42d38016004c00a82d282ff05fc2764389871208523cdc16307e511961bf84648c930e1c1cc874c81eb03d43244793870e0e6410a477188a20f8a3a9c2fd094511961c4833f08ca002c009825b0d450ab619f8275092d0aae1c582f5067e128c155849684eb09e413a82ad0026005412c46c384e20c5a01ac03500720c9233bc1cb0b5d196632c83350ced1a1608f86c3049902b617a80ad064906a617a8684801f06a4007446583521f1a005c1a90015004e0d48012802b06a400a41d5835207521d5c1a9075503f60d480fc80bb06a402e41238352048a13bc46504ed1c4e081832284ef09dc1f24709878e128a370c30f004e0c4223dc385072a08520dbc1b708f5113e1e6844e8d5f0a04360468586821a3a339c2fb07d5192603d80c70dc2029a16ac41d0c910aae18880270f25086e26c85f2820f0aac08182d5020e086410d81e50312183a333c6890cf2197438486828c5b19c42fa83970d190ace1da82b3076d181e1a485948af30e5c1c283950a11016e346861f00b61a2a11cc2fd047110f621e82508a7300a413e424f849e1c12290c14902ae0be412e4487839e1c4a229c1a303e5059e09b8166887b148424344058d4e1e6c2a2430382aa1cea154c30307ed08e606685a703ea021a0d4c1a90ccd07e60fc83f68353080c316418789b604ee1c984c880a311140e586ae801f06a425281a90472003c00482a9030e014409d84a70cd50a6e25585388353002400782a9030e014409d823903521f6c33986848353061c028814503510a6614d83f684830a643a9405180a212f20a3c683094a1a3209dc147027606a211cc1eb0fb106f63b88634830b11fc32b84050c0d04ee22987d480a3061c0078009055207ac02a8051002a08e41e8857902020614120813b037a069421e4593839e164a3edc46708aa00523ecc1450aa51f5623280148e8f18142fe86030faa1822343c7470c650fee1fd86870cfe1004340468787fa101c34343fb8c0e182c1fd86088caf1f64203840b0cad1f6634084090cb51f5e26382c709911f563e2860a8deb0e141ca874c8553033c15486f48fa7020426584610e991f460aa855281df033c077411d823a00f405c47cf87921b923dfc44b07bd1ec606782188f4b10dc10b478f840a18ea3c1c4c70f7a0e1c226874c8ee3129431e45118a0e1444053454f8a9e197a124c531049116a620485a88ce712a433940ad85ea1a8c3d281050582001c056444f8312113c23c843c87d7033c1b442a78f1e0f72146c4ab054d034614683ea801b0034068470b859a1c2a377c2cf0f6116b616686ee808f05ac02340ab896a02aa08bc1170b591cae1fd872a80df109c03743eb80720faa392c3c70e4911660f1878284db1164136464f8cc6193a194c4b506511dbe22b87be8cc71154331476188a21dc230bc7610edd178e25685e28597185c16542158cce0852146c03905190a2e01c828a84af00e412b46e389b21b8a0d8c15703620f72366c0890d991f360c4821c8f97115426347c98e1a02d20acc15903e51f1e1bf838900291e862a482508b3719c417a8678836b041c1b182d481a303440f68011000e0aac2cd81b504391bfe21286fe854f0f1c1f6873d054e10d43d042898072) (q (ReplayFast.packedGroup 6 0x17d41b385a7019e139c3de845d042a132c0c680e70ab2014c0f94063844e094c36d80e080af1994281864d0112024427481f30bea04ac2d3855900a7055c367401d8f6a1dc408f85d3003208c4119822f045a0ce4332863b0c7e187c3a185430e4a02fc1b08793073617d415787d70122139c23f81ff0c1a0074027c04f021e145c28c85270b02120a027c4f309de159c27e82ed009e1cba00ec0910cca047c19c80ff00a6091400e404f89f214ac01d804f01bd014e1478091008203fc16b851b0d0613dc3bf87e902ed006602985f506ee1dc404885d30c9a199408f83390032089c08c85450a8e15242a685b50a4e15a428c858501ca0c1c05d876b021a0ee415c804900870a443aa835680330064273861f0dba1b3a00cc0530bea0ddc3b880910ba6199408f833908fe015c2dc85b30b6e1a5c27c85690b0a094405d8307021a0ee409080190ec60a4417680430ac6070c277405788fe014c2fa83770ee202442e9864d0cca047c19c80570a8e15242a685690a32161418380bb0ed604341dc80670ec601a202bc47f0c3e014c2fa83770ee202442e98665023e0ce4128872500ae16242bf84f90ad202ec183806304c21ee426983a5035a074c020807b0cba09a4341841f064d01ee2e9864d0fb61a243bf86ce80af17d43ac811f06ee02442e9866506721dac35c832d021a0ee4090839d0cf2015c15782db056e1d8c1cd865d0ada0d7c27c852b016a037c050807b01921bec291868908ee141a02bc339023e0ddc1dc82d90242043435c876b04a2187c22f847f0ba61934332835700ae06fc16b840d0d0501a6148835680a71dc402984e70c9a174c34580690c3e02e60e5811f04a202e41b584c881730ce408f854d0b0a0b7c3b585450b6a04341dc82e9020101a626487cb0f25014e029836b0ee61b3a030c0f70651014e3b8811f0ba6047423f83390b9a01842dc85b30b6e1a5c2b485850cbe094409086bd021a0ed41dc81bf073a0e8c16c86790172197421480530c3e087c0e0863f09de158c3de82ed00d202243b140b9874619e4326839d029a057430f40618ee2047c08e821300c216242bf86970cbe09440df865d0852014c30f81c9043e06540cb81c10c7e1ef405c84d5073a0e8c33c80f708ba0854269846b09260b64278826104d21bfc34140b98c9a047c2e983390f721bcc1ce85ad0cf210bc07b821480a710a40a5845f034e06ac029878103e603ac2464061859e047c2e9847f067217343b5810d076a0ee41ce83a305b203342a385490a7615a428c864d0cba19e421481a70c3e018415782e1056e0ad43b1808901260234034863f043e134c0d0819f035a05fa034c1df01ee050c0f9821503fe05e41c385b10439018632682cf023e174c19c835700ce01a403080bb01720224049808d0142050c31f821f09a606840cc84310ab5050e0ef845b0285069e0a581d708be069c1c387930995033619c811f07720b641da83a3073a04343b582cf0ba611fc32f8251024206fc326865d0cf20d5c21482af04c6087c31f81df01ee117410a84cb070e087406680e70287050c0f94263821a0b3c0b5805684271dc408f85d3023a0ce413d85890afe160c34b85690cbe09440a6861f032a065c0e487b904260b6c13182ba84f71dc408f85d3023a0ce41da83b90dd60b6c109c64d0fb61a2419286ce829b05340a581d708be1a0c0d5871700a602243c081f282bb087c0e0863f0e1603dc21787bd042904763068771023e04742c4869704a207140ae8771023e04742c4869704a213e407f808905821b3a08ec77d0239060632684d5073a0e8c33c87d509961c9422e861f01ee0da431f80bf043e084c2698181035e16b208ec7710eee15142da85490a3214c413d811d038a057619086ce823b1b3c3b887770a920ce408f83b5074619e41dc810d0a8a16d428c853104f619342a385690a761dac35e85d308fe17341ea832108ea0d5c373803d023a024c046816f02b6199c0ae836488eb0adc15a87630342022410f87650c7e05240ab85590472082a1abc2ed0aca158c2a8847509dd0c8632e841f0c3e04dc34f83c90f2509ee08f83390b9a0a3c02080ff06ae02e404480a10eca135414785d5073a0e8c33c83210b4a095c17e87bd0dd209ec30f8683038a16a23dac36b0f4b1c9430f47778ee21ddc3bec36b026e1b3a3bbc11f04a207340e183390d7a174c23f810d076a0ee427782d90ac61df417682b10d9e06fc22b865d083e124c23584d30b6615a43bb83068efb0b6402082db0d9e047c12881cd037e115c206811f067216e427c80bb0eef0224160440d8ba6134c2358493081a19343ed86888e630e943dc46738032010a1c3c44d0e6103de1c38672803b024428b85190a4e15a42a480e5060e094c126877d0eee007415c81c501ed1dce22b84ca8e2712d4389477189f61c3e2e6870e89f717342ef446188c2132a021c339060e0ee405d80670ec60a44176804309f6159a3aac4d30ee21352018c755080200c228ec4550312069a077c38701dd086e1b58377043613220e9c51d03a50b7e1ba82df07711dc61d286ee8e5f16241dc405780ae134a123c3a1048e1352139c42307ca0f7c13987728a4309bc29087028bd709bc39785218a420c4a23ec3c90ee1105e17b847c864b105c19244d78c6e18e431887c50c5110863d2874c864b) (ReplayFast.packedGroup 6 0xb3c123830707720ed412a876306ae187c34587db04ce1a243bf8682806313ec001c0df0e1e080c1038017000204f401180590c7e000c03481f3093e078408f80010c56170c05c804f0e9600c42a286290c6e16d420c878b050e1a1a034c70f00b218fc00180230406005c044833901d6170c31280b9039e1a9c2a280430b6a0db41ba875480b31c3c19c8017000204f40ef81f3011203ac0118203040e013c0218377016a02e2027c65f0d4e064c03440238406129c31e4017845e18fc2e68001094e005c0668001094e08b411882330486173400b84fb0ba6077c09e868d03e6008c1b58377026e02640a08682804704f40ef81f30112150c05f811f0486008c30f81c50282018c34185f501ce04da011c1df03e6150c03f80bf02d60c040c88725097a024c39f85590736008c15782c70fae01640d5847f091e09dc02740678b0a1af2027c0890672199404c868305ae013a00bc22f045a04f431f81df040e080c31e85f90a8607cc08680170bca0ddc0334017827a077c0f9822d0a86035406780e7002e1f4c07040678bf218e40e7808900fe02fc2eb811f045e18fc11683010486179404f80630046183c02c8066821b11fc3cc805701c3050431a40cd8c7603260ff860c8133187c04985f4805b0ce4075816d00861a9a000c2430602129c000401d805a1442000c01d0002057a04ac00f06061a7c04c809504bd02a617e80a90645024e007864a811b07fc31d401d8ac20006000804d003901ee1cc846080a71f24128404d840618ca00ec0010cf900662bd828480070ddc048822f023e0ce40268718800300643b8811f0672000c000822d045e18fc2a180bf003a02441bb822700c603840e581c50a52149c28c856b0afe02ec3398306803b150c029801d0406179406787d30bb1014e0ef820303e617942d3827d0bb1000608f8339000202441bb8119009b0334021400180a618fc10180b9023e0ce410f824d0a9a16143b585490a321da42a285b509a608dc16781d9046a0b7c026800101d60232000c6ef0a0e00042918774809b0ce408f821f049a15342c282df0396152428c87690a8e14ec049830500f60ee402684810341014e02982030171014e0298089023e0ce40e58251016a03ac06f40b5823e0ce404485490a3202d42a6858505be1dac3b485450b6a081c05082cf023e080c31285f9006204043a58637014a18a40a58630808715342c2811f06721cc402140538406014c103811f0672170c31285f90172071407582510a8a15342da85850ed60b7c3aa40538406014c05cc6390a7e1792029c339023e072c128854d0b0a0b7c3b585490a321da42a285b5059e081c0ef81f3040618942f285f9006202e43a58637096e12e43148053099610fc18285f90c4a09442a685850a96141403d810d076a1bbc1d184850c62101c35d863480a70dac32483b5079a0e8c0dd82870c61000e00c85cd000608b4117863f03be150c00b80d500a601fc101809f0c1e054c011820700ce1b8c02c40678c1e1d7c2ec40598e7e1acc1cd8059058e06aa029c1df040607cc30781550bb1005e0ef82170a86005c03f82030c1e12f43c3401d81ce080c2f2401783be080c02981f2800700643b8801d0006005c064806681d7047c37381cd0a321e82064c11f0672074412885450a9216d428c86f30ae213541ce8305017602d4373803f0142081c2fe86090c0e180a00bc36b0c7e13240ef84d90996005c08f833903a209442a48519060a080c373808c80071dc400c801d06d60ddc1ba836d023a032400184cb0952185a06fc203011b081c2fc4003823e0ce41018207011a15142a481d90b6a1464167823709a608d43b4810108da000400140c986d618fc26481df09b2132c06f801784361874064800f03e6116404c801681bf18fc1bb811f0672080c06f82510a8a15242da85190ed202d4075812106da0dd41bb814282970d240da4143859e077c08f86250c1e17942e281010062003c04a8099014a173c39a40eb86d618fc26581df06ee03ac0f940df8c7e0ddc06f81cf0243081c2f085f7001e025404c82d0823b1dc400c8305003903ae30785e502c206940a980f10aad037e103837706d618fc26481df09b2132c0f980c9039e17842fb800f034a054c07882d08193086c30e81a30d26198a00ec0c9003903362a4854d0a3216143ec80ba81930ce408f806700f70744174872304a10076103801d00f5023608f8251039e17e203dc11f040618fc03d811f00d2094203dc3390f720e942a285490a9a07642da85190b0a1da40218091011a019c26987b9074a0e84166847105be11b43aa80038006060a00ec07b0039010e19c83b90ed615142a385490b6a15a428c804280f7080c10380698bf2073c02b401d823e0ce412885450a8e15242a685b50ad214642c2810d0772007417480678406015a00ec33907721dac3b4801d00870ce43b482cf01760c1c3b182550085007619c876b03be0224101801d00ae0b7c08040578fee183a029c60f0f06179200ec6130e4e12a43234019803208bc116801d06d60ddc31d863f0bea07742a183670996033c3f8401d803a1dc408f85d3003208c4119822f045a18ec31f81dd0a8602fc0ff860d038a014c02f80570bea02440314057842e17541b380cb019e139c02e87bd03160852029c2170a8602fc08f805700c6)))) (q (q (ReplayFast.packedGroup 6 0xcf419a867481c70f243df40dd86fe0e2205ec4df098902963848256813f133c1f4409384620902048c38b09b61312042c4e10b7501b61e4844b0df9018e27086c880bf13b42a9405d808607ca029c407028211143f6869d07b1011e09a87c6804f12bc0494021887604e41e9401581c6005410180c8802b008400a816b0162090c005820a8043018c00b8203002a073c0b58021097e02c418082430baa027c259802700a601742fa8393008e0424091825102ca15142a485b50a3214c426a84d3073a11ac02f865d06761a54044813d0ec9017e1438345055101761018063013e009c029863f0966005c00a871901d6151432e85b5050e0d1426a84d3073a11ac2ca831f093a07dc1fb40538c7e12cc32685d50ba6005c00a81cf004212fc05883010cf2014c2fa8393008e0424091825102ca15142da84d308d6179c1e383f7017a0fba029c015065e073c08887190442024402985450a8e152405285b50a4e15a428c84d509a6043c1d381010dde0c1c15c80e4804f027c1018063002e07740e78021002a11fc02e802700be17d41c984cb09520374341405f847a12cc06a811104a2152428c87890cba0a1c1a287850e02034c02f84c709960e3c1dd82150b2a0f3421c81f880bf049c21b821508ce104c2af818e80bb008404f84b304061754031801703ba0054058847f060219e4042823f047a017402f80e70bea0e4c09184cb024e179c1e387c10fc61dbc07783630c9601b41df816304fe0d4a073c015065e008432685d3039e0444048825100a615142a38549014a16d42b485190f1219742f387ef082204741308101060d0216101809f096607741808543010a128c1e386ce81bb1f041d680f6813f008410186890802018c00b81cf013e17d41c984cb087e0d6204fc015039e04443524063845e18fc031822d002e080c00a8021004e048203dc729005e14b407340278966077405883010bce0f1c03d80dd0fc607cc17e82fb013e1f04013412180c612cc0ee8301045a150c04284a3078e0482042c08505fd018e117863f045a07742a180bf002e080c0908021002a073c344846f080201ec2fa8111024a0244265836b071e0e0403182150e86187a092c1cf087e118c242861f0b42089c34b86aa80f70e4c3d8807b01020852090c2030bcd0456021873a802b0054071c00b0c75037625883c70ea613b2024c1df022a012406e808903e604f40e38199087e05ec265821d06d602fc07140dd81ca03741b580bf0996087421f8766823b0f1c37883e10f820034276410186e60dec080400f801e1792015c2c90055046e25a82aa807b1af4348402b805600f2027c4df009d043636287cc8197079406540a9896a02a2085c4b30f3503f61478184804b0b1401240cf8366059a05ec4110511024e259868880df08ac016c61f0c7e026418140238446121a010c4a700161a3200ac00b0402177a008c10b0059002e103800b002e008c00884db0992131c3eb838108a2167a009c7050b221caa008c5d10017005c01184db019e002c38a84af09b6132426387d7070211443a6400b8046005c26d80cf002a02c40378301001618fc05e801709b60d4429984a90cfe121c340400b89b604ec26484c70fae0e040ef801108aa004c00580d3013e114a00ac023002e136c06780150e2a12bc0494015802e033c1a88301002a008403740158046005c06780150c7e136c07e80bd8442061c05e40fd8c7e136c1a88533021a121c07e410d8412176a07ec2090bb9005626d813b0992131c3eb8381002211541048014802311a421b800783be08740698007002201fc0ac40cf8e1e005c01180cf01db01a407686b48013136c004406989b61b7409d806881db136c09d84c709921f5c22883810ec21cdc28440cf81da005c01184db0952033a076c6b50e1e005c01184db09521a04076813b0992131c3eb85f10702089c16984550c3503b600b8737030e17c205ec5c901da132405e84c681db0e3c23384cc81d71e24386875881d308b431081df0a86085c26484c70fae0d8421b874c81a3080c31a40cf898e13243eb844d07020b4a004c41d08ae0b5410183ab001206c41ef40bd88aa0e0428440938412175a034c4c709921f5c22883810a12089c165402181a20bc41a88427053e0a8c05e8021057e0f12007c60f0b8a077c0078069012607c4067838301da049407e406f86a2034403740958b8a179404a860e81271794307800f00d2054c0f88557012603c402a81ec81cf042c24a402f825a00ba070c7c30529037e3a2871f07dd02d629e83ee807b00f402082ea81270e0c1c881ec80d3179422c87870e7500fe08d803f0e7101960e7871080b308bc110824e809f13241c0845d098d010e0a981450ab100c6141846f07fe0fa2016c11b0a05005e000867d00020132001c1490df1000600180cd04860c0400084a7002e000c01885cd0d1a174c0b58339027a1d9404480eb005a0dac1b683750086011c03280e9009e15140ec85b50c9a06043aa868a809f04f432f86a7037e064c0e7861f0fba1a2a021c001002e000c01882430b9a04f4253868d02d61d94044802d06ea0ddc1b5833901d6174c26484e7008615140ec85b5030217d2021c089005a0ddc32f86a703260262016c33901d6047c2e9802d0e62010c05d865f0d4e145428b85190326073c2da85690b02) (q (ReplayFast.packedGroup 6 0x77c2a94019844601ba008c1ff0156003c306802d0c7e02d400880190c3e007c17a8319001e1a34111822f0cba1dc402085d50cca174c32681110e3215142a385490a9a07642da85ab0a3213542698211041e0e7406180c1018a06bc219801b06560cf42d28285014215d42bb80b30aa2141c06b82dd039a01aa00dc1110f5e02ec00e80a701b2035c0e6806b0a1e130415a8550803302d400882f50632003c346802d0c7e088c117865d0ee2183402086650ba607143ad854503b216d400d85f509aa0844107835b01ea03e40be801906560cf4365867c80331ebc01f811f0031006e00787710d1a00b431f860d0eb6152428c85450b6a02d400882f5044608bc32e8041015617540588243022201dc19584d5073a02a42d284ed01421ecc3b24011816a003c346802d0c7e19743b8860d008202ac33285d30c9a19e414483350022187c00d801f8bea07743e8401b8c3e1dc419a8223045e01042e9864d02221c643d785450a92028405181d90b6a146429884d3007602ec0ee80890422083c05f81af08661b6430a812b025e04c42ac874902e609e434583f9064d0046111822f038a1d6c2a285470a9207642da853b0b56146429884d509a60ea41d3846b00e2036c108820f02fa006c008851f018e028c03c80b680371ebc05d80a3018e13ac292801f003602140d0402d801e183402a80b503ca08343b880ab001e1a3432e806f005a12d4052867d00be197c30f85490606146404480fe80bf1dc4007865d01560794346820d00de00b425a80a50cfa0cf43d485490a3203fc03b80890bea08e402f40778ee20444007868d0f5215342c285490a32151c2d585450b6a0bd418c865d00821754332864d0f5e02ec050807709aa0e7407d85a5014e0cfc289867d06f20dc404284c080df08a4037402d801e19743b88679066a083402080ab01ca187c0168303022202242e0824c81cb003c32e87710cf20cd414481e5008202ac34686650ba619340e287a90a8a151c2a485b50a7616ac28c853109aa134c1d3846b00e2036c2fa809b013e154c0fa858f09d9036e0e2811100761ce405d80a3075e0214260837d01b60a94219819c810b112422182a480e304fc096816f07f21f943f44055801e183405a80ab046208cc11681e5001e19743b880410d1a037c30f81c500aa08a433e811f067a16bc2a285490a9a16d428c85310b0a01c425a82f50e521c243f440718cba19942e9864d0cf20a241d180850f1a1e9c344802708d61a2c1e3854080ab003c055822d01be187c0f2868d00aa027c2fa8071096a029617a80a50b460372052c33f05ea029401140df8606027404b84bd0ab1027e2a9807b8b4e13b2038c1c5001e19743b88679066a0a240558231045a079402086650ba6044439c8253014215142a4856f0d361464298809f07ce0f1c259807b03f60fe4205815b07da1a2c0b7847900e209d417b8708813f197434487e90506027a05ac00f0fd502ae007814680cf042408885f50aa60e3404d804301e60be403340998282043a02ac1e5045208ac30f85f501321d0c02a4067804a0c5202ac7b1042a1cec1c8805501e2010a007c15f040e003c09c811d0ee202d4033863f045e088c10180df05ea12b401a86330bf218a402080e680cf02c4101806705ea12b404ac7b704ae0f1c3f140678406090c14480670956103c1e386d707da06ec272848b0e89019e07080670c66047c31883a30f72153c1bc822909ae107404a406781c2019c11982310bf218a431285c30c6218cc31b8041023e021203ec4af05ea00d40f28257020a1b0428580ab00fa0d7424b86e109460f2c12c40e181ca195407283330ca502d60078139023a1dc41a180b50c7e080c06fc223045e18cc2a783a30c6102d610180b50c66037c1d1854f045208ac2f2860f03be1f4206fc343040618c205ac32b0686019c1448233046217e431486250b8618c431981df0082047c04286370956103c1e381bb0616128a042c3a30506100c07780eb06620b6c17283c280c70e8c3c686d50225008e17a87010b460ab2007c207027204743b8800f0c7e080c2fc8223045e008c0428639039e092c2a4854b0a6214143148031839e0f1c20784ab0082102c01887488047088c0318637004618e2031c34d083a0b54031849909361a7c36580b4806305d409e815b01bd003e09c811d0ee2080c01882290456003a018c34d0062021420e82d500c6126424d869f0d9617e405ac60f0932071431486370c6217940208403066a0a0c08882530d32152409e850d01c100c601885f90c720d34255840f078e04ec05a860e8277077c0aa830307c20c3425140b5839e0f1c1f384470276092c2a486b10d5214c4020840b08d602d209dc1cf0c5218ac2e18041081604ec2f281110d561a642a4854b027e14c4282817509120b9c049413b8d961cb417c827c806317e431c80310c6e0194307822d0606027404b84bd0aad00c631b8447039e095c200846f03b618a4242839d0b2e142c34d80310c6104e61018124826b002c3004125801618ba091c261092d019e30886610b6e047c033409f813e0c6a090c33d0082146428680ff0d9a0a5208ec0d102bd043e0e2869881a3129406841018dc20a7207bc1cf0bd21c7435340ef873e0dbc27a40eb876e140414b40e7867a047c2a787950f5d02161a6808481cb) (ReplayFast.packedGroup 6 0x11540c484c7043a034c273807f089e082c12b814e803f12fc12180990046087c113822d0c7e17d4316854303be0d9c081806109cd007608c854503b2007c2a485190a9a0cf408f8041038a06e408b87390116007200fc0c1044900762e3801c801b002400580170ce1002e0078001063200242ea87710162013c34580150ce2166c1c5833f02020c3c0058081079609d408d83ad05e616c42d2400b8012003c027868b002a19c400083190b360cfc1c5830f011e0b0c2654005845e01ba000c00d0c7e002c0048679001e12fc12180050cfa00043a880138c5a04da002c00f00160024027868b002a19c41c580050ebe187a002c009001e013c34580150ce2003431f822f0cba1dc410f81cb0496152429880050bea026c04680b1048618343d68764800b0024006863f043e0334006863f045e00243b88111049a15142da84d308d615242988519001e002c32e8679066a0a242e9864d008207143c4803b00e21ebc33880a3071600142978013017a1a2a009c705046a102c017400d8016002432e87710cf20cd400784bf0486003433e8001023e0e8c338813706d611ec31683b50b121a5c0088251023206fc30f81550a3900463b8811f07460ed42c48697045a18ec3a1861f044e094c0e280cc801b0024007800b0cba1dc433c833503be013c34580150ce20e2c3af84cb0c3e1f040e5800d09da006c0f985f50112044411382530022152427f860c8017002c008c0090119002e3b88009002219f408f800f00160c0432e860d00821a0c33c84bf0486004c31f822f0ea2015431687a48027002430680110cfa003c3b8811f0cf2197419a800b0746004c34580b106aa1a0c2048041097e007c011861f00b6117c23d844f07461a0c32e860d0812010419a85d50d1210ac14183310c7603ac23582d909261d0c11f81d4804707140a08720803f077c00780090c1a1dc408f86790cba0cd41d180130d1601042ea80b1048608b411982310a8618ec041801f0966079c0fd87c702b61d9420b813d08ba05cc265853506d6137200fc00f001218343b8811f07460c0432e8041066a174c32684bf0d1200dc14183310936048407584730b020b9401e85f50c5a1eaa009c771023e0024306865d0162090c3ce87a7011216243b285370f5900460078009009e004431f822f001e0024005838b0d06197430684090ee2010414486790d1610b40e780130d12007c2fd871904a2187c2fa810900ce026c079802507e9007e2a285490b6a14c426987e702e90046007800900160e2c341865d0c1a10243b882890cf202c412181df009e132c093868b085a10fc0e780110c761a242ea802702160fb43e3849d0eca0c542ce853880231cac23780ae80171b3c004c2070bfe00242568023001e002c1a187f30ee20044058823b0f2e007c10187b704ae103c1e386ed0c66172432f85490a9614c42828629006218e200fc79705ea12b400f80948017008c00787990ee2003c0118029002200b4005866f0cd2073c20582e301ee047c21e828108de0a34336402981da1d72011c0230ee2003c0088009007e16fc25680b1001618041a180290c7e011c2de8257040602b2023c3430476178411085fd0c0a0cf408f84ad0c1603f417187190d0a15242a6839d0a1a1614351871b05020dac091829280530bd41a184ad03be01d401487e2807f0d1c26d80590269008e023800f007e00243b880b100ae0d0c2de82030045015e023803f0022003c3b8805f00ad015610f805480bf1364263844d09921b8c00580410cd619a408686190bda047c1138054808f003c004803f068e136402f403f8ee20024008800f00d2011c31f8657007e1ad41a1823b0bde0bd4256804100ee19ec2f9833d04421db43d7854901421abc09040778162013407b820305021eda023c4ad0162077c01f834305ea1f8c01a80750053011c0144075868612b417a803503be080c0f987b70f8e07ac12b403f8cae00b401f8041002a073c33585cb0c8619a4353811f067a0b8c313854b0e421e7c21e826507ae14141d283a102521bba034c009001e0d1c26d805f8406049402cc2f5011e0e2c363830e805b194400a865a801300440078771005a01d431f85ff0f3201dc02c809100110166076828900d2080c0c3873d0c52010431c85e5039e044402c865900bd01a6144803f051a01a4243866c80eb01d42fe8603066a002c300807d0c0a047c2fc84af03ca01e426c84c50fe60e541c283090b46167a03cc6030c0a0e8c2fe82890c161d1c3d3840f078e0fb403c857c80fb002c3cb860080f316d410c40758f3201d403bc28904061cf426b863280eb136c3cb80ed09921f5c263838108a21552016c011001e00b43b8406f866e1d3a035c09b072e07cc25084c909760c4202fc38b069a136c12885450a9216d428c84d501760e7404483c1077a1c1c15e807502d1015e005865080ab071412485a8807f002c337402d82721e5c10180e10c6a17e431486310c661024020811f07461e7c05c8057044e0262008c771001e08bc008863e8047095c3db401f85ea0d0c25681e509460f1c12b807d0716008a008c2070162004411682030a86007c2e285b109b612ec081800b0b4a0bd4317401f840603a2008c289045a080c0ef80e9042e136c26c84b70972033c02684d707e60fc421d81b6801f003c008863a8037))) (q (ReplayFast.packedGroup 6 0x12d425183d10f8e1c4c18982710ab1005e19986ac802b07fc30684c90996175421f845d09160bdc080830f082a098434483fd07b10036113847f0ee20444001800f001219943268001051e0cac1a0867907461d4431f81ff0c1a07140a082530a8a151c2a685b50a4e14ec2c28049076e0dc415983b505da0dac2b284cb0aa210fc0cd843309a1002e001800f0012090c273800b0c3e13243e5847a8017002433e868b001a19942e9864d0ee2089c22281ff0cee18342a285470a92152c0a084070b6a14ec2988505038e00840d0817107b6121402881af0262012c2d6809309a9001e004800300160024003800d839e0322003c0090d0600540ee80010006003c1a5838b0ee204442ea82510a961414003861f03fe132c306843f08aa119c2038215090a0bdc23781010d12009c2ae40078ee204440048683002a09442a3853b0002000c007834b0716001c006863e800f1a0c2228227032203540ff860d0282014c0cd826102f60c3c17b8006801b089c3b88111002a09442a285b503ba00040048003001e0d2c1c583b30602175411a857109a61354344802708d60e7400684a300320be41d480170ef61f1c36181e88033009433c4017888a0444126854b0a0a0fe420d84890c1a05040298699056200aa00ac1dd001e00243b8822d045e008c0ff863f0c3e183411381cb088a050435582170a8e05ec29d819a801f002433880170006002433880150017013c3454003801218ec0078001005209bc004868d003200bc33e83010ee2000c005865f0a8a151c2da85ab0de619e42cd81a906260dac04e8097098213b42ac843f0ead002e3b880090002175400781dd0052000c005860d04de1a3400c802f0cfa02c4121822d045e18fc06f861f038a16bc2a3854b0b561414016868b083e00742fa8379098210fc00f8097054d000e007802900121a3400c8771005e19f400083410cf20e8c2a7800f00520024116822f0c7e037c30f80030bea01ec00d4003801200bc33e800f00020d0433c83a3065600a4137868d00321dc408f824309c617541bc86a100c615f42bf846b0ade16ac18e84c1014210fc223868b083e0f9400f800307ba12440ab80970b0e0f241778573042900be004863b00121a3401480190002003c1a585d503ba002c018860d005e1a2c03286890e06148404b84ec805f00cc1a582f1083e1f7c37e802f08960372019c34b093a0f2406e868e806308bc31f81e5045a0024346802900320004007834b0baa1dc4011809f0c3e17d4088800b0c1a071412985470a9616ac282802d0d160bc420f87df005e01b406e402f83521a3c14582f909da1c0a016c44709820dac347849d05f213b438186e50d7e1a22005c26f084a05441f087910932002a014c009028d00962cd874080470774000834b001208b4117863f0e86037425e85d50202126c17c87c70229007e00184ed0fea156200ec7b1003a192c03d8764803b107c1e5814904da038c10a400f8fd600261038203001217e2005c3cb0f8d002600080090ee202c4007813904061edc143834f095a0bd401a800b003a178c0d4810503e2130c04b8272803b1dc4007800b02720004004801d040602c43db82870c660bd400f8639039e1a9c2a287a30c6d00260008139069e002c10185f9001216f401180250ee218c431c81cf08090096101800f0c65008e09c800b000208b431085c503be085c06780230dea0f3421c829a8047077c1a785bd001a132c093829a804316bc36f819a801304e40058021001211fc26c84c9098e0e142268579044e193a004c771000204e41a78203001e002c0048397013601ac20b831703de09ac2658633023e00a4012400980421dc4058800102720a2c0048203001e17bc3198023004b18c431c85930c6d008e0008139069e002c1168621003e17142f281df042e126c17c82270c1e12f40c487c704ba1bd436140218ee202c40008139051600241a78203001e002c0128023072e026c0358417062e07bc13584cb0c66047c0108029845a10843104009869e0022012c1390016136426384c9089a1bd2011c5ef07f6008411982310c6a013431885c30c4a18e431b85e506660e8c0e7846f0d5611042a5854d0a0a16141ed803c804309342a285b50c6618e431b86f70c61007e005822d0c4203a40ef8217096e00843f1401d89b21912007c00b0f2e04e2005c15f001e000400587710162090c10181390f6e034414382f50692178c137810509ca027404b81f10da6096a007c001001604e408e8349095a0bd401a84230bc606a42f583bb08ca07c43e7400b800204e41a78203001612ac20c811d0e060f1c0f881bb00721482006c49d079e0402005c771016200041018139069e0a2c0de8009884609bc150829f006601cc2f5809d00890006004808d0012002c33e8771023e000418c865d0cca003c05882430c1a003400f80230c7e08bc00987190442152400e85190c3e1de40dc4013860212fc009402385ea077c09b847b0b4612d4105401f8002003418080090cba1dc43068041001619f408f800f097e090c3418409003e187c011862d0e49008e12187710162003c00480010016003433e811f0c1a197402083010812007c30f80230c7e08bc17a833d04421d643d785450a9202840ec8519037202243b2804303c61adc043402383be1c941c2847b072e) (q (ReplayFast.packedGroup 4 0x7f43c740018002190400082050c450006004863b001e000c0048001000a09bc003861f08c6055423e847b0995001e00482430ee20004001800f000a001c33e811f0602077400981ff044e18340e282530a9a1614005836b08f6005c33c859b096a168a005c00904860004001800f000a04dc003c26f07160d2c019868f05f20bdc3e084ed07c50016001800f060212fc0048243000e18b400587a50012001c2fa800b0cfa000c25f800f060218b400087710486003431f821f000a19e41a0823a801b026c36280cb0996139c22e82f7082e0fac1a083b0801700040048003001e0d2c25f8301000e18b42fa868303ba013c04d86cb03fe154c265868b0e661b4424d82f90c1a04f421f826104d609c402e8559080e0f64234861f0266163421a859900a21a2414c877a800f00243418007001219f43b8811101aa000c00783010baa090c0ee800b001a187c008872506d60e1423d80150c7e088400286790b3612d425183d10f8e1c4c02e40158c3e077433e810703121d0c069822d015219e419987e080230024001847f0ee2044400784bf00020cac1a0867907461d4431f805b06d611ec00887b8801b002c0ee80090cfa1dc40888003001e0c042ea8001044e00340ff860d038a050412985470a9a162c2c2801506d611ec00b86790b36) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h58 h60 h63 h64 h90 h92 h94 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u92 (R u90 Z1423 90) 92),Z2654,Z3990⟩,⟨(R u65 Z422 65),Z1765,Z2862,Z4154⟩,⟨(R u71 Z745 71),Z2117,Z3382,(R u71 Z745 71)⟩,⟨Z1032,Z2358,Z3760,Z1032⟩⟩,⟨⟨(R u65 Z65 65),Z1503,Z2686,(R Z4034 u27 27)⟩,⟨Z493,Z1868,(R u121 Z2944 121),Z493⟩,⟨Z778,Z2218,Z3445,Z778⟩,⟨Z1102,(R u63 Z2385 63),Z3832,Z1102⟩⟩,⟨⟨Z161,(R Z1604 u127 127),Z2754,(R Z4076 u60 60)⟩,⟨Z602,(R u101 Z1936 101),(R (R Z3182 u61 61) u64 64),Z602⟩,⟨Z877,Z2251,Z3589,Z877⟩,⟨Z1184,Z2484,Z3902,Z1184⟩⟩,⟨⟨(R u7 Z338 7),Z1712,Z2796,Z4118⟩,⟨Z675,Z2026,Z3307,Z675⟩,⟨(R Z943 u27 27),(R u101 Z2311 101),Z3675,(R Z943 u27 27)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2591 u122 122),Z3960,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 (R u90 Z1436 90) 92),Z2663,Z3994⟩,⟨Z440,Z1813,(R Z2885 u64 64),(R Z4159 u60 60)⟩,⟨Z758,Z2144,Z3388,Z758⟩,⟨Z1058,Z2366,Z3764,Z1058⟩⟩,⟨⟨(R u65 Z71 65),Z1515,Z2692,(R Z4038 u27 27)⟩,⟨Z535,(R u101 Z1898 101),(R u58 (R u57 Z2954 57) 58),Z535⟩,⟨Z810,Z2222,Z3454,Z810⟩,⟨(R Z1127 u94 94),(R u63 Z2401 63),Z3868,(R Z1127 u94 94)⟩⟩,⟨⟨Z261,(R Z1627 u28 28),Z2773,Z4092⟩,⟨(R Z625 u5 5),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z625 u5 5)⟩,⟨(R u90 Z899 90),Z2257,Z3616,(R u90 Z899 90)⟩,⟨Z1196,(R u121 Z2519 121),Z3920,Z1196⟩⟩,⟨⟨(R u7 Z344 7),Z1729,Z2802,Z4133⟩,⟨Z689,Z2031,Z3319,Z689⟩,⟨Z966,(R Z2325 u125 125),Z3708,Z966⟩,⟨(R u121 Z1277 121),(R (R Z2615 u49 49) u59 59),Z3967,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u25 25) u61 61),Z2676,Z4001⟩,⟨Z453,Z1831,Z2906,Z453⟩,⟨Z770,(R Z2166 u122 122),Z3427,Z770⟩,⟨Z1076,Z2370,Z3787,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z1562 63),(R u37 Z2703 37),(R Z4042 u27 27)⟩,⟨Z546,(R u37 Z1906 37),(R u121 Z3039 121),Z546⟩,⟨(R u1 Z823 1),Z2228,Z3510,(R u1 Z823 1)⟩,⟨(R u71 Z1165 71),(R Z2433 u127 127),Z3881,(R u71 Z1165 71)⟩⟩,⟨⟨Z287,(R (R Z1631 u28 28) u64 64),Z2784,Z4105⟩,⟨Z644,(R u101 (R u71 Z1988 71) 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z644⟩,⟨(R u90 Z905 90),Z2266,Z3620,(R u90 Z905 90)⟩,⟨Z1202,(R u121 Z2532 121),Z3932,Z1202⟩⟩,⟨⟨(R u71 Z366 71),Z1753,(R u63 Z2815 63),(R Z4137 u60 60)⟩,⟨(R Z703 u94 94),Z2054,Z3327,(R Z703 u94 94)⟩,⟨(R Z992 u28 28),Z2333,Z3719,(R Z992 u28 28)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2643,Z3974,(R u92 (R u90 Z1328 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1496 u94 94) u125 125),Z2681,Z4008⟩,⟨(R u90 Z483 90),Z1844,(R u121 Z2936 121),(R u90 Z483 90)⟩,⟨Z774,Z2170,Z3434,Z774⟩,⟨Z1097,Z2375,Z3828,Z1097⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1581,(R u101 Z2742 101),(R Z4046 u27 27)⟩,⟨(R Z571 u28 28),(R u37 Z1912 37),(R u92 Z3096 92),(R Z571 u28 28)⟩,⟨(R u65 Z856 65),Z2236,Z3524,(R u65 Z856 65)⟩,⟨(R u71 Z1172 71),(R Z2461 u64 64),Z3886,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1692 65) 101),Z2791,Z4109⟩,⟨Z659,Z2011,Z3301,Z659⟩,⟨Z913,Z2276,Z3663,Z913⟩,⟨Z1224,(R Z2564 u49 49),Z3947,Z1224⟩⟩,⟨⟨(R u1 Z392 1),Z1758,Z2833,(R Z4144 u60 60)⟩,⟨(R u7 Z720 7),(R u121 Z2100 121),Z3339,(R u7 Z720 7)⟩,⟨(R u92 Z1007 92),Z2345,Z3756,(R u92 Z1007 92)⟩,⟨Z1384,Z2647,(R Z3982 u27 27),Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u92 (R u90 Z1424 90) 92),Z2657,Z3991⟩,⟨(R u65 Z424 65),Z1773,Z2869,(R Z4155 u60 60)⟩,⟨(R u71 Z746 71),Z2135,Z3384,(R u71 Z746 71)⟩,⟨(R Z1046 u5 5),Z2359,Z3761,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z66 65),Z1504,Z2687,(R Z4035 u27 27)⟩,⟨Z497,Z1869,(R (R (R u121 Z2945 121) u122 122) u125 125),Z497⟩,⟨Z788,Z2219,Z3446,Z788⟩,⟨Z1109,(R u63 Z2388 63),Z3854,Z1109⟩⟩,⟨⟨Z164,Z1606,Z2762,Z4085⟩,⟨Z605,(R u101 Z1937 101),Z3198,Z605⟩,⟨(R u90 Z892 90),Z2252,Z3613,(R u90 Z892 90)⟩,⟨Z1187,Z2486,(R Z3905 u27 27),Z1187⟩⟩,⟨⟨(R u7 Z339 7),Z1723,Z2797,Z4125⟩,⟨Z676,Z2028,(R Z3313 u127 127),Z676⟩,⟨Z958,(R u101 Z2313 101),Z3689,Z958⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2592 u122 122),Z3961,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1445 92),Z2666,Z3995⟩,⟨Z441,Z1814,Z2887,(R Z4162 u60 60)⟩,⟨Z764,Z2145,Z3390,Z764⟩,⟨Z1064,Z2367,Z3776,Z1064⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1516,Z2697,(R Z4039 u27 27)⟩,⟨Z538,(R u101 Z1901 101),(R u121 Z3027 121),Z538⟩,⟨Z811,Z2223,Z3458,Z811⟩,⟨(R Z1128 u94 94),Z2404,Z3874,(R Z1128 u94 94)⟩⟩,⟨⟨Z267,(R (R Z1628 u28 28) u64 64),Z2780,Z4096⟩,⟨Z628,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z628⟩,⟨(R u90 Z901 90),Z2260,Z3617,(R u90 Z901 90)⟩,⟨Z1197,(R u121 Z2523 121),Z3921,Z1197⟩⟩,⟨⟨Z360,Z1749,Z2806,Z4134⟩,⟨Z696,Z2033,Z3321,Z696⟩,⟨Z970,Z2329,Z3710,Z970⟩,⟨(R u121 Z1279 121),(R (R Z2616 u49 49) u59 59),Z3970,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1471 u61 61),Z2678,Z4003⟩,⟨Z455,Z1839,Z2908,Z455⟩,⟨Z771,(R Z2167 u122 122),Z3430,Z771⟩,⟨Z1087,Z2371,Z3791,Z1087⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z1563 63),(R u37 Z2716 37),(R Z4043 u27 27)⟩,⟨(R Z567 u28 28),(R u37 Z1907 37),(R u121 Z3040 121),(R Z567 u28 28)⟩,⟨(R u65 Z840 65),Z2230,Z3512,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),Z2435,Z3882,(R u71 Z1167 71)⟩⟩,⟨⟨Z290,(R (R Z1632 u28 28) u64 64),Z2786,Z4106⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z647 u69 69)⟩,⟨(R u90 Z907 90),Z2273,Z3651,(R u90 Z907 90)⟩,⟨Z1205,Z2537,(R Z3933 u60 60),Z1205⟩⟩,⟨⟨(R u71 Z367 71),Z1754,(R u63 Z2817 63),Z4138⟩,⟨(R Z704 u94 94),Z2060,Z3328,(R Z704 u94 94)⟩,⟨(R Z994 u28 28),Z2336,Z3722,(R Z994 u28 28)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z2644,Z3976,(R (R (R u90 Z1339 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1497 u94 94) u125 125),Z2683,Z4011⟩,⟨(R u90 Z485 90),Z1847,(R u121 Z2937 121),(R u90 Z485 90)⟩,⟨Z775,(R (R Z2191 u41 41) u59 59),Z3436,Z775⟩,⟨Z1098,Z2377,Z3829,Z1098⟩⟩,⟨⟨Z155,Z1582,(R u101 Z2745 101),(R (R Z4047 u27 27) u60 60)⟩,⟨(R Z572 u28 28),Z1931,(R u92 Z3097 92),(R Z572 u28 28)⟩,⟨Z859,Z2238,Z3528,Z859⟩,⟨(R u71 Z1174 71),Z2464,Z3896,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1698 65) 101),Z2792,Z4110⟩,⟨Z670,Z2022,Z3302,Z670⟩,⟨Z917,(R u37 Z2291 37),Z3665,Z917⟩,⟨Z1233,Z2568,Z3955,Z1233⟩⟩,⟨⟨(R u1 Z398 1),Z1760,(R Z2856 u127 127),Z4149⟩,⟨(R u7 Z723 7),(R u121 Z2102 121),Z3359,(R u7 Z723 7)⟩,⟨Z1023,Z2347,Z3757,Z1023⟩,⟨Z1393,Z2648,Z3986,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 (R u90 Z1433 90) 92),Z2659,Z3992⟩,⟨(R u65 Z431 65),Z1787,(R Z2881 u64 64),Z4156⟩,⟨(R u71 Z749 71),(R u58 Z2136 58),Z3385,(R u71 Z749 71)⟩,⟨Z1051,Z2361,Z3762,Z1051⟩⟩,⟨⟨(R u65 Z68 65),Z1508,Z2689,(R Z4036 u27 27)⟩,⟨Z500,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2951 57) 58),Z500⟩,⟨Z799,Z2220,Z3449,Z799⟩,⟨Z1121,(R u63 Z2392 63),Z3861,Z1121⟩⟩,⟨⟨Z188,Z1608,Z2766,Z4086⟩,⟨Z609,(R u101 Z1938 101),(R (R Z3205 u122 122) u125 125),Z609⟩,⟨(R u90 Z895 90),Z2254,Z3614,(R u90 Z895 90)⟩,⟨Z1193,Z2487,(R Z3906 u27 27),Z1193⟩⟩,⟨⟨(R u7 Z340 7),Z1724,Z2798,(R Z4126 u60 60)⟩,⟨Z678,Z2029,(R Z3314 u127 127),Z678⟩,⟨Z961,(R u101 Z2317 101),Z3690,Z961⟩,⟨(R u121 Z1274 121),(R Z2593 u122 122),(R Z3963 u27 27),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,Z2674,(R Z3996 u60 60)⟩,⟨Z444,Z1817,Z2899,(R Z4165 u60 60)⟩,⟨Z768,Z2152,Z3397,Z768⟩,⟨Z1067,Z2368,Z3778,Z1067⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1553,Z2699,(R Z4040 u27 27)⟩,⟨Z540,(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),Z540⟩,⟨(R u1 Z814 1),Z2224,Z3501,(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),Z2409,Z3875,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1629 u28 28) u64 64),Z2781,(R Z4097 u60 60)⟩,⟨Z631,(R u37 (R u7 Z1973 7) 37),(R (R Z3210 u94 94) u122 122),Z631⟩,⟨Z903,Z2261,Z3618,Z903⟩,⟨Z1199,(R u121 Z2525 121),Z3922,Z1199⟩⟩,⟨⟨(R u71 Z364 71),Z1750,(R u63 Z2808 63),Z4135⟩,⟨(R Z701 u94 94),Z2034,Z3322,(R Z701 u94 94)⟩,⟨Z982,Z2330,Z3715,Z982⟩,⟨(R u121 Z1280 121),Z2641,Z3971,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1473 u25 25) u61 61),Z2679,Z4004⟩,⟨(R u90 Z472 90),Z1842,Z2910,(R u90 Z472 90)⟩,⟨Z772,(R Z2168 u122 122),Z3432,Z772⟩,⟨Z1090,Z2372,Z3823,Z1090⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z1568 63),(R u101 Z2729 101),(R Z4044 u27 27)⟩,⟨(R Z569 u28 28),(R u37 Z1908 37),(R u121 Z3041 121),(R Z569 u28 28)⟩,⟨(R u65 Z847 65),Z2232,Z3514,(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),(R Z2458 u64 64),Z3883,(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R u37 (R u1 Z1666 1) 37),Z2788,Z4107⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z652⟩,⟨(R u90 Z908 90),Z2274,Z3654,(R u90 Z908 90)⟩,⟨Z1212,Z2541,(R Z3934 u60 60),Z1212⟩⟩,⟨⟨(R u71 Z369 71),Z1755,(R u63 Z2821 63),Z4140⟩,⟨(R u7 Z716 7),(R u121 Z2093 121),Z3333,(R u7 Z716 7)⟩,⟨(R Z995 u28 28),Z2340,Z3752,(R Z995 u28 28)⟩,⟨(R u92 Z1373 92),Z2645,(R Z3977 u60 60),(R u92 Z1373 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1498 u94 94) u125 125),Z2684,Z4013⟩,⟨(R u90 Z486 90),Z1852,(R u121 Z2942 121),(R u90 Z486 90)⟩,⟨Z776,(R (R Z2193 u41 41) u59 59),Z3439,Z776⟩,⟨Z1100,Z2382,Z3830,Z1100⟩⟩,⟨⟨Z158,Z1590,(R Z2748 u125 125),(R Z4048 u27 27)⟩,⟨(R u92 Z589 92),(R u101 Z1932 101),(R Z3099 u122 122),(R u92 Z589 92)⟩,⟨Z864,Z2241,Z3545,Z864⟩,⟨(R u71 Z1175 71),Z2482,Z3898,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1703 65) 101),Z2793,(R Z4111 u60 60)⟩,⟨Z673,Z2024,Z3303,Z673⟩,⟨Z921,(R u101 Z2304 101),Z3670,Z921⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z2588 u122 122),Z3956,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z1761,(R Z2858 u127 127),(R Z4150 u60 60)⟩,⟨(R u71 Z739 71),(R u121 Z2106 121),Z3372,(R u71 Z739 71)⟩,⟨Z1025,Z2349,Z3758,Z1025⟩,⟨(R u92 (R u90 Z1421 90) 92),Z2651,Z3987,(R u92 (R u90 Z1421 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 (R u90 Z1435 90) 92),Z2660,Z3993⟩,⟨Z436,Z1799,(R Z2884 u64 64),Z4158⟩,⟨(R u71 Z751 71),(R Z2139 u41 41),Z3386,(R u71 Z751 71)⟩,⟨Z1054,Z2365,Z3763,Z1054⟩⟩,⟨⟨(R u65 Z70 65),Z1514,Z2690,(R Z4037 u27 27)⟩,⟨(R Z519 u27 27),(R u101 Z1892 101),(R u58 (R u57 Z2952 57) 58),(R Z519 u27 27)⟩,⟨Z807,Z2221,Z3452,Z807⟩,⟨(R Z1124 u94 94),(R u63 Z2394 63),Z3866,(R Z1124 u94 94)⟩⟩,⟨⟨Z247,Z1609,Z2768,Z4091⟩,⟨(R Z621 u5 5),(R u101 Z1939 101),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z621 u5 5)⟩,⟨Z897,Z2255,Z3615,Z897⟩,⟨Z1194,(R u121 Z2516 121),Z3914,Z1194⟩⟩,⟨⟨(R u7 Z341 7),Z1726,Z2799,(R Z4127 u60 60)⟩,⟨Z685,Z2030,(R Z3315 u127 127),Z685⟩,⟨Z964,(R u101 Z2320 101),Z3696,Z964⟩,⟨(R u121 Z1276 121),Z2594,Z3964,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u25 25) u61 61),Z2675,(R Z4000 u27 27)⟩,⟨Z451,Z1818,Z2903,Z451⟩,⟨Z769,(R Z2164 u122 122),Z3424,Z769⟩,⟨(R Z1072 u69 69),Z2369,Z3784,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z1557 63),Z2700,(R Z4041 u27 27)⟩,⟨Z541,Z1905,(R u121 Z3029 121),Z541⟩,⟨(R u1 Z817 1),Z2227,Z3505,(R u1 Z817 1)⟩,⟨(R u7 Z1145 7),(R Z2432 u127 127),Z3880,(R u7 Z1145 7)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1630 u64 64),Z2783,(R Z4098 u60 60)⟩,⟨Z635,(R u37 (R u7 Z1974 7) 37),(R u63 Z3231 63),Z635⟩,⟨(R u90 Z904 90),Z2263,Z3619,(R u90 Z904 90)⟩,⟨Z1200,(R u121 Z2529 121),Z3928,Z1200⟩⟩,⟨⟨(R u71 Z365 71),Z1752,(R u63 Z2811 63),Z4136⟩,⟨(R Z702 u94 94),Z2049,Z3325,(R Z702 u94 94)⟩,⟨(R Z991 u28 28),Z2332,Z3716,(R Z991 u28 28)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z2642,Z3973,(R u92 (R u90 Z1316 90) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1495 u94 94) u125 125),Z2680,Z4007⟩,⟨(R u90 Z476 90),Z1843,Z2911,(R u90 Z476 90)⟩,⟨Z773,(R Z2169 u122 122),Z3433,Z773⟩,⟨Z1091,Z2374,Z3826,Z1091⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z1569 63),(R u101 Z2736 101),(R Z4045 u27 27)⟩,⟨(R Z570 u28 28),(R u37 Z1909 37),(R u92 Z3085 92),(R Z570 u28 28)⟩,⟨(R u65 Z849 65),Z2234,Z3515,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R Z2460 u64 64),Z3885,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),Z2790,Z4108⟩,⟨Z657,(R u101 (R u71 Z2000 71) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z657⟩,⟨(R u90 Z910 90),Z2275,Z3656,(R u90 Z910 90)⟩,⟨Z1221,Z2560,(R Z3943 u27 27),Z1221⟩⟩,⟨⟨(R u1 Z389 1),Z1757,(R u63 Z2824 63),Z4142⟩,⟨(R u7 Z719 7),(R u121 Z2096 121),Z3335,(R u7 Z719 7)⟩,⟨(R Z996 u28 28),Z2342,Z3754,(R Z996 u28 28)⟩,⟨(R u92 Z1375 92),Z2646,Z3980,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1502,Z2685,(R Z4014 u60 60)⟩,⟨Z488,Z1865,(R u121 Z2943 121),Z488⟩,⟨Z777,Z2217,Z3443,Z777⟩,⟨Z1101,Z2383,Z3831,Z1101⟩⟩,⟨⟨Z159,Z1591,Z2753,(R Z4062 u60 60)⟩,⟨Z599,(R u101 Z1933 101),Z3158,Z599⟩,⟨Z865,Z2250,Z3550,Z865⟩,⟨Z1182,Z2483,Z3900,Z1182⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1704 65) 101),Z2794,Z4115⟩,⟨Z674,Z2025,Z3304,Z674⟩,⟨Z924,(R u101 Z2307 101),Z3672,Z924⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2589 u122 122),(R Z3957 u60 60),(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z1763,Z2859,Z4153⟩,⟨(R u71 Z742 71),Z2112,Z3373,(R u71 Z742 71)⟩,⟨Z1028,Z2356,Z3759,Z1028⟩,⟨(R u92 (R u90 Z1422 90) 92),Z2653,Z3989,(R u92 (R u90 Z1422 90) 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
