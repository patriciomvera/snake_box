import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228309015) (lf 1008925627905638552) (lf 16577650871)) (node (node (lf 5435957257) (lf 139650460008506) (lf 5435957257) (lf 5435957257)) (lf 69823216705567) (lf 123709890961617) (lf 70927023743073)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 48933166964805) (lf 7584161865) (lf 3490121)) (node (lf 127005875314855) (lf 8855446076609906966672) (lf 9372026984762366017742) (lf 11275395112))) (node (node (node (lf 13221568645) (lf 14228488276) (lf 13221568645) (lf 13221568645)) (lf 4362526745) (lf 68725987057693) (lf 17114816747)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 140200551866527) (lf 1876069) (lf 141304224686305)) (node (lf 14966579355) (lf 876623) (lf 1080992018976014504) (lf 3490135)) (node (lf 1044928033423917192) (lf 9003002018649834406084) (lf 9445818464107210014928) (lf 15301927012))) (node (node (node (lf 1122313) (lf 14362001460) (lf 1122313) (lf 1122313)) (lf 138001528610971) (lf 139103053717661) (lf 9445872513900345131228)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 1630403) (lf 1892455) (lf 3383707)) (node (lf 15101075609) (lf 7315628109) (lf 13429788191944845590604) (lf 3506535)) (node (lf 1062952877763674276) (lf 9076798002144061571222) (lf 2007267) (lf 13892780056))) (node (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (lf 106115557187757) (lf 140202833862815) (lf 140204310388927)) (node (node (lf 119307280507017) (lf 123159530176596) (lf 119307280507017) (lf 119307280507017)) (lf 125908377182341) (lf 9076870067985174806694) (lf 3473717)) (node (lf 95119098552483) (lf 1695943) (lf 139104127393965) (lf 3391869)) (node (lf 11215908654132681310224) (lf 5973385289) (lf 16443547861) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 135801968320663) (lf 16846135515) (lf 860249)) (node (node (lf 1187977) (lf 12885549120) (lf 1187977) (lf 1187977)) (lf 106115691405487) (lf 9445746397716005191888) (lf 8658067521)) (node (node (lf 10537361549) (lf 138553901154406) (lf 10537361549) (lf 10537361549)) (lf 99135754527523827993837576) (lf 128108608659657) (lf 3244369)) (node (lf 127005875364007) (lf 14430150867) (lf 9372022478413690945710) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 15436447846) (lf 11074183301) (lf 11074183301)) (lf 4362510377) (lf 123709890977949) (lf 16846119099)) (node (node (lf 86321931657363) (lf 15436636262) (lf 86321931657363) (lf 86321931657363)) (lf 9371810785588751483038) (lf 13134568226422340206628) (lf 1157564759124345056)) (node (lf 10671595673) (lf 1794253) (lf 16040960235) (lf 3440993)) (node (lf 96218878664867) (lf 9003002017000365523092) (lf 1153054011731804368) (lf 17046757502))) (node (node (node (lf 110511187370117) (lf 16107044916) (lf 110511187370117) (lf 110511187370117)) (lf 9224227824150619963546) (lf 9298167940976811344028) (lf 9335178535360133824700)) (node (node (lf 100615985488019) (lf 14362992726) (lf 100615985488019) (lf 100615985488019)) (lf 55531042054213) (lf 108203214782563847118798886) (lf 3244301)) (node (lf 6644080675) (lf 14027432077) (lf 139104127639781) (lf 3375473)) (node (lf 1062952877763625100) (lf 1777753) (lf 2023651) (lf 125354526933016))) (node (node (node (lf 918828892453732493) (lf 139650191573046) (lf 918828892453732493) (lf 918828892453732493)) (lf 139100906021037) (lf 9371950412022486253726) (lf 9445881521099733975230)) (node (node (lf 14563877001) (lf 138552693194836) (lf 14563877001) (lf 14563877001)) (lf 8412670172895966150788) (lf 57731273498697) (lf 3522875)) (node (lf 125905692598437) (lf 62128917192781) (lf 69826572574823) (lf 3506557)) (node (lf 12282388643) (lf 6510288921) (lf 974951) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 1409076) (lf 1597587) (lf 1597587)) (lf 1107986125593821334) (lf 14698569883) (lf 8389615675)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 106115691372703) (lf 6913024035) (lf 8657969217)) (node (lf 8117414155484147122316) (lf 128107668906121) (lf 128108608430249) (lf 3424597)) (node (lf 1384489) (lf 14430134419) (lf 111225898279995991999184976) (lf 1105987))) (node (node (node (lf 1105927) (lf 12482723892) (lf 1105927) (lf 1105927)) (lf 434217) (lf 123709890928845) (lf 14020102025499227422780)) (node (node (lf 117108525703317) (lf 13422420040) (lf 117108525703317) (lf 117108525703317)) (lf 4362592317) (lf 130307497435301) (lf 3195139)) (node (lf 15101075615) (lf 1794243) (lf 16846282987) (lf 3391845)) (node (lf 129204227498147) (lf 103367511432038939215151174) (lf 974931) (lf 10200973336))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 35738222026781) (lf 1826911) (lf 115457138711704186634747966)) (node (node (lf 7895918115861830975622) (lf 15436734566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97926681079912863791333380) (lf 128108608643239) (lf 3326223)) (node (lf 11476983971) (lf 15906611405) (lf 132507057823949) (lf 3359091)) (node (lf 16040452267) (lf 48934106603545) (lf 2056403) (lf 139648178307096))) (node (node (node (lf 1187975) (lf 12482895930) (lf 1187975) (lf 1187975)) (lf 139100905906333) (lf 12987084341976450695256) (lf 2105473)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3195205)) (node (lf 1026913085091496068) (lf 101553901350691461298487312) (lf 140203907735787) (lf 3408255)) (node (lf 837769598262853778) (lf 119311441764505) (lf 8523800663) (lf 11274715176)))) (node (node (node (node (lf 4630683653) (lf 1597612) (lf 4630683653) (lf 4630683653)) (lf 3691421737) (lf 53332555817045) (lf 17114833147)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 105015911309487) (lf 15772475619) (lf 141304359002305)) (node (lf 1564831) (lf 8560262138234951729288) (lf 132506789159081) (lf 3359063)) (node (lf 128104447385737) (lf 12544200349672429731860) (lf 132507192107241) (lf 1695879))) (node (node (node (lf 1122439) (lf 13422362676) (lf 1122439) (lf 1122439)) (lf 335897) (lf 123709890863261) (lf 139105067180253)) (node (node (lf 954846693886673028) (lf 123158724870216) (lf 954846693886673028) (lf 954846693886673028)) (lf 140750441922748) (lf 8707908163813707907236) (lf 3350935)) (node (lf 12953297041) (lf 1679437) (lf 1941613) (lf 3359079)) (node (lf 1053944579064422562) (lf 122610110881991) (lf 679987) (lf 10201096216))) (node (node (node (lf 1155085) (lf 13893025846) (lf 1155085) (lf 1155085)) (lf 35738221977629) (lf 123710025195735) (lf 141304358887615)) (node (node (lf 84122774184073) (lf 16913129596) (lf 84122774184073) (lf 84122774184073)) (lf 117111478853765) (lf 9076870068535266394278) (lf 3309863)) (node (lf 8338730055520019054755) (lf 647239) (lf 132507057627309) (lf 3449251)) (node (lf 1071961176664260774) (lf 5973401673) (lf 1728691) (lf 100066027552796))) (node (node (node (lf 1433735) (lf 123157785346106) (lf 1433735) (lf 1433735)) (lf 69823350956091) (lf 123710025212121) (lf 70927023841345)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (lf 8486430125394151096454) (lf 62129454227529) (lf 3342663)) (node (lf 100616656707747) (lf 132506252353737) (lf 140203907735727) (lf 3539327)) (node (lf 11363464594523139899412) (lf 123709622493337) (lf 17114783959) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 105015642841255) (lf 977398781112287384) (lf 974953)) (node (node (lf 5436219409) (lf 12885450816) (lf 5436219409) (lf 5436219409)) (lf 69823216672815) (lf 15101305049) (lf 70927023611969)) (node (node (lf 10478164998020038606868) (lf 131956697071716) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 57729796874311) (lf 7584161833) (lf 3195211)) (node (lf 100617059360931) (lf 1728595) (lf 8855513644349823500462) (lf 1409159))) (node (node (node (lf 10000375941) (lf 14362706006) (lf 10000375941) (lf 10000375941)) (lf 532535) (lf 68725718556701) (lf 17114816731)) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (lf 140200551833775) (lf 57731139264581) (lf 141304224686273)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 7449976939) (lf 3318163)) (node (lf 127554691580040) (lf 8117540287063797563540) (lf 1153054011731837160) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 15033172020) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7010609527555859234970) (lf 139103053652125) (lf 9445872513900345131196)) (node (node (lf 100615985504407) (lf 139651399532616) (lf 100615985504407) (lf 100615985504407)) (lf 1728707) (lf 57731273482311) (lf 3211529)) (node (lf 15101075601) (lf 14027432133) (lf 132507057873125) (lf 3539303)) (node (lf 1062944631225090188) (lf 9076770979996205891734) (lf 2007251) (lf 116558433779736))) (node (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 106115557187741) (lf 140202699612375) (lf 140203773386943)) (node (node (lf 10268876937) (lf 125358553464916) (lf 10268876937) (lf 10268876937)) (lf 8412670172896167502018) (lf 1908841) (lf 3506485)) (node (lf 125905424130211) (lf 1827023) (lf 9298240007368016167116) (lf 3416479)) (node (lf 1466419) (lf 5973385241) (lf 138554908639444) (lf 13892812828)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 855784546461073558) (lf 14832853147) (lf 70376663875672)) (node (node (lf 14026940553) (lf 13893107776) (lf 14026940553) (lf 14026940553)) (lf 106115691405471) (lf 1859683) (lf 70926889525345)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 99135754527527676485877768) (lf 128108608659625) (lf 3342673)) (node (lf 6715398561535624495238) (lf 14698586323) (lf 1974385) (lf 12483354682))) (node (node (node (lf 13221666949) (lf 16107536496) (lf 13221666949) (lf 13221666949)) (lf 4362510361) (lf 139103053766869) (lf 2072701)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 9371810785588483047582) (lf 13134550210374361710628) (lf 1157564759124213952)) (node (lf 12953313437) (lf 1925325) (lf 15906726115) (lf 3490145)) (node (lf 102816082665643) (lf 9003002018649834291348) (lf 1153054011597586640) (lf 85772107743256))) (node (node (node (lf 110512261111941) (lf 16912449588) (lf 110512261111941) (lf 110512261111941)) (lf 9224218816401005428890) (lf 9298167940976811278492) (lf 9445872510601273245884)) (node (node (lf 118209782145171) (lf 15034081376) (lf 118209782145171) (lf 118209782145171)) (lf 55530236715013) (lf 108203214755541699262988326) (lf 3162383)) (node (lf 11208532131) (lf 14832738501) (lf 130307900350637) (lf 3408241)) (node (lf 7449468967) (lf 53332287348821) (lf 2023635) (lf 126454038577176))) (node (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (lf 106115557073053) (lf 1843297) (lf 9445881521099197104318)) (node (node (lf 972861642219094152) (lf 139652204838996) (lf 972861642219094152) (lf 972861642219094152)) (lf 1630279) (lf 57731273498665) (lf 3350935)) (node (lf 125905424130181) (lf 62128917192777) (lf 62129856897071) (lf 3539325)) (node (lf 12282388627) (lf 5973286937) (lf 974935) (lf 138548935098396)))) (node (node (node (node (lf 1597603) (lf 12215222326) (lf 1597603) (lf 1597603)) (lf 1107989974220062870) (lf 16846119067) (lf 8523833451)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 140200686117047) (lf 15504023779) (lf 8657838145)) (node (lf 6375596059) (lf 8560262142083443769540) (lf 132506789388489) (lf 3473749)) (node (lf 22542605918217) (lf 8043744303020015894674) (lf 111225898279995991999184944) (lf 1597575))) (node (node (node (lf 73735) (lf 12885426228) (lf 73735) (lf 73735)) (lf 434201) (lf 139103322218709) (lf 14020102025498287898684)) (node (node (lf 117108257235077) (lf 13893173320) (lf 117108257235077) (lf 117108257235077)) (lf 12953575613) (lf 134705543946405) (lf 3227907)) (node (lf 10537345169) (lf 1925315) (lf 16040943787) (lf 3424613)) (node (lf 129205167038635) (lf 103367511432038939215151126) (lf 1007715) (lf 100065759117336))) (node (node (node (lf 6198790635083801870468) (lf 13087719478) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 33539064504349) (lf 69825498701915) (lf 115457138711704186634616894)) (node (node (lf 7896026205551422750854) (lf 16107044943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 117111747322053) (lf 128108608413863) (lf 3522845)) (node (lf 12013854883) (lf 14832738445) (lf 132507057823917) (lf 3391859)) (node (lf 12819226791) (lf 53332287348809) (lf 2056371) (lf 92369446043676))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 864795044787617948) (lf 12987084341976450695248) (lf 8658083965)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 98531217821735768159698950) (lf 7047274569) (lf 3227973)) (node (lf 1368103) (lf 132505178579145) (lf 132507192090799) (lf 3441023)) (node (lf 4094074917) (lf 123709622509721) (lf 8523800631) (lf 100066832859176)))) (node (node (node (node (lf 4630814725) (lf 13423181896) (lf 4630814725) (lf 4630814725)) (lf 3691421721) (lf 53332555767885) (lf 16980599019)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 105015911309471) (lf 15504007331) (lf 141304358904033)) (node (lf 1826975) (lf 8560262142083443769480) (lf 1080992019110461640) (lf 3408215)) (node (lf 92919873962120) (lf 12544182333624451366932) (lf 141303419363565) (lf 14228185172))) (node (node (node (lf 1237127) (lf 647220) (lf 1237127) (lf 1237127)) (lf 1531963) (lf 139103322218653) (lf 139105067180221)) (node (node (lf 954848892909928580) (lf 125357748158536) (lf 954848892909928580) (lf 954848892909928580)) (lf 565315) (lf 9003056068993060733092) (lf 3449251)) (node (lf 15101075613) (lf 5436448837) (lf 62129722712165) (lf 3408231)) (node (lf 130304812884133) (lf 122609976533143) (lf 13651140118577370775602) (lf 13087473688))) (node (node (node (lf 1207006482650996740) (lf 116560447045686) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 68723839311925) (lf 140202833862875) (lf 141304358756543)) (node (node (lf 119307280507029) (lf 17046683727) (lf 119307280507029) (lf 119307280507029)) (lf 125907571875973) (lf 8781695141208057757862) (lf 3178801)) (node (lf 1351717) (lf 778319) (lf 139104127590605) (lf 3187075)) (node (lf 62125695688745) (lf 5973401625) (lf 9224480056518695862450) (lf 102265050841116))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 69823350956087) (lf 123710025212113) (lf 8658083953)) (node (node (lf 981871590655615122) (lf 131956428636256) (lf 981871590655615122) (lf 981871590655615122)) (lf 8486466157489704943750) (lf 62129454227497) (lf 3375433)) (node (lf 127004935774371) (lf 132505178546321) (lf 140203773485287) (lf 10200743943)) (node (lf 1499191) (lf 119311307448473) (lf 17114783927) (lf 109962437656616))))) (node (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 105015642742935) (lf 14967087323) (lf 974937)) (node (node (lf 9731940489) (lf 13087801408) (lf 9731940489) (lf 9731940489)) (lf 69823216672799) (lf 15101305041) (lf 8658067569)) (node (node (lf 10478164998020038557708) (lf 139653278580836) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 99135754527527676485877828) (lf 7047028777) (lf 3244363)) (node (lf 127005338427555) (lf 5839167571) (lf 9372026984762365821102) (lf 425991))) (node (node (node (lf 11074117765) (lf 15033794656) (lf 11074117765) (lf 11074117765)) (lf 450601) (lf 123709890978005) (lf 17114816699)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 140200551833759) (lf 57731139264549) (lf 141304224555201)) (node (lf 14966579351) (lf 1695949) (lf 7449960547) (lf 3375457)) (node (lf 127554691563656) (lf 9003002018649834406036) (lf 1085498367919587536) (lf 16107233392))) (node (node (node (lf 92918464454789) (lf 15301640244) (lf 92918464454789) (lf 92918464454789)) (lf 9224227824150620029098) (lf 9298167940976811344076) (lf 9445872513900345000124)) (node (node (lf 118208171548823) (lf 14227767375) (lf 118208171548823) (lf 118208171548823)) (lf 1859779) (lf 61029942616135) (lf 3293449)) (node (lf 864778000343957648) (lf 14832771277) (lf 139104396091627) (lf 3195245)) (node (lf 1062952877763674252) (lf 9076798002144061472918) (lf 2007219) (lf 117657945423896))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 139101174472891) (lf 8265145767599913156766) (lf 9445881521099734106334)) (node (node (lf 14563877013) (lf 126458065109076) (lf 14563877013) (lf 14563877013)) (lf 7822338331541218279556) (lf 62129454243941) (lf 3522869)) (node (lf 125905692565667) (lf 1958095) (lf 8855504637150434525356) (lf 3441021)) (node (lf 3959857203) (lf 6510288969) (lf 2023543) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 1107989974220161190) (lf 14967070931) (lf 2056315)) (node (node (lf 1712273) (lf 116561118134336) (lf 1712273) (lf 1712273)) (lf 140200686117051) (lf 6913040483) (lf 70926889525313)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 99135754527527676485861384) (lf 132506789404873) (lf 3375445)) (node (lf 8486285992611741450374) (lf 14295916691) (lf 62129856946257) (lf 12885426183))) (node (node (node (lf 13221798021) (lf 17047060606) (lf 13221798021) (lf 13221798021)) (lf 532533) (lf 121510733455517) (lf 14020102025499227553884)) (node (node (lf 117108525670547) (lf 16913031292) (lf 117108525670547) (lf 117108525670547)) (lf 9371806279240076607646) (lf 125909316706469) (lf 1157564758318907584)) (node (lf 12953313433) (lf 1794255) (lf 16846266603) (lf 3514795)) (node (lf 129204361732267) (lf 1761367) (lf 1007735) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 17046683700) (lf 92919001391241) (lf 92919001391241)) (lf 1548349) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3211535)) (node (lf 11476967587) (lf 15906480325) (lf 139104127639725) (lf 3457393)) (node (lf 11745452199) (lf 48934106603593) (lf 2023603) (lf 131951596797976))) (node (node (node (lf 647215) (lf 13087752250) (lf 647215) (lf 647215)) (lf 139101174472877) (lf 53332690018385) (lf 9445881518900173848766)) (node (node (lf 32437539397651) (lf 123159664394326) (lf 32437539397651) (lf 32437539397651)) (lf 56630687899719) (lf 7584161895) (lf 3547567)) (node (lf 125905692565637) (lf 62128917192721) (lf 69826572574767) (lf 3359103)) (node (lf 12550824099) (lf 123709622509781) (lf 974903) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 12483657786) (lf 873787397950718084) (lf 873787397950718084)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 8523833435)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 140200686117039) (lf 15772459235) (lf 141304359002353)) (node (lf 1302683) (lf 7969930299079227113608) (lf 132506789388457) (lf 3490133)) (node (lf 92919941079177) (lf 1744981) (lf 111225898279995991730552880) (lf 13422878792))) (node (node (node (lf 319495) (lf 548916) (lf 319495) (lf 319495)) (lf 532521) (lf 123709890928797) (lf 141304224768237)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (lf 141300197744829) (lf 9003074085041039229124) (lf 3252619)) (node (lf 12953297049) (lf 1925339) (lf 15772442795) (lf 3457381)) (node (lf 129204361715875) (lf 103367511405016791359471638) (lf 1007699) (lf 102264782405656))) (node (node (node (lf 7379382255801213173892) (lf 109963377180726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 68723570860085) (lf 69825498701911) (lf 115457138711704186097745982)) (node (node (lf 1253401) (lf 16107823216) (lf 1253401) (lf 1253401)) (lf 125907840344261) (lf 131407143297191) (lf 3162407)) (node (lf 15235080355) (lf 15906480269) (lf 139104396091597) (lf 3506547)) (node (lf 16040452263) (lf 6510288983) (lf 1859795) (lf 11544002588))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 1135012671898730652) (lf 12987084341976450662480) (lf 70927023841393)) (node (node (lf 120409073885339) (lf 139652339056726) (lf 120409073885339) (lf 120409073885339)) (lf 127008023060679) (lf 7047274537) (lf 3162439)) (node (lf 88858040197222780681601030) (lf 132506252353741) (lf 140203907735783) (lf 3473791)) (node (lf 4094074901) (lf 119311441666201) (lf 7986798679) (lf 102265856147496)))) (node (node (node (node (lf 10000343173) (lf 1409103) (lf 10000343173) (lf 10000343173)) (lf 450613) (lf 68725987057749) (lf 16980599003)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 140200551866551) (lf 15772442787) (lf 141304358904001)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 1049465172316979368) (lf 3424599)) (node (lf 127554691580068) (lf 12544200349672429617172) (lf 132507192107217) (lf 14362402902))) (node (node (node (lf 1368199) (lf 1695796) (lf 1368199) (lf 1368199)) (lf 94905178124558541550665770) (lf 139103053717709) (lf 139105067049149)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 581699) (lf 9003074083391570215076) (lf 3514795)) (node (lf 12953264273) (lf 7315529805) (lf 68727060930661) (lf 3424615)) (node (lf 130303739076749) (lf 9076798002144061571270) (lf 2023669) (lf 109961363914776))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 68723839311901) (lf 140202833862871) (lf 140204578824415)) (node (node (lf 10268893321) (lf 17047347326) (lf 10268893321) (lf 10268893321)) (lf 125908377247941) (lf 9076843046387410583718) (lf 3326257)) (node (lf 55528894275619) (lf 909391) (lf 139104127590573) (lf 3219847)) (node (lf 62126769446953) (lf 53332287332425) (lf 16980549861) (lf 105563585773596))) (node (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823216705591) (lf 15101321437) (lf 8658083937)) (node (node (lf 981886983952629915) (lf 138553498501216) (lf 981886983952629915) (lf 981886983952629915)) (lf 1646665) (lf 7047258185) (lf 3424585)) (node (lf 100617059377319) (lf 132506252353681) (lf 140203773485231) (lf 10201653272)) (node (lf 4228309043) (lf 123709622395033) (lf 16577781975) (lf 11274936360))))) (node (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 135802505322663) (lf 14832853203) (lf 1056857)) (node (node (lf 1187981) (lf 109964048269376) (lf 1187981) (lf 1187981)) (lf 106115691405495) (lf 17248821469) (lf 8658067553)) (node (node (lf 10537361557) (lf 131956831289446) (lf 10537361557) (lf 10537361557)) (lf 99135164195684672269221896) (lf 132506789404901) (lf 3342667)) (node (lf 127005875298467) (lf 6107603027) (lf 9372026984762097385646) (lf 1105972))) (node (node (node (lf 13221601413) (lf 15302230116) (lf 13221601413) (lf 13221601413)) (lf 450585) (lf 139103322218715) (lf 16846250171)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 7084410014100092207262) (lf 13134568226422340206660) (lf 141303419248833)) (node (lf 14966841503) (lf 1679555) (lf 7181459499) (lf 3408225)) (node (lf 1400875) (lf 9002984002601856041108) (lf 1153054011731837136) (lf 16912539772))) (node (node (node (lf 92919001325701) (lf 15435874356) (lf 92919001325701) (lf 92919001325701)) (lf 9224227824150620029082) (lf 8265136760400524181660) (lf 9445872513899808129212)) (node (node (lf 118209782161559) (lf 14228774996) (lf 118209782161559) (lf 118209782161559)) (lf 1613893) (lf 108203214782563847118798918) (lf 3326217)) (node (lf 1008911880251736208) (lf 15906513101) (lf 132507057873069) (lf 3244397)) (node (lf 8707709974640019669132) (lf 9076798001593970114710) (lf 2056439) (lf 123155503644696))) (node (node (node (lf 918820095555379332) (lf 138550679928886) (lf 918820095555379332) (lf 918820095555379332)) (lf 103916399599773) (lf 9371954918371161129118) (lf 9445881521099734106302)) (node (node (lf 119307280490633) (lf 131955623329876) (lf 119307280490633) (lf 119307280490633)) (lf 8412634141899923931268) (lf 7047274597) (lf 3359035)) (node (lf 95119098552453) (lf 1712209) (lf 1957999) (lf 3473789)) (node (lf 12550856883) (lf 53332287234073) (lf 1040503) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 1107989974220161174) (lf 14967070875) (lf 8523849851)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 106115691372719) (lf 7181475939) (lf 8657969249)) (node (node (lf 14832345229) (lf 139654889193596) (lf 14832345229) (lf 14832345229)) (lf 114912455614661) (lf 132506789404841) (lf 3391829)) (node (lf 8486322024707295297670) (lf 14698602707) (lf 62129856913489) (lf 12886007872))) (node (node (node (lf 7231862348606289805445) (lf 12214255668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557105689) (lf 139103053766813) (lf 14020102025499227553852)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 1581121) (lf 130307766132901) (lf 1157563658807279808)) (node (lf 15100797081) (lf 1925327) (lf 15906726059) (lf 3375461)) (node (lf 102815948431523) (lf 52232775721031) (lf 974947) (lf 11543969816))) (node (node (node (lf 110512261177481) (lf 102266795671606) (lf 110512261177481) (lf 110512261177481)) (lf 35738222026805) (lf 9298167940976408625308) (lf 115457138711704186634747998)) (node (node (lf 6715326495144419672198) (lf 15302516836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97926090784102505085681668) (lf 128108608643271) (lf 3244303)) (node (lf 12013838499) (lf 13758931085) (lf 139104396091621) (lf 3482023)) (node (lf 12819226795) (lf 5973401685) (lf 2056419) (lf 138548666662936))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 139101174472861) (lf 106390194929471084095537232) (lf 9408965512754617893054)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3178821)) (node (lf 774711505958748292) (lf 101553310987325458780586000) (lf 132507192090855) (lf 3383707)) (node (lf 12550824083) (lf 119311441764553) (lf 8523800679) (lf 11544100904)))) (node (node (node (node (lf 2483200005) (lf 12886310976) (lf 2483200005) (lf 2483200005)) (lf 4362526773) (lf 1810525) (lf 8523833403)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 140200686117023) (lf 15369789603) (lf 141304359002337)) (node (lf 1302679) (lf 8560226109437932765320) (lf 128108474212521) (lf 3539285)) (node (lf 128104447402149) (lf 12544200349672429731908) (lf 111225898279994892218925104) (lf 1105999))) (node (node (node (lf 581639) (lf 1597492) (lf 581639) (lf 581639)) (lf 532505) (lf 139103322218701) (lf 141304224768189)) (node (node (lf 702645114753925252) (lf 117661166649416) (lf 702645114753925252) (lf 702645114753925252)) (lf 17248559295) (lf 9003074085041039229092) (lf 3326211)) (node (lf 15100780697) (lf 1053962173398220994) (lf 9224444023324234498218) (lf 3506533)) (node (lf 129205167055019) (lf 103367511432038939215052822) (lf 811091) (lf 105563317338136))) (node (node (node (lf 7379454313395251101828) (lf 12214460470) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 68723570860061) (lf 69825498701855) (lf 115457138711701987074490430)) (node (node (lf 10268893333) (lf 16912449615) (lf 10268893333) (lf 10268893333)) (lf 125908377215173) (lf 9076870068535266394310) (lf 3211559)) (node (lf 15235113123) (lf 663631) (lf 139104396091565) (lf 3252619)) (node (lf 16040583343) (lf 53332287348761) (lf 1859763) (lf 10469408796))) (node (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 1564735) (lf 12987084341976316444752) (lf 70927023841377)) (node (node (lf 102815008776339) (lf 125359358771296) (lf 102815008776339) (lf 102815008776339)) (lf 7896134315035445444742) (lf 7584161893) (lf 3227975)) (node (lf 96218610196643) (lf 132505178579089) (lf 132507192058031) (lf 3506559)) (node (lf 3557072917) (lf 123709622493385) (lf 17114783975) (lf 105564391079976)))) (node (node (node (node (lf 11074084997) (lf 1695916) (lf 11074084997) (lf 11074084997)) (lf 4362526761) (lf 53332555767837) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 1597519) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866543) (lf 8634112179769926238370) (lf 141304358772929)) (node (lf 12819095707) (lf 647245) (lf 1080992019110232232) (lf 3473751)) (node (lf 1044928033423917192) (lf 121510330785989) (lf 141303419347177) (lf 15033491552))) (node (node (node (lf 1630343) (lf 14227767348) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665754) (lf 121510330736797) (lf 139104664395965)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 1614019) (lf 9003074085041038983332) (lf 3547567)) (node (lf 15100747921) (lf 6241755205) (lf 13429788193594314408012) (lf 3457383)) (node (lf 846771849111306380) (lf 8191327264458147414166) (lf 2056437) (lf 10201194520))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 68723570810909) (lf 123710025162911) (lf 140204578693311)) (node (node (lf 14563877015) (lf 117661971955796) (lf 14563877015) (lf 14563877015)) (lf 125907840311429) (lf 9076870068535266164902) (lf 3424565)) (node (lf 55528894275589) (lf 1712335) (lf 130307497500845) (lf 3375485)) (node (lf 62125695639569) (lf 6510288981) (lf 16980549845) (lf 13087506460))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 69823216705583) (lf 123710025179345) (lf 8658083905)) (node (node (lf 981886983952621714) (lf 139653010145376) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535120453701) (lf 7047258153) (lf 3457353)) (node (lf 127005338443943) (lf 8265082710607389065360) (lf 140203773452463) (lf 10470088732)) (node (lf 3691405335) (lf 1008925627905638600) (lf 16577781943) (lf 13892911144))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7252fc5e9121524762e785bf0a2e12da38ac0c7041d1af628584b6894b186442684a511ea192e30c88dd0f52174c2e38231043a08cc116880f10d21f4444d80c71342083c148813d00f9129630f8619110217ac1e783850c9619c435e87ed04a6029c2528a5f0732107c47f46c184661f4235ec619045a226c11981350fa1192e30c88af11ba186c2df86bd014e1fb448e86c10c9609c441646c18c3222bc46e86c113bd1af630c88af11ba277c35e86c18ac220b235ec619115e23744ef86bd120a1b0427184f709fa243446183730b551af630c861f110207942df861b115e23744ef8a61045a226c11987d1043a21a4118880f070a0f3c2f587a90b9e298c163839b0e2a129435e86e303f2056c25b8515121a1a3c0a088fe8d83186430f888103ca16fc30d88af11ba277c53082330fa208744348231101e0e141e785eb0c1a174c2e38a6707361c3438a86c10d7a1d4437185bb03f212340ad890b03020844534c0dd0335299e30c88af11ba277c116889b04661f44118880f079e17ac30582c91186050447f868f121a0dcc532c5190b55298e2e985cf0b8e16fc25e84b502c6065c0b58211017e0052530c8dd115e093412987ed105a24742b0864a94bf1a9452ec22d1135129630f86191102079445788dd13be18342e785bf0e1a1c5436086bd0ea21b8c2dd860b03f2138c252815b120a156c25b4a5b82f2083252cc2dd0979295e2e885bf05a60fbc1d041b9839a05440dc40ff823a03fa52ac2db0975294e51c816b034212dc25d834d00420b924a0c12f128129460638210949f124c2fe82f50a121372526c50b0339292e2f8860f08aa107432989db0c6128f62158a3c8e331dbc38c4a4983ce0a1c1234a4786a214bc19b4a45881603ea521c16b034129060b68165002928fe16e83a0947b0e2c1d44a3b89260b5c28484ba947317840b582e1097528de06283c0946b0acc3224a338a8a1682518c56f0932135a517c38f077928b6061807c94570e2c1d04a298a86289e24a84b4944b060426e4a2381660e9a510c04905b20c6250fc5750302136250ec2930ccd286e06382f50785286624684a8942f0bec28882f6942b183c3174a138a5216140eb81d10489148e2918525094d195e1c283b281030c2404083048cab195c2d68654847b185c11e4a11826a04dc4484a0f83aa068a506c76514171d6438846478c8e16fc3254a0982f227b2503c383078128164fd807d01e20a6c12349fb835627ea501c1d30345280616b84b493ff15a42c849fd8b9e19224fdc299048927e614d807c93ef17ec10749f589c6182a4f9c68f0c150a8614f82a100f927c6449854f112d27be44984f7112d25560f4895493db05840cd49eb835e092a4f4c0b10882177c1c483a485170a2414549e788aa194a4f2c29d041d278e0be8299041527862ea83a493bf186c30e833693bb177c220826f0c892056127881493b7257c3af49d9852a0a5c03e49718346052c0d2473992e21ce24ebc287041d27560bc821093a705f403e49d184b61f3a4e7c169034927360b181a0932309b44c849cb8aba12da4e4c54f096d271e2ab85aa938b0d341a58640938706040d049c18af201f24dfc6190c8126f627b860a93770bd42fe83c2937313dc2f5860a936f05e400a49b58c2218c24d9c5c7048d26c63a78766935f178416b84ba935b05e40f482109357123427384aa93530a4c2fd8666934f19c430549a5802a0afc16083188dc31b8425549a38bd2182a145c28b00f926860be899993320a3c4cfc5cd042526760bc81e90415266e08c807c93330a3c105499782fa068a4cac35f06c20c6a35fc6bf0da51cc63b187309327155c32149918c86192c30d8928930317842ea849713020e9a4c7c3cf131b0e141cd498b8bf20f024b4c2f509b91c3e23b89690e1d26262ee855d0c85261e1fd80ab01d5261620f83df07392286450801493070de418d4981815600524bfc38d013d1cce3ac873292fb21b43c5801492f71a5c4484979908a144c42449778fee0504402497592be1c924b9c49d0bb525c63b787488e0701bc19186cd0eba1c0a4b7c20d0422048c068472b8e5a1caa4b6c47112d71d844b4c7630e4d259e1c483c28e9724b43a5496592be1d2239ec7590e79258e05f820e92c3107c238495f8ede1db24aec73d0eb21dca4adc4930a1613624acc45508e1255e0a7895583d600524a9c4410c9125461d9871d8ee610e63ac871c885310e42148336929f0f6c45b494d8d7e1b924a5c389077925264438947845a20e24a2c0ab071a0e924a1c4230c61250609f807c927f13d445e46d18ea216ea35cc06f0d721b4249ec42108e124ee02687bc927305440c749378262050c03e49358aa612da499c3850b7524c635e8714925f07240e2814d037124b63b187608d931dbc39c46b58a2a069404585aa80b70414081805b01da1b24359c0010d6a1aca370c6e112571d3c39a4929885610f419b4927843a2152139c293053a09ca492c7630e1d1c1600083230d661d5c38246df866a113235dc6bb0dbd248e308862e8d971b2c3ad86da9243143c48fc18103450cce1998014923b10bc22183369237246c1ea83e5116d246e47683d9117124661ea83e90f89245e46f83d511c1245616b83a09227088c116882e9223244448084ed1205244627b84e7120d088610b82210f61) (q (ReplayFast.packedGroup 6 0x29fc3b586ed0da61b940828aad00b226de0ad81be8d5f043c3c7862b072a11342248b01053208cc4a087b6821f043c09d86ae934708cc11887ac92af031c1df476d90e62af2357c10f046604dc3db43c58c4e06cc122410f878a0e543158233021e2b543be410f846208cc357858b078a09ac315839515ee2b1c580876d05722b54087813902561aa43d6895700f9258e149821292af17ec0be820d0ba625540b381c9037e291c0e884050cdd1abe1e28b010d5e08c44ab8039007a1e7c3d287811242068c34387a309c6268a4abc62b072a08cc118826b15ee2b1c3b682b915aa04e409586710f9a1eb403e869d02fa1b042f3895715ba146430587cb033a139c0b487c88edb18ac1ca8af702722b32357c3df14222bfa222c34506a2169a1e2c395160222441ef8687078a08cc11887b70fee1d8444a81810c56162c35788910d0e1e3c222889b0bce26f444981691499111657b844515851d862f484ed0c15111657b8aae878b224434383df0c560e5457b8ac71602105c44b89631136183c2f389b710d6095453f875f0ec208cc118876f0ec61edc3fb876d0e4e182c2718ad7078a09dc222888700a224844e78ae4888b1e3c27984fd112a224c2ff8ac0878b138c44d85e70c1e224434383950c56292c1e2888f06a2154c30080c7088a224c20384fd09ce0f1c44382f5112926de3c7862b072a2bdc58081e704ce08cc11887b70fee04cc50285c713a60a644fc4963912e224434383df0f1e18ac1ca8af7158e2c0411982310f6e1fdc4db89631242224c44a8aa113452c2e2a984be9613097c12a87da960f087442c4b05843a217a17fc46f05fe0ec2355c55302d212fa1e2c89b0d5619442b385a2877f0efc2e583c48853105c53f84291102097c581c60f0c611136192832d08992c065778ae1154509261a28380848709242e9824294cf179c5334aff87be0f8c3e34afd87be0f3c4764afb858e0d9c175831695f31024205824695ef0c94196844495eb17ac2f6885c95e715642d34af18c1e194a577c21d04661eca576c16703490ba615f82e890db0874409442990da10a43ed4aeb8ae2151c2d34ae988fa050c49b89d90af219aa573c0c107812b9644984e7112912e60b4849309712b8e1c2839892af0e54315895715aa1ef24abc5e70c16138c10e83950c5613cc27e895715aa1eca4abcae10f761df43e087cb0f9217fc0c089210926067426e801f12ae058c17b8a6b00292b861ca862b15a92b7e279860a93a7083c10680c313a52b7649081810bfe013c0258955159a083256dc04f009601f44aa8ad982fa083256bc41708a21014327846f088a159c1b383510b492b5609a814108912b4e01480ba95a313b428088bc959f101c20283bc94bf179c52f4acd85220a3c03e4acb843a08c43f94aab8ba2199249fc93f0a0a13cc404493f927e1fea298c5fb0cd619a41b285d30a6208340c08582936f17ec026804712aa19b4107820d017e26da336c2a3054a01f2335c66d0b8e19aa36fc32b0dbd258e1ef85fb0a2a1e3c4458aaf0f1e222c3438ac1112a17a430584f3110e0144555897102d600544ab896295930d941af85a88c0716bc30184a89543138c27384fd112a2a84443471189ee12a42d7860a897f12fc2e084b883ef1d943ac87110c1607dc2d88398958f0c9c1988444958b05fc2bf84d8889f124c26b4449889e0ca42244ac38bf6083410985d3018e030c334840508c92b0628581810926083410984dd12aa031c17b8a438096290a55fc49315292af63c5807c957711441e04ab982c22ade0d781be956b06bc0ac4ab38b7a17040bf857709b12ac602781a2955f0a94151813300f92ab60f2825503f12aae11981a500a21eda512c5bd0b822892554c60f0cee194a553c5eb154b1a1c30546f38eae1bca551c21d10a12a860c08a9f80a2068a54ec5010c152a6e1188832953302f41da4a9787aa26e254ac5f70aea135a549c3c90c152a462e385bd151f15543204a8d87860f141c784669517022400e80e300a92a261a98066950f1844542c4210c611c1e12d889a86471c1c1914a8388820e92540c38907de0e924cdc211041e074c4cd4a7594ea28343184a7f84aa26d21d5c5d509c10e8e1d185c3075529f62e3820c94f7014418c4a75883a0e62539c5b50731277e0b9821092670b2449949b1941a0e622cbc74b0b2d25be0bc896e8d970784365806e9253129c39ac9b10e69192e29e862e894b18644c88671094a23ac45788dd13be213449482d3118629cc32588f50bd629061ec860a9253186425288eb11ba186c4578929043a08cc4348a750fa118d64c886350c32237430d88af094a23ac49489df0f5217442e785bf05ba12f41d4884d14f629044164a7b81561b02366c6cd00dd29de1a185aa932318642df88af11ba277c25288eb14ee226c4c8882c94f312342634a758ba216fc1d08a75075126462b0899094ef1864116884c94eb1ea445780b3015600542e985c701b608440bc8231101d29ce30c84a511d622bc46e89df09fa29cc16e890494e7186445788dd13be173c2df84e30a0213f448689050aaa12d2538c181041929be1a784bc94db141c25b4a6b81960842533c5ed10d124ce24684a68ea312341c285f5073624cc386876f0ea1298e06383c281ff026c07f4a61814e107c1ee8a60931b0b244c64a618592) (ReplayFast.packedGroup 6 0x2400980110e99123e2b485ef0c9d106629d848f09510e1e1c3841907312cc616a850909692cbe4b28592965b186c2a486488ff300243fc4b0d91162c32572c00915c92cae175856709ad2ca62ad8549161d2c9e30b827913cd2c3e41e8b0e964b14a42c14b2390b2004c00480110ec52c8630b89e6963f185c37b4b1d89ae13740ea85849637193c38e83b08647106420d832293cf17c44f346f78bde15a4328406f80de1bdc1784b19891a132a574c00915d12c5e13684578aae191a229c45308ae1c0a1d5c3ab078d2c5640f882b0aaa2c060048b00962700443a94b11907a191c32285450aaa1874587c013002200243ad4b0d80260044004875c96030044009874495fb0bd426b85d507792bde00980110f052ba6009801112f92b9600980110ea9281e2288a068ff3004c3fc4ac5897612dc1a682e4954f17dc2bd84d6940b099c02f81be93c316fc2e883a4939f17044f041b1835e06c400943c583de0f1400849b391960fa43e04915922a232a4a7c8b307ca232a49cc78307b61d6248ac3d5119122be457894f0f7922be1ec83eb0f8922b61f483e50f7922ae2f084950bb522a60f781ed0661229e2f08914914b228c21481c5069e0ea2451c351069a0ea2450c0f10536090a44fc1e7053a22763128244910b17344d948538bc212f241bc28b00fa03c4121481983da092a26fc5bf0ba20e9a26dc4db0b92137a3fcc0110efd05c60e281bf0a8e154c009800902e11f7e34289bc8f77099c50240158f4a00523d0c79f0ff11e6e3d387de8f071df43dd47638f121d8a3aec78f0eb91d6e3c3875a8eff1e6c45047598f3a1d623abc7a30ead1d563bf87548ea71e843a9474f8f521d3a3a6c7810e991d163c187448e471e54391479986c2273a19bc799066d1bae3cb86ea858300fc160479383ae2a9a17dc03d12710be61b082fa85ef0d8417b42f386c20be215ec35905790bc61ac82f085df0d6417742bd857a0bca178c2bd05e10bbe15e82ee866f1e4c19b401380260cda004c009066d00460088336802b22ac00a47f9914a00523efc8ad00291eee3dd80148ec7214c00a475d910a00523adc83700291d6645180148eaf22a400a47558fbe00523a9c8a700291d3e45780148e9b1fe400a474590320052391c89d00291bae44f801486630cc400a42c185820052161c2c300290c9e1938014857f0afc00a42c5858a0052000c6eb00011b7637586dc8d8f1bac36346c58e461b1237bc7570ded1ac63ae86b08e5b1d743a246f18eba1bc236ac75b0da91bd63ad86f48dfb1d6437e46b78ec61ada390c72d0e411c0639687008e7f1d3c3a646ff8e9e1cfa367c74f0dfd16ee3aa85ba8d6f1d4c2dd406f8d9e01ba000c6b700012a9e32c85290b36161217fc3d305fd294e0048a52940b079c5024a1386ca284a4c0c2c5130128861ea8aa6943314645584a178bee2b1225cc50b097127ee1fd8a2093c7139c50c49cf8582285a168c1e713f50b3e0f389e282eb14544e74035806a05d215dc2bb05a1010e15d82ce806700cc02142f3806e0bca178c03705e10bbe01b82ee86df0d5c1b7437186ae0dc2559c50f156509261af82489477178451d4a3d8bbe28f2172c2bf05c9015e01c805680a700e40294055807201521bfc35f06fd0e061af838081a300ec06840d38076034a067c03b019d24e60e68938831b00f40c6458386ca160a0c5c03d0315063e01e818e922f2bf448b446786c6119a1c9c2c307250b8e15f82e285cf0afc173458186ca16022c2c3650b09161e1b28586893f0b1424f446986c611a2232c36308c90bee16082fa85ef0b0417b458986ca162217cc2c105f12a2e01c8a8a95c315a456ec48d09912b6e2d685b104e929ce539863095af01345664ad58bfa0bd426b4a7b85ea29ea358c6b100012b1e022819a8edf2a7445946ed89fe140c48146e98dda1ba2373c76f0dcd2b0e065820e957b01444434aaf95be221a550c3f5152613cc44346d18ede1b4249bc1af048906c63138244821f06c40ac405980b2043c40b46e5879e1d820fbc4510779043e57082330f5d0166580810f03ee016236fc3cf07c61f12226c601019a083a224c5d30cd107de3158395089a11245708aa103ee19c4339847d155e17ec33586690ba6085449b81d50419121e20484050cd110a61a88353038907de5708aa10c560e5422686df0892105c55e864d090e2c24214823304621dac3d5877d0f6a1eec3d686ed014e079437281f902b604c449b817d0336067427181f707c20f3c3de87c50c022b6a55ecae1157a268a243cae1154218ac1ca844904c2121a10ac03b007a1ea42fd8214957b2b84550862b072a112455e86c10d3e17ec23e85318a6219a40be8ac18ba60832243c48705712af65708aa10c560e5422684490d4e11f436085fb15d219a401d85d3041d2abe33986c0954318ac1ca844d0892050c5668a7f84661df2525c2310ff5291e4378a1187c22a724fcc6850ce624324aac2330f6d016602c81048da715e42d34059882e2c0408787dd04be029c36980590f1e22143158395089a112411987b7128204fc0be89d30426255406e816703351b4e2fd86011136223c30786730d5f0e141e78275936218c202cc10f0fba029c3158395089a112458084170d5e21ac13a823300b21eda082c2310fed016612f878f12820a8c0e7889b0ce6))) (q (ReplayFast.packedGroup 6 0x2f0e2f884550e32257c32b820113cd088611087b295c317bc5704b9783d62e5a5dec5ef17852e5e5668bbc84372e5c10d8850972f08ac5cb4bbd977a01f25e6c36506c619925e2c5290b112f0e2b4875f0d92123427284c8843720cc10d87b68dc70c941af83610dc60c4a5dec0c9041d2e5e110882e96e701440d24b1b809e069208ec11d01a11d361fd83a28c0b116c311866882a72e0c4d1814113462b2c06386050c122ef45cb8b83079219c440283df10020e245b9813514360f0417587d3101211443a6880f1786202c351880d0c1e108412f86310ebe257c329827702a6082a3a6c389018e0a4c58d8153841e054c2e281eb171a1d325e1c451101e15a45e187750dfe29e4266880702e6229c10584050522119a5e1c64f0caa185c13b87f503ce083a4ffc7670e7e1d7c4af84e50ad227fc236864e977b2e0c15789a30ff60f944bb4bb983d2061c1084b978c022b2a5c1c22d0fed134e26982f296371804108820b0bb2196c1e0421794e61fdc10b87f294e708a410c88508dc7008417446bb8dc61aec498876514e52b960f482c095af1f1c1178804955723fc47e867511f52a1605380a30f8529be2108b9694d7097c12c8898943b183c54249c183d629aa4cfc49302d6058c16084dc8fc71f8c572420b933e082a4b1c2ed0be20f4c22a8b830b6616dc58d487f8d4616a243ec1cf03a6056243dc36106c60d942fc8aab078d0d561aa8a6e83e3004c0f8478b8022002405b41f18022002419b81f11671180e583883c842708b443586030ce2084c43f8bc510f219f44c8868f10fa2204439878b043a08cc42787b50bf6287409e89c090ef02fc4c3486f818e18041f889668c072f0c116886b043a08cc42787b510de2f34301486f8bca17a42f585e710f621dc4408181018e258a301c22d10d62f0c5e28879043a213c11987b50c1621cc3c583e507be0f54437887515ae21da109cbc510f208cc3da8bcf08421a1c12f8bc3045a21ac109887d0a7a18cc3b287331442087443b884f0c022ef42f485e70c0621ec440815b05262ee2109cbc3045a21ac5e2887904661ed45e7821297430f943054213842621ec2f48bbd1741270609689c0977b1a1c439878b1442182c43b83e507be21bc43a8ad7977a04f4566421390e61e2c510821d046621dc42787b5018e18040c0892115ae084a5e7cbc309fa139c27b886f10f621f45e782330f692f3e028892117412f3627e84e709ee21bc43d887d179701444904bc987c2182a5e3c4fd0c152f16116886b046605043da4bbf8bee2efa5e1c2310fe928b62ff8a2c978315c44d44bbf8afe0a543334bbd80a20fec06380eb130e2674059897c9777045c0754bb98302084c106819b017e07a4023897c931708442ec898a8d6705743594bb78a0e2eca5dac2c9131d2ece2498bb18bba12d25d4c13917512ebe2b7849915a92eb62b7849909b12eae0ca8316975304ac03e4ba785260ae255fc507157d2e9617a8b72940317845004ba3846220c25d0c21d109d1cd639a8a14973f0d0c17240cf88ba0ef41df85d10722033c091866892eb194c4ba8470965f1bdc2b48b2e973b02c41d14b9b92be1bda5ccc6ff0e252da62288b688893045c08d84488b2f165c3194a75870a107453a4b9792da18c25cac021005a068239cc7390e4d0bfe39582ff072d2e4e316896b08dd29e627285ef0ad229e2570c4e515c12e1e18a82c7094d1126224820e951b0f0c1de81250126033a4efc3bf07862a342ec812708992546106821104ee02f44a886548c2b2e1c25a41e383c6277a309c6130c292e461c283b0971f0c1426386c90df51c0e1c483a08c2b1854381430b85d601041854b8d81660e9c01080ea971710ac1d24b8985b2288a5c3c02d05c9064e274848d03252e1630e842b0c891ce649283988e3f1ce426341938e361c7c39886cf0dfe12ac184819309952e0e26387410e7a1c843b983b10b6a2d924ffc68113fd2e06492871a88d3046c2344b6996d219925bfc16502da0cca5bec49309b92dee2ec83a4939314544e449b187f60e9a4a1c0a5084626c44a1493783da24da5bcc1ef01e6091a4ebc1e713ad2dde08b80ce96eb00ac17344df89be0d2c4f04a2d959a0834107818914592dce30080c712cd2dc60f481eb057d2bce1bb8af296df178416b84bb16db17042ea83a696d7193c4b2859096d3159c2634b6792561d9c3174b658be211543274b638c5e1d2c2c84b2b8be21c644af83b11656193a1e8c3d115c52d862b985a69287184412b894296bf15c4310866496bb17fc24d818709b12d6e1f588b493ef0a4c4fb4b598bce182a5abc49709792d5646c8013001200443cd47f9918e1fe257bc61d0c361f040048af696a7268c3d84b518bba153c3204b13969a2c4a58acb15169f155c2b08b4a969b153c2ad8b4b91aa004c004801100292c4e48188cf0aaa004c0048b12969321242a78844968f17ac32b4b459092155c4084b438c3618745874b4184da204259fc8110ac215345874b3d8bda20ba366c28505061b3257bc7c10c36187457b4b3b8d321a9447f497b92f6226a2cac35706ba165259cc2c3058a176a1b4c369083611ba19fc399067e0e6a59bc6a50d4623ea59acb3511361a5444b4b358d321a8c4864b338aba1774324456d86ba0d6c327427f8c2e09fc2b6865093fb27f425e453b8ffe) (q (ReplayFast.packedGroup 6 0x183419c8a051556076c56b884283b7076c4078c090f59076e0df815b038a14e44b7877b0f921f443e187b909f610743a5862d0ebe1d944af8733083230b40ed85af0c9d25be117896f10992aae424880b045e1f32502ca05121a18ac3458aaa94e717c4420421f94e6087a346c68d0cea226a0fbc6c912be29e424782eb03ed229631386250b0913ae133800d000e077c0d7805f09d51aee40c87f689d72ae40e286bb1096041e118880c80cb017c0838ab509d622940328819050e0894417421f905e087c4194bfd9096087443348a5835e041c13389370ba216fc006800703be06c455a8065114a02c459687b080cb017c0838ab5046213aa02fc00d000e077c133806500be06c255ac17b156913ae0f687f104ce06bc08381bf029608b43fb8acb0bfe2ff2083c26709d624dc006800703be06c40d78243020e309a617c20d029606fa616c1c5037e14e40ad84a8984f17442df82671149308e348876089d7017c6118c2704ce003400381df035e06f40e281bf02e214e40ad84eb050e30a66148c2b844a08c44174c298fe208743f94c238bbe308a613c05f04ce2ae2612c819165f2e0c3f844eb84ee13ac14e8a59903227e63fb887d84461fca40cc23515351eee10e886289d713940e384eb13f208a63dd88490452225a3ddc1dd108e08a444a41dd83ba226c114884c89d708d444c41dd8c1e1bdc597877103ba1cc45e88892838f1fc4403880d1016203c40484eb0fed06f60b281bd038d13c60b2855f14b10aae30789e6837b152c278405f835e003400381df04ce07b4032805f00260a2c150849d1032189c08f87bb055621f40eb81bd0a6d308e006800703be099c30f84410c921aee2b0854d002505c60e2855902e113c62af801289d7096c35d44e589ca13ac48084f1120513ae27584fb120d1396403880b09ca2022502c677155520de40c8012830b052c0a88185140a20da4f5c2d9016a0e9a454c64306a21912229c42b087a2c8a0efc26701ea18a445489ea83b7077c0ed8452913b0a3444e4c218512090a60fc5d316992f4e09a8bd2983b16a41a385a29837139c3054c0587be182a5ffc5450c8d2fa627f860a836f0a240db824497cb06dc12148198c4e20625f0c543096d2f4e5f987b2978706ac0df4ae787222b9a55ac1ed0936058455a4b558ab2151c5aa4bb78bbe10ac32049ff8bde27fa50dc601143511262fd844892db0d841b284da8c63107433b860f0c620f2c22a896c92a317c44a8474b8d161d2a1dcc5f7077127fe34089fe808317d40204baf87962f0a229c35b08a52e5e2ee8c0494eb002c5cb4a53879629d241bc263106d06c60f681b093372fac4cd4a439486294a50dc3f514351aee33a86ba933f142c4cf4b998bc22f92543c257150d1126152844893fb17744fe4a278bc2289a499c4e912651b8e3718994969f145c5f04b4d8d3a2f4a5a3c5fb17d1298e3008a6294db124c53649c98bba2722598c49316612c9e3418b2696770f3c5a349c18c022702110c60104412cb611c8bfe962f14345d74b018a9e2eda574c5dd16592a9e2a68b4e92f715245a64931967625ea439c6a3162d1e6624c8aa68e6f207c580470190e62ba2269c03d09a50ed601f879885f300fc17c42f3807e0bca0c6c15103190e6e246838505da0f3416484cb17320e6a020c3cd05da0e1424684e9059212ac39787370e321c0449883b506120e6c05e8041014203aa60cc5bd0b922b12069cbbb01a5015e0448056982f06cc1254c1585ae0e9a609c54d0c8518ce345863285970b2c0af84aa982320e42778840981f17242de84b6981308cc4b74c03830217fc5be4bd78aba0722563c28703ce0832527c167158d0476300811c92d317fc4b4496f84722ffc5f982371066300c4b7496983021444608896892df20e41f4868101aa3024422896f181d290e28b8a4292df1e1c0c085ff149e25bc28b883d17c22f5c0f5875a9823175c2e481810a222f5a607c761108d30364dc88449817145c25a4c098bce1a044de4a2785ae145c5134c078d021d82602c2e1097a27f424a842b087a0022601c5010bce0fa4600c6810c152df62858b7c97ff08cc3f8401f932e05f45ff801f03390bde01f82f697ff01d402a8996889b2b34226807c97fb0a1c1064bfb83ce05f414c820c97f308345fbc5d907792fd613682b8808b01140d24bf38466089c41744ef89de15a43408962963313a458c496f801e25ba5f8c2e7075108861c880cb078d048e10881230419086e10d82210f6d2fbe2d185a9068e02341bf4a958042066a4b5c1eb01a10f9e1f3836b0d1625aa1dcca950aea0bdc1dc86648e3f1c7c2c84be594720b845f28495087e10b40044bed874e0e941a582e697d700ec01e821092d7108423b896b0c652fa60be82a304192d9e29e8b6717a12f9e0ce801f034525be0f4896e94b707a452d4be5947202d42ea83a88b7316e413a411d813604725ebcbd7041a068c0278acc97c7079c143820d02fa2ea23a5c53d083a164c3a5862c97c3012c5efc16b03491ce620f873896430f2c20e84550c1e1d9439487730c5a11bc2c68b648e6b09f459046bb8a7a1cd45e845b98b721aea5eec1e903d61d7235dc6bb03f12f6e0ec8ba897b3105c4ba4bd7807200f40d14bd5850e0ae25e9c2950af2199a5e8c53d091a139425447398e7211c25e7c41708e1) (ReplayFast.packedGroup 6 0x8a41b0835f0a2e13aa1d5c6850c1507d60fa883c865f179c120c68509ee30120fac241065e23241c28325037a0774342888b04661f040a088cb164210743188a0b03ea0e62197c5e703ba1a14114821d046621643e086010e02031c19783f307ea176429082108483231c41e8b0710fa232412088cf0bce077434286010756113c2f14241907a077443e88c90bce087442c83ab04821f7a43ec5e7064a21f445088d0913f08a4285896d06c20d7c44f48a183ba1a14114836106be182c4dc84e30a02233c4b688b3113f0b5c5d58a3a90fb0c940ee87ff8d0a1d82192c3ad037a0c94445444f83ba0d841b284e309da113c468421f843e1ffc0c0896c90f70bb41d84837852619ba40fc70111911ee61e789b8842f0d841b18365042d1d2e1ea860a865f0d841b1832e823b083408e820a8e030d841b1895683bf24542fc81de8ddb0e3416146e3859214f41cb8a0d0c591a360a8818a83bf232c1b083630d19077646a81df03ba0d7c1b285a48d1b0f2448a83df1296231a2cfc0bf042113963008714848309044d943ab86c20d8c1f6867883bf06f40ee88d506be0d9444581df0ffe143c28c88d10b4e17a433886a707550cbe06383c68047059c01181c8865b0d841b285cf0b8e1382180c3f11295077e0ef888a853316f432141df89c62354112823910b21f040ef86710d3a1a9c46e85e70c1609061b08363079209020efc1dd11aa0d7c1b285a683bb077c0ee829884330d841b183650bca179c2f485ed0bd623744688859119219ac272887b0b9e081427041dd865a0cbc58a88d50432167c0ef88d906020772067c8c90bf2033a180c4e30dc6106446e85e70602178e1b088cb180a231c305891510de26ca20cc36306ca1a32180c239060108660ef88d506c20d8c20c88cf09fe178c3768ac90d3a1a9c46e88cb0bce3014463821911a207742ff860b0792252c48a4219919e13fc1b085e9044a08e442c87c10c16086443789148ddb0d7c1b286710b51178e14c81de883323542a9881e864b0f6c48a830182821f02120c9571229077e46a881f065a2a9c5aa87ff03be180c2a988cf0a7209042cf83010ce2106446884e70bd2068c41e825b0466222c3e0860b0d4e01444a74301883223440ce867102b6278c41e8733045a1d944458a150d3a2372120c41911a2139c2f4836106be0d8c1b285a90dc61bb428c88b3048218bc3b2873313c6182c0ad83c907b20fac0cd88c90f8203741df4241907a0934196832f064a095412d82410e01077e46a881f0aa6233c1968aa716aa1ffc29c835f06ca05cc27d85e30b52138c287851911a222cc41e8b070dc61bb4116823311161f0418081df0c590c06246875f0eca1b243998b19094e0c0430546ed8c1a183c27288dc8dc70d8c1b286890ce6222c46e868d852619aa33cc6011295178e41e88d50b3e19c43ff84fb103e154c467821d10b2060446884e70c1608b42f186a7111513ee2f485ed09f5178e1e485211366159602889948a430eac10e84fb91a2060442c44eb85ae0c4a272c5fb17991066287896c875722cc4a78ade872706f44454299846a222a120cbd5111508a63ff821f846220f210cc8c707920f8437188b2842f17f41d541df865a0cbc1928141026a232c21087e283bb089442c41bd845a20f20c2c6990cd502e60b181610ac901960eb858680bf017c0328185156a27e405c805e83631bb4405405f84ce06bc02f81b1042e071c0de8277126e171c0f68c2e838f15640e241bd84ce017c0d782171572227c0d8832b09d6003400381df037a160410c82670a42071c29c81c4838f139431581c703ba08a210cc28704310776272862b038e1a340ee86791219077644a81dd112d085e0d8832b04ce00340d7805f03da085c44e81c50ab2160420c8219835e099c02f800d037e052c5ed4217836213ac133800d000e077c0d7805f037a087c0d78ab9038a1fdc2ac82168363099c0d7805f038a099c02f81af001a001c0ef8ab9036209dc27581bd03da0a6410c8241100e1fdc44e8185037e203c404815b0c1e19d41c98bd08483099c02f81af001a001c0ef80131572151c14c821909f6148412044fb84ce003400381df035e017c0de84e509f60614449452184ce26da120c219053214e4133800d000e077c0d8827709d606bc02f81bd0a4220cc120889503ba227c10f41dd8d1a0772290c00d000e077c13381b1083304e4145439397361cba10cc299001a001c0ef80130a8e099c02f8ab90362225c405828710ca08644244299801a001c0ef80130a8e099c02f81af157206f42758235042e019443e4217855e18ac0d78ab702b61fc40e3889f042d09060328185156a085a0b8c059111902e611880b88217096c31840b9830a2ad440c87f080cb07b40d781870bfe099c44f8ab5001a001c0ef805f037a07140b880650a42042c5ae406584ce003400381df035e07b424d8187156a017c0b881c50bfe227c275862b00ca06f42f180b905ea1384085ca13114a075c10640b9821607b40d7849b0bfe099c450806500be003400381df001e0e4c2ed84190532090403e8111026602e2085c1af001a001c0ef82670852042c41b44198bfe061c1064339843a21920edc21d10b50616133800d000e077c0d78ab500be05c40de8065030a07b444e84eb0c5604ec09a8ba90512076449b81b10ace)))) (q (q (ReplayFast.packedGroup 6 0xe4c5cd8be3018e0a4c5ae880d0d0e20121c9cab5145e299c2f382330b5a17945d5818107260a4c105820d018e27e43e085d70ba61f1c3e787c90f7a309c4678b990f9a14f41b58b630ace2d6a1c9cbab03022ad451785e517a2031c4e082110b8a17640f48957143628b4116889111321d744498887111a011c1c98921112d2f461198bbf845a1eda5d5cab50462299c11987ad018e08b43fb829310b22dd2184c309010200ca55ac23114ce17ac11985e50f8a200c5e8829316ba2164061813d156928be2f68bab14ce08cc3d987890c3208b44288699177e2c823ccc3f505ea01442888a7b0f320c6c1a18b2308c628ba5f1c2310bd617945f180c7185e06045ae8211138207a461686930d1e225c2878a34985f1fdc349880497c7223c34988ec9757299c30c8bab17c61a641498bbf10b22c825f1cbab14ce17945e880c717c62e0c0c089c1042207a4116875d000615945278816985b060453387a1000615945278824984f138c40f8968945b031c1f8886f171a0b024abc5c50bae06045168956970708c45c14be397562f44063823116ba2e0a5edc0a70e712f462f58bcd845a223a5d5ca67046608b45d4c7b70d320a4c5fa87ae973b10f45644b9b8f8e1a1c3e74b998526093412a825f0f6a1eac3d7862503ce0b4410a8602931309b44c44b9784da1eba564c00900262b225bcc08b0b492b5e2a78ad6944717845114a678bd6179c11985e514ce1f4447a80c70462203c0c089c1042207a43a780470336059c4164b75964206244cc4b5d8302082a511c2e114452d6e27083bb0cdd2d56170816d10a52c8609e812d00f92c7643088550726216a58ac0c713ad2c1e28785a295cb188c231866495af141c2d14acd818203aa4e5c5dd02d2272a4f4c3f113d12b260088782957304cc03e4753801200440098752956f09a4321465f8ba61744107865f07812ad60c08a4300fa175c555c57f07692a9e2208b9c94eb157425e4a6b830e1372521cbeb0aca13ea4e6c1791399051e03a81468deb22ac46c439387ba0e4a377c6ef07960f7445b46ef91be0f4c45a42f185e21bd43774a35830212a41084a2d8a16290a509c04701d600a40cd4a0d8c3a23624e8c9d10f6d281612f87d893f306044e0832c93cb06041498ac10cd1277e1f18b5a876b13841da84d893b3143c2ba84da936f26dc4e9c259049e1f6a4e2c699174d26de43582530fb91c5638a803d158d26ce2a484bc933717a42f588ee932b1e241268255132a213c409816700c606fc0d58602932b093412a884f102618941468ab516f21d8a254c5d7030213745f38936833f16bc2c884a90ace056c26d830b033d25be28584931472255c2ed496d887a24524b4c969120613f445f49698a0213dc45d4957830224dc5be494f82fa01f24a0c8d9097524de0f58ae4926b002400880130eb12456008800900261e82487c50509fe22ea46ec00902dd236617082dd11ab0cdc468c01100260afa467c69d0aea26a2465c011002600243ab44bf85ba157c25f48c983ce2792463c093016d22ce16c83a2914b004c39148a185ba0ea244fc5050a0622fa445c55506e6168243ec03b007e0f0a42cc03b007a082a41ec49302d212ea41bc53916c5207e2ba84d88fd710f458647e38baa0e7c25e421982d2124c49a40cf8712086202fc0cf00bd1f0606789688f17033c5cb476f819e1e2a0f8c0cf03e11c560678be28e0f033c53a444d819e1132380c0cf173119b606789de8c07033c5d445e3819e28b2004c0cf001100460678010878b033c1e24013819e004a2d8c0cf15991596067866c8543033c1504521819e276227dc0cf13a513ae067899a889f033c4a0428b819e0a2a03ec0cf00f91066249855314010e4e2d885ad083a1b8a12dca6b0fd6096c3ee43658e0e243a196c50b06590d8e1d0802b07490d861d083a5138a2dd21afc92b094d0cb64cf819c864b124c5748b1c8453022c0d1421f856e083a10cc3ef114d085e16d82be83eb0b5c1d141df888210ac21e87e283bb02f40c2c1e70421033e0c280cf11b208642f3821711ba1f0434c8237111506160ee8185118e07d4465868f07be182c3b0850111a222cc0ef860283eb08a40ee81f509c613b428088d11166077c42c82270f820ff42b241f5830a231c0ee81f50f820f8c30586710cf61a4411388dd1116106442c41f5830a231c0ee81f511660f8430586710cf61a4446e888b0832180a0fac185118e07741fe814111161a44111860b10b20f3c40f4185819e23640fa81850d4a0e4a0fac1dd11961a3c19289b303ea087c45941f5864a26cc0ee88cb0d1e07d2192c361064a23244378602864b0c940ee88cb0d1e0f544dc88cf089e1dba192c1dd11961a3c1e483250f820fec3b74325846620f20fac1f50c15061606788d90bbe07741af8363086612241e483f71166087c33d869111ba26444458a350309087e54e81dc83eb077427684f711a2227c46741df8452144410f41bd8c02079c38a4185819e23641b183650309033e06781f511ba06f4445822906c60d942f284fb0bd217b44688859065a20da067c0cf03ea23740ee86850ec2182c46884f70bee13ac46740cf83ea23740de888b06c20f240ef869f0282106419280ce89d708a41b0836509d5085e11484fb0bd217ac2f688d111922164063821689d7124c28584d6889f) (q (ReplayFast.packedGroup 6 0x273601c80ea842f055430082f9184a038461d80510e0a08b43c388450a2e0c644e68216987703840aa85cb1506180461d4a8381622a0a0aac68302aa30fc11688471082139c3a54c398a3230e2622c971134930fe6128c3f00a2055434180c7135a051c1168847107e310e2738c0498831a0c1168847122e306a61fc68302aa0384179866d045a211c48d8c1a8d5b306c4234155984a278407086ad187e055417c87010637014428b89cd06360c6416d89a516e202fc04684ea82ab038461880990e01051e0638389130e28b204cc051018e31040a38099169e261c0aa4c41818e083c5a78b988133145c02880c703ce187c275808d169e069418e80bb095a02642ed4c3f81c20bcc3368aa792362df2356cc2513c203843568aa70e0130f60638c310cda26b405782c0954f01443828517139a2d3c4d249e1807600f403b807910b206141544705817e02a407546ad8d5a1c0611688448d5b038461282f30cda1c1438086ad187602c42208aa7074a27841c586410a922362380c2f30cda30ec05884410e020e944f089cf0bb20e344e48beb02c62ce261dc6ef16f91c160708c2505e619b428a822d0e0a211a4b0c3cb12c12aee55d848e984f02c46134c3986f60c6a336c0c70cd91fae21587ea834f069c0ac4c318c02031c3368c2f01d630c417941558c3e177c0f38601018e0e240c28beb1672055460a4c3785ae144c1894c3587aa208a619ca0704e930c60248936985f180406380eb011213aa616c25b1439309e2ef844104e227843244c158c3e177c2ed4bdb8bc230525ccc5d9126e298a070c0e1109a038452e4ae38d262b7a382cc111091051e08c814705510946128824f0fad02460488704955f13bc00a4aa18006011c5f7816714d705f40cd40e181c2251e5358890887f1cac4b042b18c1e2b8a103caa9056218c2070c2070cfa038444a8c25079210fc4a3867d07920e541ff80510c161d842738897112605d440b4947911a0fec557465580a2182c27189970f1e2fba21fc67d01c22a8444a4207840e2e641fd83b1845a20fa103c0e117220ec43418c250792251c1fa8051087e081c05f8bda887f2d6c5cd822d1096097431842078caa309402883c9040e10fa5f7c1291571251e1e4894687630ec405f8c251732014434180e107922f8e5c88bdb8c16138c273822d108a13164e68b4f0eb50ec61d88b9907ea03841e484c50e4f2d6c1c2845517221a0c11685bd0b921f5c20f84710e4e24941cb860b0ec20b1c27184e7108a2d2425a4bb9983621125d5c761109113161d88c25173201441e48207826604a44a782071756068a1d8cb9907ea1a0c07083c9098a079c32a8b5b172211541c28b9b045a107c238883104f20ec232acc2500a21a0c1e481330252253c4fa865497571a0c4fa494f90b2253c10546558406068a262c3f5079210fc5ad8b910d06083c13b8455070a0ec4238841f17350ec6392871912be0ec432a84c50c152e6e11687d6973303841e48b7d9722251e5be8946972308b44234b7d8d062b7a5b1c67d0c15064e1648192956f187c55b418d83ce091410681cd03192d6e1168840964f15545874b1d8aba2d5a57ac1d707692b8e12e8a6e94e7115459d4a2f883e029c57141dd911e11540c085ff0e32257c4f285b50c2e0ecc0ee886a81c328bc448889b0cfa20cc61281810bfe0f2457a888f01c221ac0f2861713ca1dc43bb87210c16138c55a83fb111a0e144ea86b705d6122c26e40e1945e224444d8c250cfa2bd444781810bfe0f240c280bf01c2248444b8a730a2206744cf89b911252bd60c080c7138220543ae80470336059c40b4ab5910e0bdc27e8b7d112529ce448867d07922a744434a2f945e29ae116884294cf210417b8b7d181928be3498c25030217fc1e4822d14d6299c5178a6b8d2617fc1e480c713ea28d2533c3fb10720bdc5be8bc7108928be0c083ff142f014428881a2940b115438c895f16762c9c05e81851061279622a81810bfe279c32782770ace08342eb83b493ab11545c8406f86b201ba3ccc34b0f31265611682350fe1262e116875a902b17fc5dc47f3902a20423cccb010a9e0b940168a6c8e2306042ff850f09ba175c10880e112411bf622a85ae8c5f200c318880085ff0e143b88777124a1c8417f443f81be10fa2d7c38517b510fe09984ea885b10b421f8b0e89a3126c535436b833e29cc426419f833e266c2f485ed10c608cc3e580c714be0dac149885909a216b64d08b2089a317a40cf84cf846220221c9c0c707e221bc1798051130e03ac059893713aa1d5a1b5c5e9033e0c2e1168894833f17b4119819f06161ecc0a085ed13f20c2e0cf8a670bca2eac0c08ab508ba0c2c06383f313150c2e2f28a67033e2eac55a845d17a21a7c4f2419f8462299c2f682330bca0e4c57a87b30fe61e645ad819f10ca1a742ba850f17dd067e2f683930bca299c57a82330f6608c43f9879910aa285c43084fd16b6217c1f28a2f10ce1a1c2d785ad163a14f41b583f1071226543178b630eca1d9c2b386fd0e661cfc2538711058e056c0cf830b09a2133c5b6819b01b20f0a185ca0509c20c2c0cd4a058f1228120cfc789033e28160bf8b20932b26545024a178bda299c1c982330f6608c43f98b5b0f12142c2498a1716412d6e2f6839313f308b44284393945e08c45338233156a) (ReplayFast.packedGroup 6 0x19dc50e45cd8be22752254c5cd0951197e2fd865e93870fd453d43938c020e4a1cdc5f5073503260f580c892db09c44b6487b84d2270a037c5f510f500de01b806e95fb0fec5c44af5809e30e2574c3ef1749255e2e689568fc7170c3f142198a0e086241ec50b107910662838418855719dc15544f1892e13c2214c601085124162358904856310cc158479b8bba1e6a572c5f915c923262fd88c889a317fc2684ab983222b2a103c34f040d1a360e6868c9533211442389cb8926272a541c5030f5929c601d80cd00f929463008a5094df157c2a58b0e931b155c55b41e3870a263438682ed0e322a640f14a178ab61cda452c011001222924b2c561164516562b689650b29260e11b830692d316a42d585450b1103be28c895102fa0672064c0c901de027a4a8c519163601f2183c67f060d244e07e809e8da310dc320444f8bfa2bf2183c913140a2654116844f03020c1c50b8838860f060411683070da2031c4e0881514261d6a368c2fd045a0bdc6018a2510890c1e17e830707e60bdc601871112d22f22227c22d132a28141838847089e18045ad82f9079e1b4441c83fd00a2260c5d5444f845a1e1c4ca8a05060e1b4441c83fd12a2031c09f844f09d605f4533ca1317312546028830707fa08b43c38b5b05f20f3c18d898312a11b461168a07108d078e364848d1632078c3684a2589fa2f224c1c519130521ee1c283cd10f5281e1f08ade873713a41cd4a05845a1ec24fcc385079e0e624f7c5ff14e1279611a87ac93c308dc3e74027804e0b92183c64d055e0c1a222c5530b5510a61c880cb07810c362148353088a07444974307846e278215ec307061a13cc15e49e18132273c3d8470b8ac22c32363c6c70e15273e116809912a91e665a887991601270e2a681b303810b36166839c81eb03d456449b3892a12da4b6c44312c31584324490587d22bfc3e14827816626023cdc49513651c762ef838b17151c162158b288d071ab442843b5876a1a0c356c21d10651a0e11183b481331a0c419822301311a0e10e80988cdb059c0b087628caf05a4607409981320ed64fc882e876702ac1da424b848a0ecc12546558e6e2ba441345af8856236222bc3e50ff510fe3868396885b09c422b43b3823e03ea1afc5cd17ed0ac6215896c840f009c17341dd8e2616cc1af4155859226aa091cbed005a0e9a085c3e515bd0106020890481330264426809914b903862ee8b1c8133251c61280e10132042c41988990cfa048c2ff8181087e223c1ea81dd0ebe288455a80510d5a30b43ee41239132183c33e8833184a038444a81230fba096c50e84210ebe1da44af872b02aa0be4447845507aa18c4510848f08de2b7c44684e7112e0d9c4438c371125055630080c7186219b405082f30caa22341ef8275140e11c2091c895184a03840918155111d048e3008c3a8217026461280e1024617fc4f0843f0562042c2ff80b10b5e02f44b081810bfe1a0c5ad84550c1608b4271884b0c1e27943bb872107660edc1c182eb144a13741d284990859042e48b8b5b08aa042c05e822d107e212c32b871d040d042e0c085ff102a084450981eb0efe1d6c085879a824702640918705056325845ad8455045a1a0c3eb82b110951c1604c81230e0a25861ea8b5a8e0b30944b08683184a03843828be316f925860288b7c92a3244430545af816203ac099804709d617142ec8b71074d048e61280e10c02031c618866d187626b405082f300a2051c091825d87be0ec20a3c98701660b02091c683045a20fc3eb884b083a09743078c3314dd026661280e1024620cc33e80990bfe060421f888f08aa0f543058ab500a21ab43ee85af111a195405f81468d5b1c140a3c279124227ba04cc8330cfa3094070889501320be4447845507aa2b7c443805102aa1f742d7888d154e051a2d7c3d50b5d195602889ad01d6261c1dac0b30eb9055633e83d515be195444341479836224a04cc89501c21804618866d18760bcc04c85df0bba055204cc601018e038402889ad0132051c0aac89318862232091c155076a048c2ef86ac82470ed4091815484f306042ff850b133e270a091c0e1184a17fc4f0843f0d061ab45ad845507aa08b409185d903d607a40f3875b10620d8c30b827917b1048e0c085ff0422048c10680bf12a2011c026875b00fa126c57a49518bfe060410880bf07aa24844248a670a22270c4cf8c0c8d5b038461285ff087e06043418b5b08aa08b441f87d7140a1c944b043b581c230940aa85ff13c210fc35685ff13c210fc0c085c10b8a0ed2356c1810bfe1ab405884411506273c2ec83b5876a048c10681d715711ab63418917045a210441f8455070a182c3568845137213f44248bcb10711ab60c085ff12ae256c2b38950887f06042ff80c70cda27044d68a13058105560aa85dd0bbe170c2de85c50d060384356870118822e44273848d018e19b41e0821105d611440b9822d099620fc3eb874107be10fa356c1550bbe16f43418c2501c230ec48b86ad0bba1c0261dcc31015230f210bc0511875055610b868302aa0f543564c3b8a3227ec622415582aa18045ad472780a22a9a10bc1550c020be461280e1042e1c9c0288701154f0b5c28b83188e4f18045534217842e055430089170e4e0ec210bc1550b96038454182170c023102356c22d0d59))) (q (q (ReplayFast.packedGroup 6 0x1e1c3c4803f001a21bc1c9c23312b101c63c4807700e201e43b6800d0006002c1c982870eba1d5e00680030016262a2d6c9830efd0e4e42c878886170034001800b07e20fd43bf8a110f2901665c8889500b223e40a08c76841309944684059908e31a442387bb061631744838847033e1a3c116823110120824484805911ca0e4c17c88ef07aa16b43938c7e8b5b0f5462e89070d1e2402104c8470462202411688950f46304c45e805118ca23bc62785bd0b9617ec48584550b5a02f410480bf0fce239457e875713da20a2627c7a3108e08b444a823110123194185846b189e242c14986990b0e121c0968464989f1e8c423822d112a08c44048c13117a319447783d505f23174483868f08aa16b405e87e711ca1c9c48047e7908e2cec38d8925145e313c3f345ad8f46211c1168895046216b44044c65818e16b2609c84718ba241c568c68f033e29161f28a9c8b0f17ec30c82930d3219a2125c26d0c3e0b445904065866a092c2eb853700ca161c121807b148929d60b684bc90c70a1c0f382448f9709b4609474d883a26d2185cc7506160f241f483d507be1f2c47788e518da1714423821d185e218a185cc5d0616244464044cf84e2254a185cc7518ba241c423819f099e2394185890904661f2c63282d70e9922860b48a748617211c1858c75099e23944508ad0978b2c8406f89a08e4f0fec3934ad19052232e1368b32914317842e888a11195133e4148847099e211c1ef8c5d120e1a3c0cf89f502d2211c62e89070d1e067c5e287cb16e622f45688bc898eb31e463a88e49903241c347884718fb067c3054c75908e317448383df043a218c1188809045a225411987cb0d1e067c30584e318ea2b4263cc84718ba241c0cf87a30d1e2f143e580ab01661d5c118821d1012218c1c988ef07aa31e40b18c7d18ff2b443054c7d87f6209a63dc699135131e648389019372240262ec847099e211c3dd8c5d18ef1f2c5e2c233108d1b461bd80750a3216a45e286d098e719f45d04c5d972222543d18c1f121631cc3d18b91112a014428c8c5c983f17ec09e8b21183e290a639cc73117a13f41f28847033e2d8a5eac26517a931ce5c8889518e6240263ac7a300a23172639c8470f460874118823310c620243e5851518e229943ab8bdf808e2f7a532c17914c931c605f85ac98df180c13381ab02120712636c38907e20e92635c4410a9e1a8c137864692a7177c4a94c6984661f2a633c695137d319645e8ad118c70f9455248cb8c3a186c46543d794160f5a630c4e3135e24fa627c13506152d5e2f083a116ae1e6c1c58c4e98bf150c2a8800898bb265c59042bb8d46190a00cc0190575316e286856f0b450686028851103411af624986bc828f01441f88601018e21bc4d6814701d501160b5804498b3143c25489ee98af0e4406083c291a30ae409e828a85570aac12f8771125a2752169c2d905a6234262ac8270a2e1c9c51c81630581314e42582570fad31460cf85eb1081313e2ad8c4c8e171c2c40b4c4d866e004c0048011057e0b0c1d04c4b8abe152c58649298cce073c29b470b8a9a1c2a1ebc72907ad1b8637081f88e1324a431646f38de61c22376c37b0b51194e2498a3b114e28e40b186ec850311541db4113850208fc0898652984317741e483e117161f0a5cec42b1739099e133860303563082624c60b188f067c3d843af8e5e257c364867b14f2123c1d7860a92ab20cc0148a9b0fee25540558c470eb9207e2fb881e988f058440b4c1782d2205a04ac095012e305a5fcc6c912be2b8453c86f7091e05cc175827708a22fe2222c51508892b062fd8ac10ccd287e2fd850f143d034e06980ea939b00ec4e64aab82fe2aaa622c5e91835310e08b80d0988331043fb82390f6d310611b89e4895b12b42ed4c3f827e2c8404c4c3d8cf60f8c4de4c3b8aa216aa4d9c54b136530e62e9866e87cf0f9c41c4ac383d62b0a5f6c51902d20b5c58543e78a7a0f9a58cc8d917d927660c089d894cb058c0ce46b382be1aca4bdc38f08c60f02481cb1910951b461bd8a64811302240d1441b8aaa1b42166c41b0599160e4bd8b130a8a240a153c119054d14ce027831683a314cc0e8858296730cdc0088b388207107c0814c33976a2e040374c318bf6296a616c56d0c1e235a60bc627182d009e1a780268c2b185425b4a4189fa290260ac84705ea21024acc00b00061e0a183c3b10bce0c1a1ebc3d712b130363008c1491ab0d8c1d082d311a9192e307864a9717174430d861d17152fde30d82b097db154425a4be38c52176a5f0c3a507420d8c05682be96df12545f04207840e0b9c1a681c2904f0b5c28b89af104e2dba5e5c51912e122ce05988b297570b8405983a294db124c2838a6d096a13445d2c02d057d2e2e46c83a0971302b405a87828a6b01440238bec893f13cc27388ba82af14d40ab849e967300240098b389307179c4c14b198bba211254cca991021272e28589ca9533138c27684f715312c561ec8b1892df17844b74a358bfe28d253dc5ff14f528be1e58a2e8b9b0f2c2e64a438bf6290a4e1c511138503860b280e089e3180458a43d38bc213c21a3c345068e191a17fc3d305fd085e1fd821686c3177c1b04b7d8d0e301258ec67b0ec12c662fa8ade92df17fc4b74a2d871228b253dc50b146928760018bee93ab) (ReplayFast.packedGroup 6 0xa3c44a496f902a01342d84917923e245a4adc231100a256c4b4c2330f8d256e47e822d11222cdc338896912b525b6061820a92d31d8448b821d123e217a4adc95b160a07a40f581810f42011c0cd81671049256e448819f043a217c28f83930302013410885ff018e126424988ed11ee290445c4959830206824abc26d1049254e12981f892a3097c4ea493f87f600ea49cc1350239248621e842b1695082611988488007000c104491f80063192125c003049524460018bc49217000c60f4909800631c2483c00318dd24060018c3e80b3000c02c42678006099a169c00305a523e60018bee91df000c5d248e580063152468c00311a1233e0018be0904f000c41348bd800625423d2c0030f4903be00180ee8637000c18d42178006085a44ac00316411d5e00187568773000c1dc444d80061132301c0030c0521f60018b7090b3000c5bf451f8006147a15fc003057d0b1600182c48663000c198484780062692199c00306650b0e00182c2864f000c19345b1800616c22b2c0030ac90a8600182a08a43000c29044fb800613ea145c003051520f6001898080fb000c03e4709843a2122345c2330f9916de4288bd30fb116b61f783bc8133000c11b8783055e0c9c19883330c9a179c04c85ad0bbe11ac1fc82b1189914ce28c837b0a6516d626b839303020bca27cc579052a19aa01cc41d0d1613e4164853d007216d42db870889831a14508406589820192368c4c10da1194e2608c6082af13040ab41d18982074202cc65300b120a662d8058903f2aac02c46bd8d7a01620d0c1a100b1205662c80589013287c02c47e7903e01623e0c4c116491eee4ec80588f5328c402c47a7898225a2227c44f00b11e9653680588f4727bc02c479f980601623cec9cb00b11e663cc80588e231c4402c4797956a01620c6c4c1031909e613c80588f2b2ba402c4793902a01623c8c4c113351e3e4ad80588f13255c02c478795ae0162254c4a900b11e0658380588433086402c477d8982297a3b6cb5d00b11d5e5ba80588eab25bc02c474d919e0162374c83d00b1134626880588dc7270c02c4605946a01622ffc91f00b117f653d8058864b0c9402c441988320162196c32d00b117de3e080588bc7286c02c4589933e01621dcc3b900b1160656a80588aff2ecc02c457b962e01622bbcbad00b115d658080588adf2afc02c45279656016228fc5e300b1147659880588a372acc02c4511898224fa25cc4b900b1143e51d80588a1b293402c450b937601620c4c18900b105fe0bf805889ab135402c417b82f601620c3c18700b10bd617a80588a1315dc02c45078afe0162270c57b00b113762b780588937126c02c41818302016226dc5f700b113662fe805889af143c02c44998a160162249c51100b1106e260851c872717fc02c43878a12016219fc50d00b10bee26082fa831f13040c7433789c20162185c4db00b10be626c805885e7137402c42ab89ae016211fc4c10b010856260891083bb15d402c41498932016205dc49300b1024626082f880f313042c440778982146a038c4c105e500fe4908058807b141c02c403b8982147a01cc2c907ba1a2c20e86e303ba0e5a018c4211725000e001821d0f0d002e27182c705ce129c288848d00b1000e3c4807900e208ec00185fb00ee002c15488588017002c3c3400d8b8e16f43518992801729fc3c480030bf61ea4300879d0f76002c2f2860b0cfa1e7a005c789000617fc02c803d0072138c27a81a30f01000e3c4800d0006002c20d875700e2106c3c3819f042a0aac3c4803f007a0034001803b001600c412682530e8a1d54048877f0422175c2e285d301761a9435187a10f4a0f7c58e87a313ea137205dc96d0c8a1f2c21783368123110443987a5012200fc01e803b0422082c2eb85d313ba02ec4a94091807e0034001803b00160f244b38135127100c60388617083608541558789006200f401d820b056e024205dcb1d0f2613843d14091807600f410582110ba61e1c2ef819f007e08cc3be886f0f3a1eec13b800d0006002c0a082b30f42191422a8bd880631e2401e800d000600ec005877f0422176401883c910fa0f3c3ce40318f0e00341c98789007600f410a841b00e2082c10885d90ba617141558277001a002c001877f0f0e04d43aa80bb014e050415989cd0c2e07940cf87910f2e00c4006800300161e84185879d070a11544f387790ee21ddc4a686e9124a1adc39081f9047a08fc1c3898f067e052459d801b0a4e0242185c64d00ee00fc01d83c708ce101432286a306161e9220dc00d0016000c3b64215801a000c00582150f42106c349875c88370034001800b0f121d5c006800b0006085433e87a0842b1e2410a85d317d50856006800b00061e2415586710e9a1e943c7876d001a000c005874f13520a4c2b882150c0a171420d83368f1f19fc3c7879502821df23a6c67b001a000c005874f0f121a443a6878e8eaf1d3c3a6c29310b10aae3d387570f1e1e1c3a68789007a00ec105827705261ea43ce8a7f001a000c0058141026a1e8415587548f770f543cfc1410f3d1d363d3800d0006002c3a6876d93161d723a6c00d0016000c3b6877f00e21e1c12a819f0f1200fc01e803b0f2a1df4108820b0bb22e6413b8293078e0fcc3d484510f4219cc57889db0e991e5611987868edb)) (q (ReplayFast.packedGroup 6 0x11ac223437f88d60dfa1c0c46b0701119e235846688cb11ac23240238912008a09fc13f0045050e0a18022825f04bc01141318262008a22cc4590045109e2138022884b109401144838906008a1f6c3ed00450fce1f9802287fb0ff4011447f88fe008a242c48500451206240802286fb0df4011437986f2008a23ec47d004511ee23d802288bf117c011446188c2008a22dc45b0045117622e802286eb0dd401144318862008a21bc437004515b634d8022886b10d40114137826e008a21dc43b004511e623c80228a831a9c01143f987f2008a219c43300451336350802289231a5c011448b8d3e008a09dc13b00450fde352802286bb0fdc011435b89ba28ca1abc6950d42217a001c003123501b62ee855b0a39016624980588007000c48b406b84ca1a8c4684003800601ac4588493134a01b2190c5d10c361874158431f89b20bd4179406b845a2224035894680db08cc3df406b84621ff4001819f08d601ac326885f06b2234c11987bf043a224442b406b87ca067c035835711a501ae03688db04621ff417e8003063e13f446680bb0f0e235c03588c505c2277440e406d91b608c43fe800300da231419088cd0bc21ba440e435987ca0d5e3478a9c86430f940cf84fd064227cc469432189fa0c7e46d83e504621ff40cf860b043a1a4c119831f10ad01b61f282310ffa067c03688cd09fa182c10e868f0d2608cc42b88d3063f222448587be80db000c0cf80bb00d6235c2ba88d30d1e2842035c2310ffa000c0cf84c1043a234c4048856800701ac46d8003091a233424582310466087411687fd0f7e215c444890b0bf60a4c4698a5b027a290c2e281eb0dd605ac4e588b112de0502035c003091a233424885b3033e08c4119821d045a1ff43df885711120c7c46b88e10eea1bfc03588d30a2a23da035c67300da01ac1ae835909da1654266803503c21b5436d431f845a222410e885704661efc11887fd0006123446684910b66122c190831f00da0d6c1ae835906ae067c315871f11a613b433d8b6b0ada1dd437f84cd006a1b5c39685408e3f272428a89090a9e058c4778bb080070d6c1ae819f11f6233427388b90e7a1dcc38f88d310e208c4119821d045a1ff43df88571112242c46d88e10c9e1a8c001487193661c7c4698231046608743fe87bf10ae242c46d867d02811c7e11987bf0e3e1a44347888902830504011471f833e23ec46684e7117208cc3df881d0e7a1dcc1ad835d06b20d5c38f821d045a14f442b888911ae092c1368871138a236c30b848e91f723ec4d9c22d111123ee47d891b84621ff247dc8fb11a608cc3df891b0a2e22c44b78947928e008a001c0030c2e21c24b7c68f07ca1d824a3c23302821efa48dc8f7122f087442b48ff9342225247dc2310ffa1454119821d045a1efc42b888911ef29945ef89090dd5238646b8673185922e61ac835d098d217e0cf89ce90870984468483d85ae0fec41e400f801e001c05b4825812a21644d9480584c22f0c30147c784c2180c14482b88f431a744e140238046201411888428047217c3e38825128e008c47b8169042f22540be8a691341008e3e389db0046217c10b88b90f420eac47d47a190be1f1c45c89db0046085c48587a0912325bc01f485f90be087442147c78f8e08cc42147a191fe0926339860a842f210c1e4891711c208cc116821d0f8e224442f89ef1326246c048805110ee209450482170f420b64459813d04920c524f7c3c913de26a448d49ef83020e4c06389c1135a284c3d04917872a08b410e8aff1122245c42f48b989c6139c27e89a5117127762a9851502d22c2c0ee82190b4a17845cf49db833e210a4ecc1d5031d273628c8b728de706e40e1459f83d6167a1b7c393158d010e19d80430de60dba4e5c51714a9270e15c89bb827a14824d4c493134b01442ff499f8f7600fc02882f6931f060450c85b1102925a61a583450639255e3398b02904f0b5c2f08051104e1c9c0b1816b0122211c1c480ab074d24c65a6807c8fcf00f405d87e6925f136c0ee8666924702ec2ed491584aa248a489c2f518ad1e1e34a878691fb077433240238046210a46ac4d70615142e1f7850a8047008c41242b18bbe0ac446a48ed8c36052426e853691cb04f428f45498a92289a43cc4d70d460ebe2a2834f89ba168a188c5b109f506b61fd88e483431a8c5474023845a224447e89570bbe09b44c78231100a06b415889690342173c2e985d10c3a187c48a856106220ea41d080230156039c1fd832713da25c40b0817b097a01da188c34f039224bc0b088ef00f62514055813501be244a0d0c891046220140d682b104da177c3228649166624c42b08915071606840b381610f42251405583fb17e106861188805033e2c141c585df04da19242b085391666263c47d824b10f2185c0d08a3d074202ac05983110f41068647b82c7075e06040d0819b008e0b9a1d7c4f71326123447683af094d266e136855d13fa2834465431182f2066c0ce831100ee133e24d839303d2176a0d6c8910a9a186c26785df04da1924118880504661f1c44a813d035a07040e281671511264e0a3807110dd263e13685df0d46155c4398bf70c8501661fd805892b707743c0495792ae08b4448478783ba1e1a4abc23312ad091e145824692af256c47e87c7043a217c4ab89818572) (ReplayFast.packedGroup 6 0x179c2e985cf0466182c10e84e317620d2c16a864703be0d5c28084f30f9a2394432416f8c7a02e400a86350b9e17743f88801033e19f41ef816f0c8e0d2c4fa84b482df18d431e80b9002a20041ef867d033e17741ab880b0ec2182c28e80db8a021fea05cc3f70d4d00ee30e861b0b9e177401d80b916522c3c25e834b01b619c45a0864681b7005405c883f0c3a186c58785dd0b9e2ca425e82d5107212dc27186350bce2f2205cc61d0c36173c2ee80b90022004c00482bf01b612f205cc0b9007617742e7855b097a0d2c1188233043a0b540ef816f05be18d40c189a313921af458e87cc8173087405c8812830704f42e385d30b62083410780c3017e01f40c182be82df00541f08c21100205bc42d41df90aa1ef43fd816f827a171c2e983108173173c2ee855b06aa00ec13681c8807700ec35d89950077005431a803b016b260c1d8403b8b9e272400a86350c3a186c2ee8b0d0ab6247435e888d0076221a04cc3e1163900ee1f08b1d112d005631a861d0c36173c2ee88d9002a02d425e855b0022004c0048099161a00ec59440b5802a02d43f8803b165d02d605a843d0bba186c30e88d9017217441d4801502de00ec0ef8327015608d611c87b083bf186c30e88d9002a05bc01d80e1102105be2ee80b5087a186c30e88d90ba20ea411a8954816b177430d861d11b202e400a86350022004c05a40b98c3a186c2e88029001210f41d440b581321d7401d8b0e81272c3400880130012026200ac5dd0c36187446c85cf1142005404985171035024e30d861d11b2173c31e8bb0802b186c30e88d90c6a18642e385d10b9e17740498bb1097628e42ad863b0a9e18e405c801107520b045948099064a255405a8014815b040405b40938c36187446c86350ba2173c2ee84990a2a024c25e855b0c7200440098009075202d404c875d1652005605b81010029024e28a84990c36187431a816b02c6065c04980d5016a10f45a1801102de02643f540938c6a186c0498433124230245ce40938c36187446c85c70ba2174c2ee83a9015a1d6c3d8809304222fca056cbd109c608cc01d84990c36187446c85cf015a214c0b58163032e05be01d851509320054080861b0c3a236431a85c70ba2174c2ee816f075202d405b8093043a08443d9416f8c3610cc49083e5163902d630d861d11b218d42e885dd17160ea41fc83f101562abc3ac40ad8c6a187430d85dd0942156c589863915ee15a45c5867b07f20fc44b18934807700545968654802b186c30e88d90b9e17740ef8015097a266c50b4015802a09bc2ee861b0c3a23640ef803b103a138c5c583c9095e191c3388c7c802b186c30e88d90076207427180150bba077c5c583c90c6a067c600816e8077177430d861d11b2173c45087d50bba186c30e88d90ba2077c1d485cf114200ec50b84bc807702b405a81630e8900562ee861b0c3a23642e881df0752173c2508b1310a612d401480150a2a058c3f48b4b015a0c9a00ac61b0c3a128458988d90b9e17742e881df0752214c014803b01aa00546358736802b1fa4056801501c220aa01dc61b0c3a23642e785dd09422c4c25a85d103be0ea41ca803b007a1f3405887e88cab186c30e88d9103a0e5401d803d0caa04040b786810462202a340c61b0c3a236440e84e30c6a067c3408ba082df1774219816f07f22e2a0b7c61b0c3a23642e885cf0bba10cc1fb83a90ede003c2ad88530c8e00a4136816e8e6f186c30e88d9072a17442e785dd0a9e214c3c383a910e600a4007816e8cab186c30e88d90ba2177432a83a7075210f4008801300121c8c28b83fb134519562e7861b0c3a236432a81010f7e214c1ca80290e6e02dc3fe80d502c600ec1c38a4a8e6f02ac39b882784661ef23fec5cf0c36187446c865502021efc4298029072a02dc39180d5070e145c01d47bf8c36187446c85d10bba156c31c8011002600245c583a90e460fec05b46558c36187425081df0f7e156c31d855d0ca91efe2ee861b0c3a23642e881df0752173c42980290e6e1f84056872301c2206a39bc3870a2e0e54596803a8c7b187430d855b01b7157439b403b8c36187446c881d0b9e00ec1ab854f10a61ff406d87bf1302087422940db8c36187446c85c70ba2174c2ee826d0c7a2e2c1d480db005205bc0a5821115951ff630d861d11b21ff440e403b8c36187446c881d00761ff65ce8b970f7d00ee30d861d11b2207401d85d10ffa0fec31e88a6903b187430d85cf0bba2ec425d855b0aba004c46e47fd8c3618743df843d046214ea3dfc61d0c3617743df855b0a9e1fe457b893f17151efe27185dd0c8e19c4351803b08262e2c1e483fb18911e1e3c3823315ed1e1e21e841384622002208c4110826176a396c22710a11c7e58d893b03491bae1f28bc68af70de41ae845905ea15ec1698312881b101420683a08db70dd421880228daf0e1c05d8a008dab0bd42d646ab811a008a354c2b10642151432046a7886e191a352c3790b55000e001883a8d4301f428485a883c717d40f1469f8bde2b7a089c61702251a6e1948b188be30fec41342b186ba0ac2140c5f105011a5e28c8a9e8d2b0fd4489464b8cea192a190c35d064113e634e84f88b6701d448045958a2a1aaa244c3fb11650d5e351835688d711ac35443ff88d60ffa200c46b0801112e235844a888f))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc13e88310bda089410082270fe21ec40b78845036e2254408855302d206ac0e041b788aa0f5433e824d04c61f5c21089d5154a1d7c3b487190e560edc181846e82df19f452040378006212c069827b10660f5433e85ed02de20fc01b8845044a089c3f887b100a21f7c4248519112a306c36a416f8c1e11541ea867d175e107405cc72508e100de25082fd072a00dc1d68091044a089c17f4037806e016611287f0806f0b5c2f086e9102100664248b490575000e1ea867d0bda182c33e83d508aa034c13d827d036e089c112821d0bda08041cb872506da1c340fe8283050a20d43c28833106207fc0b780b904ca140427b86f1006e20e414084390e421dcc02c838506d2000c2dd8b650a4a076c00c4059908a02ec315890309c620fc02c870514010e5e22a83d50e322cec1db883105d607fc28084f705fd0db6418847506da07fa19dc16b13950bc61ea8c0683ff1ec4178883281a707fc1d680d30122089c112821d07aa19f42f68b150c16139c17fc83f0f621fc441c8727108907fe10e83d50cfa17b417f884b0c1e182c1c280d308aa19f42f689e70ee21ddc3908b3b0b9a07fc26186b685ff034c0dbc227044a087411183d50cfa1ec43f881b710650bc60358848836f17b40fd860b0ec2138c27984e710922d2441c86970d46168c028897113b1037e074884881a7087411287f10bda19f41ea8223044e034c3d881b7109620cc06f8617106201ac4248a990c15037e10e82270f6217b433e83d50446034c419838508aa279c5d787710eee1c3439287210c162cec2e681ff0d6e037c20f86a6836f0e1422a860f15e210745d7877705fe1c34392872110720e5c23785cd00a2124c57d40df870a0bfc178801987320e5c23784a306760062069c0d3044e089410e822307aa19f441f87b10fe220cc2f088451372212428d889481a717b410e8225044e0f5433e81fb107e1ec43f880df01a620e43058a4109c6211405d8a390eb605ec0b1850c81a70eb402883fb01a602cc3ad817b13da204206fc223043a20cc11287f1044e1ec42f6845507aa19f41c680ab100a212c06f826510621cd43bb872b036e20e41fd8bcf074906de1ea867d0c1606dc5208501108a1fb442440df843a201442582270f62088c41982250fe217b422a83d50cfa04d406f41b7887a10ac074801110f22122074c3d50cfa2a7206fc0ab071a001444a812d02fe037c0db83a5075219241fd80e911460b9c24c81a2836f105c21e842b12ea004430b883103de06da06fc0ab071a174c30e861f168603f426f80df013d201610e82270f62088c41985ed08aa0f5433e8af10eee1cac09a893d0fad1a9e09a87d680b3211441f87b10fe2016400a88390d4e140442447ed8d4618f2353c54f0c910dbe1fb822f8d4e0ae2084c6a70a820ae2079c18106dd017e12a825f105a220402f87ec80bb01740e4405f80be04d413381090fa203cc402874f02ce2134117880e8ffb1a1c37547f9850e24e452447e98a2e26ba3eac6010b622b6422647bf89e62a923c3c3df0ec116361b3858d170d1de628c837906391dbe06385b309d51cde2d9807c8dab05fc0d140c9815204cc064807c8d9b177c21986408d9708c441f42798bfa02fc13c45a18cce0df42b2457b8af61f0a1a1c4b50686168235cc4f30d711af61ea8aa48d7311743498ba08d3f0f6433e869e8d4f050c2d84637823218da350c60117f11a0619483350ac519661ea88de8cab04c40a1807c8c7b00545a8463b8bd6290231cc37d0b4d18de0e7807c8c6b146435246138bf2117433445ad8b5619642d2428b84c20ae40a1828a85bf0e4c16f457b87b6237a2adc427086e024a2a6c40f08cd14fe2a0814302621a8228ec5e116de250225bc38b084a229a257c38909b20bd42d6833f0af50cf619e853e86ab136c47e4085810a066a192c4d907121b52191c5df0c321a6432287cb08a502662a68964807731b44a280d2802b026400a803b0646305c3fb432381322062188c983107d005631a803b002a0c440c889948623260c40081691041000e001861285ab000c36541db80060c8a0b7c0030d9902e600186b88133187430d809903be0c4431e816f017218d40ed85ef0132005441f867d09ea30120edc16f0132005431e86350bba0b5405c851d03b60c46118809885ab026430e861b03bf08c458741db907e20e42f3867d0a0a2f220b7c09904da08c44084099813205bc0ed826d0fdd076e04c816f0c7a173c2ee81db05aa302a0edc63703be09b40ed881083bf18f42e7851514ee2ec20edc26d002a18d40ef892703b6140441541db8bce0ce433d8bc903b5077e31a85e7007605ac0b18327002a077c45f88e707c207e4279860b046619f40a087cc83f31e7c0c089c105ed077e31a85e704de093401d815b002a186430e861b0c3e18342e385d10ba619ec0ef81e5148e21d20efc1df04ee16c4148828f01fa16140fc82df83021e3a0fcc67b163a1bdc3bc894d03f2028404f813d019622ba0efc67b0bce1e8c561820f09da02fc0c1c8af0c15026600a863d007618d430e861b0b9e17743fc80110026002429d88ef096a302c24c85150e4602645a5416f82de00ec0b48015104218f405c86350cfa179c1ef818313ea18f405c86350cfa179c2e78bb106960b5432388390d462a7442441838c7a02e41ef86350cfa) (q (ReplayFast.packedGroup 6 0xac5a788928057021c01586e307ea001c41980b3111a02bc3ee8029033e1804063848d0112139410585d902e605f453183c105d6114408d84e7099601f40778741027e225c395841f07be1a3c2384089808e001c509811902fa06944e6807d09c6225c09f83df13e5016e09180870142001c419819f11061e3407c8601018e07ac4e08391015202ac0b981810fba2234044805107ea1dbc2758c570cbe232403f813f011a0bac435841f07be023c44984e7091a132c3a1873b129a1afc4928369059a057c0ae805a811f145c0d2831d096612b2044c007024620cc04380ab111a02a43ee89c1030205f40b9860115860e44047819f11061e3406380d50322221c0388a63078e0f241f980e7024e01f4020807f16fa22640008033800e224c00a85dd1066067c4b78ba1112e27c4338867d02ea190c139889a8003067c1648a61091a1c3438986c90d9e24ac26489ab094e0b2c4b7852302ba1acc00086b10e8e1be4361833d00660af2043c601018e26b400380870eba07ac4e08ac3185e05f40c083f500e2027a043c0071066067c063804701d60f241f9808700ea01ec0be894f0546226c0d1867d13e9021e00380c7008e03ac1f983c91066067c043860509c6135c4f98896810f001c0638a1d0fba06140f385d9008e03ac1f8888d1066029c1fa888707e6067c07c860100e201041e38b7d0236226403e85b3010e118c04480c9041502260038833033e16cc2e985c5008e080c32d8a4f0112066c139816b0c8622a403b85451619061600380c7008e03ac1f8888d1066029c1fa888707e6067c07c860114a213ac0c085b3010e010446480c981922f7c28a896f112d032643581e5111a221c449848d05921b840ad802f102e0184171409f985e0fcc06383910192027c110811f081e153446480fc81f3061430080c7000e20cc0cf80f910d606f44648bfb032b0a6c39b40f9830a180406389ad000e08ec4db881701f22a843ae41858c02031c4d681850476093c12887f301f22a843ad41858c02031c4d6818510621fcc4e980f9154225f20c2c601018e23240c281811326065412c8197862221320cac601018e06f414d8bfb00fa23240ca819f0b65065609987d680c30cac1a680610de5053e25885ac829b2d6c44741239082001c5e640f983d629441c8817d019103de0f582cf01ee01f404f829b0b96083a07bc0f7059e01f206ec007129102f60238aec8083138c27684f309ce22fc45d804102ea206a020c04102d2206a020c04d008e299439181eb1486230c0038887008202fc0f5804d015625fc05e820f129e172407c851c817b013408f819d02fa01f2020c9831169001e00380dd0329001e48f8007024605041ef88ff017e0a9c13c81a309c606642f48217008205ac0cb860a8083244409a80070246050447f80bf017a0a9c0cc821702b6053434b890b0542059c0208822829b244409e821711fe02fc00388ef024605041ef819901220a9c13c81a309c617a403b831507020ca40a689a708dd05361ef827c800f0504488819901220a9c0d18123072a085c003814d029e058c23a8519112a04f41478b4703b208fc19582e907020c52244c895056e076223ac2a70346085c0b1819900ee242c0918141122223fc05e84e30bd2056c09a804111ea31cc45b404188ea1a7c02044759072230c3f08a73170228ba13ec5e904f910e60b38810876f1cc44f143318c1e16e2091c123132e225213cc29112d9065e19886710cfa11bc3a74123833217a410b84e3032e048c48f8519076e10e41fd887709120504251827908ea1d2c3ac447584f2085c0cc816108e9128e14985fb0416296c10680c306660cc419382c30b8a11bc62683a70d3202c4225448990ee146410b84e311de05840a08489052630c2244c279123e066423ac5e9186a182a21cc123123e146428b88df11ce238c1b68140876f02440168167068a20821b6c3d50d1e26e21a2c3fb0912050409e8315068a0e02091c2170332048c1b68909076e05ac03b88ff1216031c47588df0d3e05021dbc2170efe0584410436d8332085c484836d076e10e43a7890b00ee05a43a2446f8bf60a4c485853108ca050221cc199042e05840b18077121620b21dbc36d12120664038886f0246085c1db875902c2208a1dbc1410d3e06621b6c1230282066410b816b00ee242c0b3882d0332085c0b3807110de1a7c4114123842e22d4484836d0e4605ac091436d842e058c091c21706da16f42e583b71222048a1dbc02901560eda1b6c217032e167c1b683b78e46058440d439787922d8c1fc436d842e059c40d436983ca254a0cac217032a01342d8820a860702ac059875885bf212428a8844857719ec30542a782fa2252150c7590e461a7c3a74285880a1192141c61114a50a06015887c84f7084c3ed4199842e09ec02681990952147a13dc13d04f509f613c860a84f70e4c28f85b10bae17142ec81eb03d21db447780c3018e01f440f876d018e17fc27188911352050406b8911074e09e4377836b0c1509e6347867d121908063cf827905be17f43c487a305ee01340eb8a7083ff04fc0fec12f00f9051e02881470e4e076e0488278836f0e34161417b8b7a05be33286690aca0a840eb82a681bf126c0bd831e81a70fe42198944806f0874001c5ed006e20e406f80371072000c42580d304f6) (ReplayFast.packedGroup 6 0x326118823301921fba07bc441119d03b62ee892281cf10ac30e838b06c103962158a2a81bb0e141e584550a4d032600387ae8187031c1f8886f0c020e245c689370edd02be1ab863d0f4e10f41bf40a98bb2172c1c683891886083a04fc2b908d61952047cbbd0c9502160b48085011309b45eb406986c6231c1d24047823a2212016c02d152900ce55885b0805f030c01780d500d20c1c42685fb0066290c2b285d303d607a4334875b08c2011c03e817d011100be01780d500d20c1c426883f108a00cc01586710ada1ee44244069811e01a405980ab0151023e03480b301561d6c0f4802f108a00ac1d68051009a20e4521836b109a19fc5204069806601a402681fd00d2011c028803307f200bc0be8811011e1d6c1c6859f0b7a14d2047c17d03d205840d48159040e2db2034c03307f203ac05f80a9087200cc1fc8bbb027e29ac03e405b8bb2172c27d402f8066016c023816b011e20fc1fc80b314462eac017838b0fc610c421a813f0012152c034408f811e0324348809e811f016c0238033011e0fe405980ea811f032405786910a2e00ac047883e815f016c00280ae8193016c00284a101b9016e25080c9017e016c06ec2df015d016e02d802b075a260c41f814705ee20e406e879e8193016c250802b075a03540c885fd012203244c182ff01bb0f6461140c980b6030c250803305be29943ad81eb06220fe42f080ab071a25fc1d280f7026e04bc21280fc818700cc09f405b8066213406181790eb607ac02d40c3806621342fd859f0eb607a402dc13f148500ce01583ad00b61a4c019814705ee20e458a879e815f29945ef875a806700ac1ea86930066030c42280c900fa0134073803f015d032601580c9109a0f5434985eb006602fc4fa802b075a265c028804705ee20e43ad869f09a1032602d8033018602fc01583ad0bf60394064807d0aca290c0be8a5b0b8a17643ad804701662e5450783a9050a0372064c03301ce060406440e7908a00ac1ea86930bd6306a064c0c91021039601583d50d2617ac4fa40a981521d6a071c15b13c503762fd85651872290a064c0bf009a293c504875a80b700cc41f802b07961a4c04f8845015e0354019883f00561a4c04f8307109a21142f583ad00b6267a054ca091021027e05f802b011e014428b84c4811f17ac1d682f71072281c3cf40898872066a019c089041605f401988f90fad00ce01580890eda17d41d6899d011e02a402680330b6603ac2fd820f03d61d6c1ff8b4f013d00ce05080a9009a023c41f841f00560f2c1c280890eda17d41d680910d2627e439c8a0b08aa1ca44268477006617ec1b384e30082083c1408316815302a40508089129e023c41f841f020200ac1d6876d0122082c0be817301ca046c07181970bf6290c22485d70b8a174c0f582810ce219bc56980c910720e6c42284bb097a14543e040c9907e0f2c18a83670e1e27e2054c089011e00ac3b685f5133a0eb40cb8a430bae17140f5875b008e03ac1ff833b013f016c422408f805602243b685f5133a023c3ad81eb015625fc10785fb0b6604544a7408f805602243b685f5008e02cc07583c907f62b8c41c402f85c205ac01740898112023c04f818102fa00ac41f83cb0aca0a942fa83ad012202a406e80331846138c2738849108a14cc45e837b029d02a62fa84f30065027e0448179011e15940268181005602a43ad80b301d60fec04f40a98112023c2b2804d0056060443b809f90721a4c58a408f805602240c085f502fa023a044c02b075a03540c88089013e0a8c0cb884d072a19fc1ea80a90eb61e4c0488b1501ba0bfc0288bcb015f26e442440a98056167c1c98b1501ba014443b409f8112027c3ad81eb0b3e17942fd8197015625fc08f8736813f26b42f285fb011f06540038119055102260548a13008e00ac1d6836b032e21340d184e3072d00ae06a8123018e0004043808907ea0fc40478071060e1814271809f109a048c063860101120fd40478071030226b44e082c10c0a0004015808707e2138c04f80a98aca293c408409f833e00ca047c12301120fc400083b1024602241fa8001045a20e4000822d0246260c0638601011e0f1c015884d0cc6027c0c083370bae294204fc5e90d71023e09180890bb229440c083f50792021c00085e90d26010430540898246180406389ad015202245318c57058502260548123011229440c089930c02031c275808d185e038c0158087000226b403882c107222b9c2f4809f0ede138c32f865b0cc6023c2d482148153048c0448c2f01c600a40d284e314a206044c980870002027e2f48032811300ac09180c70406299a043c1230c02031c1f98087173204fc275408782460fcc0158601018e284c09f820309d500ae0918601018e13942ec802b07e60f0422f813f129d00ae09180c70eda264c000802b0bd2016e27380338d260974305402b8056048c27285c50bae00041fa8b9906761c02015c0010d26048c063876d0bd203740208ba08003048c04380e5000e048c30080c7135a016c3ae802b110e20cc04380b3111a02bc3ee8029008e02840cf88830f1a03e406a81910112284c08c817302fa06040d2807d00e2138c03f85b3027e298c46483dd083e0e0c43583990e2e2df435f8899020600cc07680008113031c272876d0bb201c4531402b800e))) (q (ReplayFast.packedGroup 6 0xdbc1e4891917f20b7c397874906e214e4064826d14121924215846708521e0c0b3805c86e315a427b867d13c616440ad846d0336193c4ae811a86df13dc33e8c4886d71a8c368898e86c30cf43e882bb0cfa1f2462386ea86a72fd4064433d940a2ea2196cb9d04cb232c064410384ca040a17ec5b105710aee3d88aef0f622f4410a836e825f00cc09742818a02067c15d4127891a049a072c5df01c909e61bc833f0a7d088e3e580c8839f145430a4127926609f439741238c32133411181230a8a15c44df85c10b7a14dc5af8667039e118431c807c8247048c0938bd10501048e266861904462d443e4845b159215543d889a30c6a1ef40918aee84470bf430c84cd04f2133419682230f6d0cb608e831d95de1ec213cc7b30bf609e406442fd884e0cf2091cc470bf6048c27982fd00e20c7417e83530c162f241e488af12961f0a18ec7b1063a1f3c5df811d8bf60a4c08e832d1592121c1a6432d865a0d3643980c8865b1864196863f174d0cb610a88a8863b1a2434387b7024e0474091845b15920dd418e87c90aa2081610285a6863b0a4c17e84a1040a3074560841b02fa1952102c5790ca9048e62381dd065a1f3c10285cf0b7e1884311880915920d343e4831d02460d562ac80c8824718843118ac913ca1edc1a9868706ea048a18ec66b063a15921a6c03d068715441a142058bf60cb43e782fd188e1d3449783550f6e1a241a683530f921f9c01e856f017615442a1820507720bdc4bd8ac886a713f45208ba108ba1f121a6c95b18810cb60ee82fd0c3231ec3db832d05ee1eec620433d886e2b22196c1dd15ca0cf42a2832c867b256c4f2432d8aaa2b2218ecaf301910c4619f8580861f15142aa809286132f443d842ff86ba229a174c56101910b8e114864085bf186c57b8b9d14ad09c613880c885ab2ccc06442cf8f3a032207cc389071a06dc17b858901f109a613480c8859b154c06442bd8b7a16fc33482bd0f6208dc5f9829310650af62df85bd0cd200bc4dd883285030a04158c02f10650a062c38bf30f6208543d0402f846e00bc3d842298aae0322017c223132a00bc41741f78a2a195a0dec223106505a628b816916e506ce20c80c8831f15d42ee863d0b5e0a820b2c6430b7a15da07bc1650191038e009800900220b0205bc2370f91027e24d82c4812f05a4064408b8b5230741bf822900ea022c04ac971031d020e1c58c4b0fc5019642284fd1071010e06385bd0b8a27dc3b7401b87d2006c02183f7046e20ca021c3c907d20f6c42083e3107e0fac41c801b01aa0194021808280cb177c19084330c8214e44208065109a033c42282bd0e060b1c1c482eb182a0c3c2468023094e116439786a90d9229e442440838bbe10cc3818a8106420e241de8967151a11640348281056225cc07b40658bbe10cc38185f908ba12444a5830f0045006e1f5883907c620fc1ed884107d208dc419801b109a122c0de86210c462c3c2188a5680370f8c41f83db10820e241f5883907d20f2406a801b108a178416b8185114e0e9c21a8431161e125411c87f1144e0cec29680b7012e22ac021c60117e5006e00d884b046e20cc1f1883f07b621041c483eb10720fa41e4804300ca212409880830a72053c16740838ce628545f98b2d0eca03bc39980e280cb19cc307864b0ebe2fcc30081f680870f6c42083eb107208dc4198bf30bee2cb200dc23710660fa400d88310276314a00dc24d0c9a0f8c41f83db10820e241f5883907d20f2400d88450bc20b5c0c288a7074e10d42188b0f0c4e03244128a6f036602542898065070d006e126823710660fa4166884b109214f41f483db10820f8c41f83eb10720af4339823710660b3c16a848d0ad2027c3b887750e621cfc4f184a70b26164400d80830085027e4248833109619cc307864d0dee09dc5f9860117f6027a16ac5f717e50b3e11c87f0859b1504145c28b01910af627384af09ee2122154c27715510a9e58580c8854300543cc429b94ea0322147c1f903020cb213ec5f505da1c643648b6900dd09e62b885a115d509ce2a28b26834310f40d0426184c2032212ecab7019102c628984cd0d49026642d80b10192309c38e809884b308cc10e87ab000e1f6210ac26d0191055e4e28115909a001c36041038c3e045408180c8822b2f5435180070c3e2714079877d042a19c41b7886302ae182c0f3890512320e246064103919605a4044835303ce0a1c524810310f62be408a801101f509461b886c70611093e366861b0c3a024c4c8423f87da252a11dc02b10de200a110c80d10061eb43e989e9100100d601a83090d8a1b6210bc8590191081e2ae80c880af015c075420390aa001c3fd416382c603e20fec0370f8907665778bf30f610736351883f043a08cc42d89810f85000e41780031081072e0bf8a9e837b184c0d4c1430a41066628c85a2832b0e241f683a4830b0d7425b4121824215320b5c5c516f5057e33d8a40828f164c0a3859081932044064886c81db0054076410390c6079c30181cd0ff10326064881080670604249803281930324081414f8a8218d20a3c08305a904be1c981810f120832093c4f90ca9048e34e865d0b4d047634e86211781046e0b98add030100d626384cb039600d2081c817045a204207ec18709360cfc18f40df8926037a07cc4970fd1) (q (ReplayFast.packedGroup 6 0x96624886cc841f179c13f42098712142a02fc05f04b507ce11882590fa5071e1ef8b1c8243109c1a6409d842a260202fc25f161209341578141112a04b406f8289048607cc07d81ef0136082404e889d048a071c1aa805f0242171c1a4820f0b6e00dc3f28ae7078e0fd446880710a12122426985a483e70934584889504be0abc31481f3043a16da07ac255049a04d417387b503760d5407a826685cf04d419e87b48207177c081425186ea30ea111c3a106c60b9c19484690db5049e11b87bc810313a4164848d079a0bb4111827d024e0d0437d808104a20c1204ac09503450dc60bb880a86cb004c1b2436f8a2a2dba1b5c3df17d10da61eb83d086cb004400482370f05088e1c2848d059209f421f40b7816e224a064c61b044500ee01d80c880bb017406441f783ee03220b4c1690191020e04180c8817b02f40644085810a0322044c0890191018603080c8861b0c34064436192c203221a2cb550191092e12580c8867b241c064400d801a0322196ca090191099e13380c8821f043c0644323888a0322177c59501910b7e5f680c885b310b406440e181c20322168c4bf0191086610c80c8838f071c0644253949e0322110c3d3019108261e280c883e70b44064417582ea03220f0c9c70191074e2a580c880c7018c06441c3838603220e2c1c5019107262af80c88383070406441bf839203220ddc547019106d60dd80c882c30584064416d82da03220c6c287031906be25c80c8835708243e6415982b20322087c49d021d05de424868b0e1221940038167912e08b44244159802a26220a9c49d02ee06d40ac40df8356032203bc19b033a014403b40c18a2e17c2047c1bf0191003e26c869505ea014424980df011d00061ea83e507be0f240cf821d045a08c4007831d00fe217442d88551596014400082f509b2124c06f8695011f27ec4234001833e0f241ef83e507aa08c4007821d045a0c7403f8acb10aa014442d885d071200040608afd05b202cc51185bd0b7e177c075886110ce22540648167033627340b981d503a621941a2808f077619bc43440c1833e0f241ef83e507aa08c4007821d045a0c7403f885d10b62154565815301821d8c18e807f10aa014406489ed02ee22520a9c051130e22543b18177018727b4064407f805620044018389018e010c5c680c3173227da007c0010c0e1824118822d043a0f541f483e507be0f240cf87bd0f6e1f0c48c87b31346180402287cf001e1ed438a89d7050e2fec3d580cd0196296c2108783169e1f2405088bd0f9a14f4319876712561bfc03f40a182ce0322007c3e9043a1ecc48c8601008a1f3c1f287bd045a1edc4d185f707be1f0c00086070c1208c41ea83c9033e18440d787ab08422a1c3af876b0eca1b244a68733001e1f2424680c90076054c03f815b02ce2d9c55684ab0f061f3405082c7085214641d18969080a112a03fc7bd0f6e032401d81530bee12343008a6b033606940b9811b0a32132c3e682eb05de14f42b5858d12ce1be42cb8a710dba01fc0f0400f8f560e243de8bdb0a2e0284007836902a6056c4cb87e90e3e175c22641af843a1ecc11687b7134603241c4803b171206bc09c87d4835f17140f589eb057e0e9a0a9c04b009e1e0c04cc1eb0fa900ee0f481790faa013c4f64001843a0f541f483e507be0f240a980010f9e24643d9860100890006118822d043a0c7401d82530442000412c809910cd00ee10e822d04620c740f9824d05be217442d886701322154565884f0712177c028806b15fa21940648323108621a40b48861007602ac3368763033606bc06f817303822b8429c83b70e7500ee2ef803b0e3a03ac5dd82b7112a114c06080fb17c90b7e015880309e21fd20a9c231045a08741ea825504be032416f8153063b214401587f682a708c40a9813504b1054e3e9880302a61f1c3fa42df84be0954315821d07d2274448c87b30f6a268c3d586010e29017e315805f06c9006e00d87b084db17842ea8afd107909ae2128b0c823b09ac0644103931a0322057c393008902a6022831c80bb158413686a3061a21ca022ca050f6e02a415d805d0f9a1a3c02289050ec20aec057850109ee1ef409787c8815f1a3c62440a9857601743e6868f008a24146238a830c1501760228a050f6e02a43e480af172e1edc02e89c50fa101763d682bb120a311c02e40af81521f2450287b70d460aec62380af138a0ae43e885b10cfa0dac37587bc815f281410a87b6815328143db86a30bba153c00a8b970c8501ce0db81eb0bb501160228b5280bb19f45f44045940a1edc15d805d002a1ec4054828f02061f3435185150c7a047400f80af00e62e74022839f10fa22aa081c2bb0d1e281402e80a90f7a311c52240a98f6e00542a4832c80e7177c351863d14522e7202eca050f6e040c3da85df188e0aec3e4833d0fa219f430b83610f7a01742d88a5b00e6139c16f817302fa1c1c3c1804b05b20dbc3e68519034a02a40148a93074d0dbe33e836f15c20f2448c873d071229c43b98aba85bf16c452d820d041617640f5878300960b6416f87cd06de0f2448c83a714e200a453542df8a322f9a039c67d188e263c2fb87cd123226f202ec3610f7a013c02e81810926068a02eca050f6e0cf41b087bd06d61f34027807302061ed43e88617057619f43e485df188e) (ReplayFast.packedGroup 6 0x1060208510839b07341a0427b8a2a299200fc007003d04de24a8136801b085400641f7859a07da132c01504c9034e2ef80d284bb136434a42598a8a23b2127c601158506c60bb81b0845720cc40c821d0639057e2f3815e83e3190412e843703e1088e00b8848835b09b40d640578156015a102c45b0229080e2ef843d06c10786248811483bf1784195869a805f08b401741cf85f6070a051c0a30f8506a62b68114832f17840c2835d05ae0de42898c371452038c34d85d50161064e22e8114801f0fec007417b8ba629f20aec17b02b905be0ae816f02f7087443080070462201a0aec2330f9105561c583f9084a0e920a2c5b106fa16aa07ac37b0b55017e06a862b01ea017a09bc1d3068904863468536823f10bc0f9410d83ce2f8a07ec39305ea03f434a85e30586170c1c78c5f0f49039e33e874a819b20e404987bd018b08741188202816317842188a3e814b062417c40a3846620fa049c0d50466006a040c2db053501a64f08898806b0294051883e802f005c0908034802f00d4266808100d2005c173811480d3005c08a80cd00d2024c058830701aa043420140b1802e04542668035084e18f4049816f00d20f240668833111a223c114817b0c8e03140f9826908060bdc44380a704f60b2430b81e50ea208c438887f680d3133401a832900d2039c06a80170161039e2668035084e0b6401a811f08a2033400b84cd084e07cc073810d84520316266803506520312073c1150c7a187417b80e702de0c1c419888d111e221c0538c330452190411885c10219047e15d80cd002e04542668035084e18f430e8023026e0de40f982f701ce05bc1838833111a221c11486410c8e08c42e08193021b16d43fb40cd806a11641c78601019a0aec06383f30781033600b80cd0bbe0354058cbd10161033601a84270c3a133417140b1832e20ca049c4cd006a020619480698452093a01ac4cd002e0454040830f00d2093c1ba80350b56169c26b850903fe3102034c081002e045405a84cd00d2024c1ba803501621fdc26b81e08163020400b8115016a2a6a034c017022a02042668035016a13743c086ba806b005c04084cd006a18f42198069045a065a034c54f099a005c08a863d0ab610cc41980b1023e041201ac0690a8a13340408035065603161278635018901a601a8379002e045404084cd012615542d5851900d2031600b8115016a1aea034c3210d9900d600b811501021334062855b05b213340388081002e045406280930ab62a442aa8647006a03342ef86cd0ba201a41ba85a700f201d403d814480d30fb40ca8967021a035c03441458bbe020400b84cd04460fe40a24035899a020400b8115018a024c2aa83750b56106c0c8849f072a02d40b78035110d031600b8115093e13341958545049e05bc06680b5018a221c20d8191006b20cc00b811507c20b2424685e7099a05ec0f980a70326191c20b839d0e1a1c4c36486cf125605541658bd102ba035410e803505da0c720c9c0a707c20b24134821d10d6185c11981e505761d4418e417b899a10ec16c40cd911a20fc1158306818b005c08a84cd0a8a0cac127816f093e01c405a8887099a07842a284cd0b460df41b38017022a0f84164848d0c3615142f384cd0ace15cc5c7807d05da223c22f817b09020efc06280cd0e5a0aea0bdc6410b7a170c1de883307e62f420b7c0b51125048e27384f5100d02060408215024505361f985c30b7a117c51b41238a8a13343238655090a2d8208fc545065612542ee81ce8103047c0ef8081023f10dc1a640818a762c3c119821d0576001c59140178452005c04084cd042a270a040c017099a048c102801703520dd4040847b084e161c1138b228103005c1be85210c32133463383910b7a11844984017899a08a400b83750da607fc04040178352005c5868011002600244c540178452005c30c84cd08b6109c355817b18cd005e11480170103048c11b806f97a220ca00bc11f099a11fc00b81dd0b4d005e08f845d029a133430c811f08f2319c5a8862b002e224c1168902802f133430c82590682047c22e879107fa035423c8c6708a20f242c589490b7a30cc176806f0e36064c3988081002e055208fc1a90c3213340b7837506fa12041c883490cca16742bc8c6700fa170c08f82bd082a08b45864349899a16f41a443918c3219a433585bd0b3a26fa0b7c61902de133433485bd09060d2611489be82df05bc1a4813f02460d561198832869305bc11b813f057505be30c84cd02de198411485a6867b109c21b8b0c824f049c44341a98ae2133419e866b035213342b88619067a19942fd83b486830ec4446433d8a8a15c426685a708c2151430c84cd08f60df4633807d0b8216f44944171906605c444c431b833e17cc417408f8142023a182c19f16790b9e173821d107e260c41942e790a2260c42d4057817e015a13ec38907de2f6a0f1c48d09ce0f3c08a85fb0bd2078c5da860d0c161c34338827c85ab04dc0f942898ff613bc401411d823a07ca08ac84d043a045213fc01505a906b62f082d7035a02ac1c689b081f31e7c24c818101760e4c3aa8a3901f1076e21a81f2810f021c1d683fd00a2076c18d4115909a297413f880f022a21a213fc231109904ee09d81f284cf095c4da425b87ee1b320f9c25b03e61f5a12dcb9b0fb9)))) (q (q (ReplayFast.packedGroup 6 0x85a134c30703ba0494009826883db07bc0f6875a82e30aac0b882f684d307741878398848b037c12242598d1e1e1a0e5c1cb1129011e0f3817d008e2fea104c0170377001c5fe418b85b20a8c1cc417183260b8c1ce416583260b8c11f415193be0f843de4127827a049614b829500f902de0178aa280d314641bc85410b5100160dd800506a2005c0ec814102a200bc1354005824a082414c82cd024a17a4134801702e20014034820906a214e405b84e7055a09642048425068205942b385990b3606740be811b00f21cec16c8731073624cc15280ef024d05961a08165053602d40c542ad89ce17a400b806917a214b4294801b053505960d481648537269c124816484d305c40028351080a09a2002c20902e2049408482b300090a6626b8181033909ce3e782331095001640a84830caa050c098847d02fa2664077819b00e2015400280d106be1f52104c209036a0422104c17106a208242128269837609661b28b0c8413005c0a8418b87c61eda0b8c125002e001c0a88125000e0d44212802f0771059616c839c82a300bc0b841258206050461241198bce0922081cb2d16a5023616c82930735004e18385cf05ea0bb407182aa80131a8c02981dd060e12941ce8009080a0d32004c6a300a6077418384a507320a5c14a807d02060a4c046800901c60044009809f05560cdc26b818a811b014c18386a3094a07741cc8297052a01f42a2808d0b4d040e2aa83770b4d014e10a810300a6187419f86a3045203d432386430816171412385a30572142408c85b1055901761ef865880a7040c19f86a300ba0494002815102ca00441b98555111603d432382690a120d2c18b80531302062c10486430b9e171c17942098b8216f417941658c36151414c87a882a3040c19f86a302a2135444580e30a8a20a20a8c05d024a040c19f86a302ca09cc008405d82061a8c19f805d02a205941044151867e054426a82591116004a02ec05d0936040c19f86a305360c2c15581510b7a096445480128537040c19f86a309ba0826139801280bb187c30d805d0025049608182090249059630d854502c9082619f86a304120dcc1d7800884130cfc351835b04120022139c373041315542d54125824a040c199809f05820afc19382090622142419f80170d4608a407a864700fa04040954209824a040c19f80170d4624d401b8b23130216d4200831306320dec02941258206005c35185df02de09cc21e82d30c8615140928935006e114c4c0829b17390496104812506490b4e351810304e610f40b7833f002e173c2e3861b01c60044004801305e60aac0ea82d308a6062c01b87590412003c5bb42d38d462604054829b8466075a139c16f002e19f42ef858b17fe191c32282d30aaa160c2e785d10742038c1e483ef126a00dc5ac8b2309fe16d429d416f8bbe2e12081c6a302de040c10a81d78bbe2c4421e842b168609cc3214103833e1a8c0c7816f0bbe005c33e8103069a032402e842b114a1bac3a9418f831e153c01e834e82df08a400b81d702de0d1c1e9867d0652005c0cf86a305360ecc403826907af02341bf43d3802e075c351883f07ba0a6c2f3867d00ca182a1a3c1d70d460a6c4878231002e20fc1ee85e716c5075e351829b002e22ec45a85e70cfa0f7c0eb8be90ff5075e41c82150d4605bc26b801706520ae41a3807503ae0dfc43f4347912a209a0b7c16f10f20d1c5258838868f1a8c0b78545002e13742d184e30bce31ca134c4d70b5505be351829b002e0f4c0b788a5116a19f43518555002e0f7c0cf805d04d20d1c1f5416f8d460a6c1e986a305360f5c0b743eb93ea16aa1ebc19f002e19f437543d3802e20e442285e70cfa0ece375801684230cfc376417981262d6206cc19103f60c7405983b310662f740bc83d301b2221c108879307b20b6427982810d3e0f5c1edc897002e22621ebc3b302f202cc5ee819f07a6221c1ec80d90422092416c40d981b20cb21e9c17900a2030a1e2c60b033e20ca14ec1dd11a9074601e85a281070e3410b8082822b0a7408a81d104890e0618c8313009e0e0208ac2cb053a04521e1c3c3024b04941d243b187620f121e6c14906fa0e7419b819305ed0f2e0b083c781421d721e2c11f16190efe2de85c509f60eee151807c877306ec58641018202111a0f9c1010895019e080806681f7040407d4111822207ca138c27103e504a609481f2825704ac0f9406380c607ca09cc13903e504ce09981f2826b04d40f943b7888207ca131c26303e509be13781f28763110c0f940f181e207ca1d4c64d08d50ab632682ac874b193423340798c9a01e21d1c64d0b0904563378114873b199408a439b8cd204521ccc66702290e5e33581148723118408a438f891604521bec4e102290dd62be8114853f0a7c08a4297852e045214ac29502290a8e1518114854b0a9408a43618a0e0452146c28d02290a4e1498114869315e408a43218ae204520eec1dd02290a7614e8114861f1a7408a430d8d320452183c4db02290bd6311811485db188408a42e38bf2045216cc5fb02290b2e31281148593163c2c642b586560c32005c4a10015015e0028056828b0ad40a242c38bd6039a15ec3cb0df903a62f580e88247194c09142a18bce30f214dc5dd054108ae017822a841f19ec10741a18bbe068202ec32b00b9) (q (ReplayFast.packedGroup 6 0x51202fc371002e00bc1ed880d0412005c1394047808e0ae402387f1008e0dc404a805307be003c0ae805f112a18bc08c8acb09ce031c0c48998808f003c33e85e702ba1bac02980950152011c1b880d5107202cc4c7882e81bf1c1c3c140d5808e089c3d840b3801e179c06a815c808f0f7c00785e702ba08cc10e87b3008e18c43fe81190f8a1ef427385f6808f093412f8255055a04ac09c87b5056e011c03e40a9812a014c1ef800f06e219f42f3815d015202cc37580a9107103562738b7c8167001c007867d0bce1464028882f017a25c401b875b10822ee412e40a987be026e00785e702ba1ff408c80c509c6139c0e54095801e0dc405a87f700de20cc007867d0bce057404a86eb110d0256007867d0a32014405b81c5034605f415e812880a70dc402988e9068208540e6406b959e0f0c1de4053801e02d403583df06e220cc425800f0cfa179c5dc8052804b0854114802480d70dc400780b500d620340ae800f0fee014c2f383df0cfa306a035c00f0cfa179c0ae86eb043a003c05a83df06e200fc5e8823300d500fe007803f000e219c42a86a300a60d4c0288519023d00fe007867d02ba221c4288051007e139c5ac406b8f9e00340544025869a1a8c03582b5026a0d4c09e86370049023e3078af10ca211442b3844e80c71604160831f03aa0e8a02dc60b00730574273898f00c9003e0078239024e016c03180390d0e003c06a801b023605743f8808f10922fcc04d820504ae02541f3409b85b20b2c13089d703ce03cc5248117022a103c04d80fa812b26f43ff85f718a1023e08d800f01aa00e400d812700b605745f98293102a139c2f48aa480c7003c11c811b024e003c01c80950b16047406a862b0fe22fcc16c829301e206ec095813900fa253c0be81c313821d6c03180a1011e06fc535852f0d02012c545856301fe0d440884095812a212201cc233001f049c08d805b02ba003c0c884ff04621ec4059884918520a4c510884109ca093c2e285d903d228b441f83df00721ffc2f18838816713fc1878225144220bc420829309ca174c44a83490529025608e830f04c501ee05580b30eb501de44a81e300f60a541428396801f049c08d805b02ba0a6c00787b105f20dc40cf86870ffa0c843de400f824e18ac08d805b02ba0c5c3f88095001e08141468261112a04b412280df03da07bc12180a101f61a040e0400f824e057402d811b062e1fc404a83710362001c18286870842095c3088a87137a09043fe875f0eca1da41e483d5107e20e436487330e56210402882e3001e12345b3815b00ee05cc26584c905d60b24180845108e502560038305061e084c3fe883900a2146434b89cd02f602540ea81b503310c5e17c831706e10c86190817a862f067c34387fd062e0c8627383198002182a18bc17b01890a6e093811b00b6057414d830f06e204d43d882f9833e00043ef429b823a098a0ddc29314b50526183814906fa0be2093c11b024e212c1858157909608c40dd880c824f049c08d821503b20a6c0ab8b2c824f046c186812706a50c460d8860a861708cc3e7417b83ba05ea17ec11d05590bd6118823485e708cc3d642b993461fc214fc49303950a76095829e850f2004003885a850b174c17a84e508c9098e15c8139024903c613182cb05b22fec0f3813901e1084e09382b883c70d2444a41338002311208fca030129046e017829d184a016c0ae813310662f440bb883304522cd425281910d5a214418e82d9075a047c08d83410bbe084a08dc28709ce067c51780a70e1a078c364888700a214640cc811b0345047e16c8229094a09c432383b1023e0a12099c35500b605741b6822b0f6d04a6099812900f90b4e0c0859f07962562152c9bd02b90a76017815d00b630941aa829d02ee20cc3db8899016e071451084e709fa2af401f42a392e223ba14ec89909ee20cc343800107890a6e16c804481930324587428586420e641ce82a508c9084e32087eb06420e641ce82a50509083642087951071070e106896b041506c60ae84f70361016e0e1805b0046016c0a081d8840b084c41841c3965a2d4c0a0805b805e016a002c379000a18d208dc567023504fe16c829a80b7016c44c81e1106602dc16c8bd1094a070c1cd813f054a0eea0e1c05b113207844198bd1184a02dc2528391040a1c2c23e8641027e0efa02dc83317a220cc0e18c2507f202dc16c80d903fe01d403d817d05460efc106805b05a62f7214dc17d0535070e612815d06820a7415d41b98372070a16ac5eb0bda0c7214ec833016e071405383ad079e0bcc44b82d5110e0bdc0f1818105390bce34289b885ab06a41bc85190b520d2411981ff0f6d0aee41982d517a10a1e0ee878083170dd40c5426985761f3a108c30705da0f320bdc30f067e084460e826881a3001c1438261008e1952011c293071e001c16c81310caa05f44d0820d02f607ac046819301a10016002802285a700b41d3415d82ba00bc449403384ee2c7c01942c18a5614a42c042478c3a2eda0aec15d108903c612380f100f90ab609c82fc853f04e403e429b85460832122c2cb053e09120e2c22b17a100960e281c1004a019a14bc38b161d07ce176839a81930cd419581f30202177c0648818852b0a4c16c839881931a8c064426b873e0b8443e86f480e7125407b834500e6) (ReplayFast.packedGroup 6 0x2e82007c00501761b5c1c381b300c5003600280970a1a05fc44a400b89420016017802d001a00141a0800f050e08c4005400f800a0874005c02d107d00160068005001e057400581fb005620cc01c84e7008e18ac11887f7063a0f5434f8c07007e225a023c005001e016c0008118807300ac006800b106607ec002800f0cfa179c1c982310fee0c740c080f08057002c00680390056011c048815d09ce0014007867d0bce1d2c118823a808f003c2f3802d075a0fc4118807e80730034005802b000e00140078231007220342ef8009004a06c4161880280730574029800f000a19f411880070bce00b421089510ffa1da43fd872b07f6027c03f83d508e100ae002800f0cfa014c015884b042a092c03480951092185c01c804705e22102023c00f02ba0e2430083f1018e21bc1e082eb08a229e44ae848e807300ac425821500d221242ef815d000a003c33e8025152e2102015c15d000e1fc427f800500562884420402b8072001c3f88005001e19f42f38053075a0e2430083f1018e21bc01583c100e22a1c228804315fa1d7c5cc895f0552139201cc005001e057400387f109fe179c55287fd07aa0832012c00707e21e5406380570f2628b2005c00b016e002c0068005001e19f42f38001043a00e44338025062100e656580050002026a005c8331856003400785e702ba001441787f1007200dc420838907e2028442585df042a01a41b8804706b220e40288afd00f605844b880c302e62b8439d873105f6070429c82e9167e002c072407b87e201ea050c00d10821fc4002800f0cfa179c0ae80530c1e108402380a106e214f412489ff0c5902861f88005015e0f9441c80510d2e27340a580a100f701ec566875a815f04640074047800a003c006867d0bce057437580468073057427e84e7008d003601c80b317a200140078001046208cc07787cf015e01140068c0706e103be4d180050002003c2f3815d154a1ff427381b1131e01ba059caef007300b441f8833000a003c3d88039042a08e4604806906e100e600281d90f620fa400785e7109608e43f88c09109200e412440698d46075a029c069045a01a400780050cfa05740998053000a1aec54d800f016607ec33e85e707260604077831d01e30b4c1d683d50f2e182a077c05317a201a2059c053016e01a602982b080b700bc44c405380d208e4034800507d2003c33e85e702ba016c4de862b000a014c1b883b70699016e034823900d208cc02d409f800a003c2288455064a200a02dc09f001e01a400283e90cfa179c08e87f1055a016c1d4409f813e20bc1138068813f08cc034c005001e01a404f80b3026a011400686010f9a246460340d584620a1a059c00f00d217bc0ae8005026a1f3c33b84e706321ec2034c09f072601a409a80448153104c41f4069813e0474002800f026a01a43d682ad07520adc40a409f826a0762016c005001e05741ca802d0bce19f41ef809f17d2014a04fc00507be003c33e85e705490256102815c811f04f427540478fe20a7c41c402d805a003c1ca800502ba0cbc023402d800a003c33b815d0bce0daa015c84109e22e8a002c02b001e001405a82bb027600ae002802d0d9600b40158005107e08cc10e82870f8500ce30786f70926023a016c02d05ea00ca034c2310f6100ce019800f0ce600b401585e702ba0014034837103b22894037809507c608cc02d8b2c812b150411787ad029e04c40da80ee80df1ef4119883880d3108c00786730c1e179c0ae84f70a7a18b412481d90ebe0f241f181510dbe1a842fb87ac806700b41348069046600ca034c02d04d20574150800e8067088c425402d828200ae01580050682003c05a802d07b6183c3398423106608ac053825f0d5d00b6007867b005600141a0815d0f7208aa015c00f000a02d40374005800a20640a0802b046a0012015c0050322268a002c005165e050400287f105e60016015800502820ac40a08051045a02dc43b81ff14d60cb41e34005800a00bc4198bd1000b0abc0158005001e05742f3867b09ee00b429e809503b201a4119877b0f6a09540f289150ebe1d9c373895f0e7e083c0898033028e15a424984a90f45025606881d8805b09a4119809480570014016809f005e20cc05b800f005e221c0ae815f0055027e0a0802d805a09a4002800f02ba179c33d84f701510256425821507ee10cc0b78b3f0c8d00b600785e7000a19d40ae853d0c1e07640348bd1046603443da825503ca24543ef875f079222bc37383890d4206044e080950b8a07a43c180a1005a066c00e83a6812b06044e0800f0faa1e8c12982770f06027c11e8161034d01a60ae84f7001e179c33a805f8036182a002c005132a017c002897680bf0ae4002c02f00be0014341405f80d20fe41b8805f0a3201444e6887705461de202fc069000a017c017802b110e003c339863b02b901a60028309046e00140374065805e01ba002c14106e21504007805f0c1e05742f3867300ca04ec1ae814f00d2001429c856708a209e432784e70ee22d64496801b04be2852032c05f012a1ec4032800f0ce605e2054c0930c15025602f800f0ce60dc40ae82330f7a076404a863b0f89025604a807102120fb41c4860112ce0ef406582b30c020e241f6865514b601d423e87830faa17141b140958212135c40a8299036a))) (q (q (ReplayFast.packedGroup 6 0x2740fe80250ce2179c0158c0500e500ae0fe85e7004a0024015403786b220e2000c06d02f201a41c980010176076c01281c302f6020401b887d01d901161ef8adb16f900b60068013007a00b4612403d935207da016c013001a001c01e8057020e015c0cf800700020114209802d01b62df40a0409b8d0e08c440182830fe9015e42580070fe200b441c8505000220fc1f0804510920eac62880c70ead00b60bc802d112900f603e8013001a015c0a0809b000e07ec083867d0bce000412f842112a21d9450580d507be029c4c2860b06620b1c0ad80db007a03fa04dc5e7000e000441f884b0fe220e41ef85051549015e009814100fa004c0068057000e041c33e80070002183c12f842108260f7c053827504620e0c2f1862e80af179c0068013000e000441f884b0fe2015c1ef8503075501f609a801280e7000406a4057800220fc20e83df0c1e19cc0bc83930176212407e884108aa037405c401380260192016c39301760d840524013802600b201fc5c503d6077c04d402d801a0e4c081819b03020664089819c802700340978102801b0034009802d03ae0784183801500d2076c01f8641084e07c2016c00d00260004173802587ee0562009c013001a07640a080b6801f01fc007401398520094000883f10960c1400680531072004c2608176804b30a40cc8001016a20cc00680bb012e014c0ec81a502de02f4026817f0262047c03e814d05ee0aac01683a306560394012402d8a8201fc145802c80a705a40ec403f81760df417680e5007d004e01e8012807f048402940398a820de403f85aa802700e42df80bb03ba06a40c2801280730c1c05d81dd035205c201bc407020100361da8c29001a076444a830706c2015a006c001001a0d0410d898310a200dc115402d8002066404b81af004a0674013832b037100360ec800d185100960b48001033206bc05e82e4801f03fc01381be80030004007810f004a02ac0eb8994804b00040ed81a7001e043c0168393002a00e402880bb03fa00940e1825b085610f4002809b00e6248449a80e9114900c61db82710379003e00081d7001e2962016c357031d003e000800f03ae2b2a007c1590ce207f418d81db002a096c0eb882f001e1fc2000c0310072050401681b3007e041c0d98001005a035c022803f01b61a1c0cf831881af00e41fd817501ee05b40db81b501ae1d5a02bc17f0311014e1088179029100fe01c81ad03ed00060008031807206cc016803103ee2e0a018c02d007206b45c14001836600b401c8007020e19cc0d9802d00a200e40128007072602ec02980570a7208c401f88030ebe257c0a0823106e2183c33983a9000228845b2845505fa163c0184057836600e4028802500a600b42f38007034e036c1188057100502ae00a80f90209011618781dd00fe074201fc5390156039448a853b007e1fd201cc1d900720e4c0228233021f005402881cd023a07a40c380f7021e0a5c26741cd8176076c0e68393036e1d6c0f580ec807300b40ec8039046600b201cc3090072268a0fec30d02b107e60fe87b280f701ec0bb41b3805a02dc0d981f9005a2ae4565821d06e206b442a8ad10281036e44f80db06e103361f280cc836700b402881b3159507e6577802c81b7227c06d400584d60012041c0830009063e0c7800480e701cc00241d183a20012058c0b1000904de09b8004832f065c00240818102001207ec0fd000907de100800483eb0dbc00240f981f200120d6c1ad000907be1288004810f021c00241ed84fa00120b6c16d0009025e04b8004825f04bc00241e78a9200120b4c16900090796136800483bf085c00241db840e00120ebc2cf000905660ac8004835f06bc00241d383ee00120e6c3450009072e168800481ef03dc00241c985fe00120e1c265000906f613f8004836b2f6c00241b384320012042c085000906c613d800482c7058c002408981120012076c0ed0009069e36b8004802b005400241858686001200cc1850009002e005801883470cec00240c1818200120cdc1f9000901b603680048333126400241898f1e001205dc0bb000905ee2bf800482f30e1c00241758a1e00120b9c1f5000905be286800482bf2994002403d807a00120aecbb10009053e5ab800482970c8c002414785de00120a2c2df000904e65d5800482672a9c0024131958a0012096c79b0009038607080048257288c002412991b20012067c0cf0009049e5138004823f3064002411d8442001208dcc0f0009045e3c58004822b26bc00241138b120012088cb4f000904365008004821318f400240ff854e001207dc8ab000903ce429800481e305d400240ef801625e2072c1d30009030e25d80048167144c00240af85b60012055c1c90009028616e8004813f0b84002409b897a001204ac495000901fe166800480f7145400240698bba0012031c2d70009016e28b800480b31ad400240518bc20012016c2b1005a014400285e100721fc401280531092140c4208c511096015e35e814080a700141c980bb0bc200f40ef81b3059a12d417b83450f4a21f43d480ab017e25fc208801080a31ec401c8b2c808f105c13381da807f00142f0838b021900e60028393025e0a3a016cbf30f6220bc0de8141060a20bc02c80050bc205a410c802b90720d64424400f806e210400788390a0a) (ReplayFast.packedGroup 6 0x7d422c8ac8801b0024003800f0ce60032007c371002e0c2a006c0010bd22b7c001806e8013001c004800b0282006a005cb1d000100260008371002e000c41c84f30282000442586730bd2017a003c001001217a4003800b06b2000c525400b80160002003c001001a00243478003000e22b43b0400d801200340ec80010bd20d6400180c4801b0004004800b8bd2000c01b4009801600240fe400b8012002c006800f00320a4c1878076801f000400180410bd2212c6318838801b003419c80090016003c61440118d0e042a007c001061e000c03d81e301150036001883907ca0032005c00f072a002c081400f800622b4006868b0012028c187810300fe000c03d8097029601640e5837e801b00042f4800310961efc41c4009800200340e38008801b0004004800f07be19f42f78003001a0104305400d80020f7c33e83950bde000c0068001000605dc03d8097028e01fc0ce8027039d003e0008009038e000400483df0cfa0e542f7800300160036288860a8017000c0bb807b012e051c00580f1033a0084130805500c20b92005c0030019002600085ef0006002445a867d02150026007800900220004001807110de001c005801d04620a2200ec001000601c4437801f0d3e0074478401f800622fc00ec6a30139002e00080030fe230440054011801e000c45680110205002e00a806900162d14424826f0d460d340d0824701910046000867d0ec20054001817700f61a8c11481a107ae16aa007c00f0152003c00480110002000c038886f003a230434f88f2803b00042888119008a115a008c00f134600040018511000217bc33e8003174220e2007c009000e004400780a2802300040018009000e22b4603400f80060024003817700f6007c0008051012e051c078807f03ea027c02a807916f100260048c29000217bc001867d001e042c45a400f800200540ed8031042a080c04b8089022e070403382fb0109003604b817700f6003a004c1d90012000433e85ef0006042c0624009800217bc001884b107203343df40038012009400481fd003a000c008800d004600240ac81db00d20fd40638601043e175c0408b988047000402e8c06801b0004004800d03ca018c03481db01c202040db89b105e20c0a00ec003002200240fe8009003a05643518018803b000400385e9001221243f88b4501de1a8c07a84f50b62039c42080c7112a082c0ea85a28023000c0b48c2880070024012800903fa0004001867d120a1d84004815900221a8c3e64011802a01a410a82330015000e0018102801b018c00a80690712033c0f6860107de10ac21e806b0056038c2ed812d005224da001c0630012016c008801d001a07e41198002803b079c02d8063019e0fbc215843d01c60e02008c01500d21a8c11481a102ba091c0164009801209cc00880098012050200cc23106e1004600480110027076401181028023000400c86750022004c3b086df0af5004e081803d0026097c01d8052802700043078013003219d400e85ef12ae1ffc3af801b12be08cc10e8033091e1ecc13b84510c0210a452d81110f05007600083c90ec1006600480390355004e008803d0846028a008c2f5000200d40488009003200f400e80430862004c4d1800908620e3c1ae801900c600f402d816302660c4c027804b08f604940db8397036a02b40088529024d010e1ae8051039205cc2ea838d015a068c15c401d8002002401a8091003200f400e843100260bcc1ae806300b61214189401d8002065c1b885690ce6183c1ae806300a207240b985d5071a02b400e81a300520c543f8812301e60d9c12f8836806b00241ae8197003200f41c480b1008600d40c889a3000217bc00d884909da092201ac0cf082e07b40288371006a004a021c35d071202c400c838f02ca064c171814301c604940f9403584661eb4000860f0cea097c581875f12be1bdc13b82331592076404a824f034602b2009cb0f0fe2039409340098026002402b884a8027004c01a800109ea28840214045800213d408c83d5008708c442040358002002401a80070d0e00f4210801310061fc41ea825f008620043178385014e0b6413a809b0c1a09840c640438002002401a80070026200c1ea8791154a00040f284e309da043403f8370806b30a40b48008802700240ab80090026000434385e907ea05a46148601018e010c09e84eb0bae2e64057804901d600a406184e3180a02a2009c3f5071204ac0098601018e2e64047401380020304614400984e6040c000803d0842002404886871232004c051840103b200d43d887c504be2a14318804514a60b640dd84ed0c2205dc3da8af517f6044406f403580021a1c2108233006a21041e88369070a282c4a18729106224f43b082cb08a205dc187808c801309cc081806d03b200f4210805b01461a1c482803b150a08cc0af81110f0607ac12787d505262c6c0ad80088077016c04b803b02222c6c04c875a80db076401e810307de07b4031806d022202b2036c051049e10a41488293081a0e9202bc169020d00e60598038807b04d40ec810300b6025c0ce817d053900b62e4802b8b9e175c04a8b3880270764006c16300b6025c088819d022a2c6c162817d0b921c1a004c25f06610006000800d002600f46124001801a004c016807d007a002400080db03f6)) (q (ReplayFast.packedGroup 4 0x1342754009805e000c0b380070d76002c03d8147036202f415f400780060ed2002c00500060d02002c02f0006206400580030fee001c004800b000600141fc843301a604e43ae8161029e01440aa816b0252054c0ff400981b20ed2003c001000620cc44c800d038a0f643ff80010006002c3fb8005076a07fc0068833038a0f6444c84f300f602f45ee8119027d00160018819005e000400285e906b20032002c00302ce00bc001800710661fdc44c835700120012003c0031032001a006c003001600043fb80c1110d001e017800b00061fdc16a800b000600040608011110d0016001807f002a001c084824705b21fac0028095010600fc07d400b80060192004c0010b1601ec028807f0296051c04b8145014207d42d1837f00ea01e2003c6830007001c0a08003000e004a001c003000e0502001c2f5000e05040068009000213b433d85e90006060a004c00d00121eb4049800a80130004006867b09da17a400180090c16024c0a887c28013003c0038025001a00241858001000e0fb41c480b100a219ec00180710c1e002c04981d90c02034433c89670f6a114422c80cb091e2b243b88137125a02b40238194801f001c09d400d800e05040008371000e15040018071001a024c45787bd0f5a0f8403d81d3012e1f0c0f78051047e) (ReplayFast.packedGroup 2 0x1780030d76000c0058005001200540348833000e076c04b8001038a0ed41e7800d110e0a040f08641067a062c0ff400d8016016c08d8086800300040028259000d00260008003000a001c44c868510661b940e24007805e000c35d8003001600240b38007017e07ac00581d301e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 6 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h80 h88 h90 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1347 28),(R Z2272 u124 124),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z341 7),Z4064,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1569,Z2472,Z3272⟩,⟨⟨Z652,Z4153,Z652,Z652⟩,Z1820,(R u60 Z2664 60),Z3658⟩,⟨Z952,Z2061,Z2853,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4008 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1400 28),Z2345,(R u121 Z3142 121)⟩,⟨⟨Z440,Z4086,Z440,Z440⟩,Z1595,Z2541,Z3304⟩,⟨(R u71 Z746 71),(R u37 Z1880 37),(R Z2699 u124 124),Z3722⟩,⟨(R Z1020 u92 92),Z2164,Z2906,Z3928⟩⟩,⟨⟨⟨Z141,(R Z4026 u90 90),Z141,Z141⟩,Z1489,Z2374,Z3205⟩,⟨⟨Z523,Z4112,Z523,Z523⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3341⟩,⟨(R u80 Z803 80),(R u37 Z1913 37),(R Z2778 u22 22),Z3791⟩,⟨(R Z1124 u88 88),Z2219,(R u121 Z2932 121),Z3950⟩⟩,⟨⟨⟨Z289,Z4044,Z289,Z289⟩,Z1528,Z2418,Z3255⟩,⟨⟨Z581,Z4133,Z581,Z581⟩,Z1758,Z2646,Z3568⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),Z2799,Z3874⟩,⟨(R Z1203 u22 22),(R u60 Z2237 60),(R u121 Z2980 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1387,(R u101 Z2310 101),(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4068,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1581,Z2482,(R u60 Z3277 60)⟩,⟨⟨(R u80 Z680 80),Z4160,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1842,Z2676,Z3691⟩,⟨Z961,(R u121 Z2093 121),Z2858,Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4012 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1405 28),Z2359,(R u121 Z3150 121)⟩,⟨⟨Z467,Z4094,Z467,Z467⟩,Z1603,(R Z2563 u58 58),(R Z3311 u124 124)⟩,⟨(R u80 Z785 80),(R u101 Z1891 101),(R u101 Z2729 101),Z3760⟩,⟨Z1050,Z2168,(R Z2910 u88 88),Z3938⟩⟩,⟨⟨⟨Z182,(R Z4030 u90 90),Z182,Z182⟩,Z1497,Z2378,Z3209⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,Z1726,Z2616,Z3375⟩,⟨(R u1 Z821 1),(R u101 Z1935 101),Z2784,Z3826⟩,⟨(R Z1128 u88 88),Z2223,(R u121 Z2936 121),Z3954⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4049,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1535,Z2434,Z3260⟩,⟨⟨(R u80 Z590 80),Z4138,(R u80 Z590 80),(R u80 Z590 80)⟩,Z1763,Z2650,Z3596⟩,⟨Z903,Z2025,Z2811,Z3878⟩,⟨(R u121 Z1276 121),(R u60 Z2242 60),(R u60 (R u57 Z3001 57) 60),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3999 u22 22) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1391 u92 92),(R u101 Z2320 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z4072,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1585,(R u57 Z2503 57),(R u60 Z3282 60)⟩,⟨Z703,Z1864,Z2683,Z3710⟩,⟨Z970,(R u121 Z2106 121),Z2880,Z3913⟩⟩,⟨⟨⟨Z88,(R Z4018 u90 90),Z88,Z88⟩,(R u60 (R u28 Z1409 28) 60),Z2366,(R Z3181 u58 58)⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,(R u28 Z1607 28),Z2586,Z3319⟩,⟨(R u80 Z794 80),(R u101 Z1898 101),(R u101 Z2740 101),Z3776⟩,⟨Z1056,Z2191,(R u57 Z2921 57),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z187,Z4035,Z187,Z187⟩,Z1503,Z2382,Z3233⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,Z1735,Z2624,Z3390⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z2791,Z3833⟩,⟨(R u71 Z1171 71),Z2227,(R u121 Z2940 121),Z3959⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4054,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1546,(R Z2458 u16 16),Z3264⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,Z1788,Z2654,Z3633⟩,⟨(R Z914 u90 90),Z2035,Z2834,Z3882⟩,⟨(R Z1282 u90 90),Z2253,(R u57 Z3011 57),(R Z3981 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4004 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 Z1396 28),Z2330,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z422 65),Z4077,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1590,(R u121 Z2525 121),Z3294⟩,⟨(R u80 (R u71 Z739 71) 80),Z1868,Z2692,Z3716⟩,⟨Z1012,(R Z2140 u58 58),Z2886,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2370,Z3192⟩,⟨⟨(R Z490 u90 90),Z4107,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1654 u88 88) u92 92),Z2590,Z3328⟩,⟨(R u80 Z798 80),Z1905,Z2753,Z3784⟩,⟨(R Z1075 u69 69),Z2201,(R u57 Z2928 57),Z3946⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,Z1512,Z2409,Z3246⟩,⟨⟨Z574,Z4129,Z574,Z574⟩,Z1753,Z2642,Z3505⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),Z2795,Z3861⟩,⟨(R Z1177 u88 88),(R u60 Z2231 60),(R u121 Z2944 121),Z3963⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4058,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1557,Z2462,Z3268⟩,⟨⟨Z638,Z4148,Z638,Z638⟩,Z1814,Z2659,Z3651⟩,⟨Z945,Z2054,Z2841,Z3886⟩,⟨(R Z1313 u58 58),Z2262,(R u121 Z3037 121),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1378,(R Z2273 u124 124),(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u7 Z344 7),Z4065,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1571,(R u80 Z2474 80),Z3274⟩,⟨⟨(R Z675 u16 16),Z4154,(R Z675 u16 16),(R Z675 u16 16)⟩,Z1824,(R u60 Z2665 60),Z3663⟩,⟨Z954,Z2064,Z2855,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4009 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u60 (R u28 Z1401 28) 60),Z2348,(R u121 Z3143 121)⟩,⟨⟨Z452,Z4088,Z452,Z452⟩,Z1597,Z2544,Z3305⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3756⟩,⟨(R (R Z1021 u88 88) u92 92),Z2165,(R Z2907 u88 88),Z3930⟩⟩,⟨⟨⟨Z162,(R Z4027 u90 90),Z162,Z162⟩,Z1494,Z2375,Z3206⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,(R u101 (R u65 Z1703 65) 101),Z2597,Z3352⟩,⟨(R u80 Z804 80),(R u101 Z1932 101),Z2780,Z3792⟩,⟨(R Z1125 u88 88),Z2220,(R u121 Z2933 121),Z3951⟩⟩,⟨⟨⟨Z290,Z4045,Z290,Z290⟩,Z1529,Z2420,Z3257⟩,⟨⟨(R u80 Z583 80),Z4134,(R u80 Z583 80),(R u80 Z583 80)⟩,Z1759,Z2647,Z3569⟩,⟨Z894,(R u101 (R u71 Z1999 71) 101),Z2800,Z3875⟩,⟨Z1235,(R u60 Z2239 60),(R (R Z2998 u90 90) u124 124),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1388 u92 92),(R u101 Z2311 101),(R (R u60 (R Z3073 u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z367 71),Z4069,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1582,Z2488,Z3278⟩,⟨⟨(R u80 Z682 80),Z4161,(R u80 Z682 80),(R u80 Z682 80)⟩,Z1843,Z2677,Z3696⟩,⟨Z964,(R u121 Z2096 121),Z2859,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4013 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1406 28),Z2361,Z3158⟩,⟨⟨Z470,Z4096,Z470,Z470⟩,Z1604,(R Z2565 u58 58),(R Z3313 u124 124)⟩,⟨(R u80 Z787 80),(R u101 Z1892 101),(R u101 Z2732 101),Z3762⟩,⟨Z1051,Z2169,(R Z2911 u88 88),Z3939⟩⟩,⟨⟨⟨Z183,(R Z4032 u90 90),Z183,Z183⟩,Z1498,Z2379,Z3210⟩,⟨⟨Z535,Z4119,Z535,Z535⟩,Z1728,Z2618,Z3382⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z2786,Z3827⟩,⟨(R u7 Z1148 7),Z2224,(R u121 Z2937 121),Z3955⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4050,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1540,Z2435,Z3261⟩,⟨⟨(R Z596 u92 92),Z4139,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1765,Z2651,Z3613⟩,⟨Z906,Z2028,Z2813,Z3879⟩,⟨(R u121 Z1277 121),(R u60 Z2243 60),(R u60 (R u57 Z3002 57) 60),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4000 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1392 u92 92),(R u101 Z2322 101),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z415 65),Z4073,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1586,(R u121 Z2516 121),(R u60 Z3283 60)⟩,⟨(R u7 Z720 7),Z1865,Z2685,Z3712⟩,⟨Z973,Z2112,Z2881,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4019 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u60 (R u28 Z1410 28) 60),Z2367,(R Z3184 u58 58)⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,(R u80 Z1635 80),Z2587,Z3321⟩,⟨(R u80 Z795 80),(R u101 Z1899 101),(R u101 Z2742 101),Z3778⟩,⟨Z1058,Z2193,(R u57 Z2923 57),Z3943⟩⟩,⟨⟨⟨Z188,Z4037,Z188,Z188⟩,Z1506,Z2385,Z3234⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,Z1749,Z2630,Z3458⟩,⟨(R u65 Z851 65),(R u101 Z1940 101),Z2792,Z3835⟩,⟨(R u71 Z1172 71),Z2228,(R u121 Z2941 121),Z3960⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1547 u90 90),(R Z2459 u16 16),(R u60 Z3265 60)⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,Z1791,(R u60 Z2655 60),Z3635⟩,⟨Z917,Z2049,Z2836,Z3883⟩,⟨(R u28 Z1299 28),Z2256,(R u57 Z3012 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4005 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 Z1397 28),Z2340,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1591,(R u121 Z2529 121),Z3298⟩,⟨(R u80 (R u71 Z740 71) 80),Z1869,(R Z2694 u124 124),Z3718⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z2141 u58 58),Z2887,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1447,Z2371,Z3193⟩,⟨⟨(R Z491 u90 90),Z4108,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2591,Z3333⟩,⟨(R u80 Z800 80),(R u37 Z1906 37),Z2754,Z3786⟩,⟨Z1120,Z2214,(R (R u57 Z2929 57) u58 58),Z3947⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4041,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1513,Z2411,Z3247⟩,⟨⟨Z576,Z4130,Z576,Z576⟩,Z1754,Z2643,Z3545⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),Z2796,Z3866⟩,⟨Z1189,(R u60 Z2233 60),(R u121 Z2945 121),Z3964⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1560,Z2463,(R u60 Z3269 60)⟩,⟨⟨(R Z647 u69 69),Z4149,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1817,Z2660,Z3652⟩,⟨Z947,Z2056,Z2843,Z3895⟩,⟨Z1341,Z2264,(R u121 Z3038 121),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1384,(R u101 Z2304 101),(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨(R u71 Z361 71),Z4066,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1572,(R u80 Z2476 80),(R u60 Z3275 60)⟩,⟨⟨(R Z678 u16 16),Z4157,(R Z678 u16 16),(R Z678 u16 16)⟩,Z1839,(R u60 Z2667 60),Z3665⟩,⟨Z956,(R u57 Z2067 57),Z2856,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4010 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u60 (R u28 Z1403 28) 60),Z2356,(R u121 Z3144 121)⟩,⟨⟨Z453,Z4090,Z453,Z453⟩,Z1598,Z2545,Z3306⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),(R u37 Z2712 37),Z3758⟩,⟨(R (R Z1022 u88 88) u92 92),Z2166,(R Z2908 u88 88),Z3932⟩⟩,⟨⟨⟨Z179,(R Z4028 u90 90),Z179,Z179⟩,Z1495,Z2376,Z3207⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,(R u101 (R u65 Z1704 65) 101),Z2600,Z3357⟩,⟨(R u80 Z805 80),(R u101 Z1933 101),Z2781,Z3811⟩,⟨(R Z1126 u88 88),Z2221,(R u121 Z2934 121),Z3952⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,Z1530,Z2430,Z3258⟩,⟨⟨(R u80 Z585 80),Z4135,(R u80 Z585 80),(R u80 Z585 80)⟩,Z1760,Z2648,Z3570⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),Z2802,Z3876⟩,⟨(R u57 Z1242 57),(R u60 Z2240 60),Z2999,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1389 u92 92),(R u101 Z2313 101),Z3105⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4070,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1583,(R u57 Z2490 57),Z3279⟩,⟨⟨(R u80 Z690 80),Z4164,(R u80 Z690 80),(R u80 Z690 80)⟩,Z1844,Z2679,Z3707⟩,⟨Z966,(R u121 Z2100 121),Z2862,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u60 (R u28 Z1407 28) 60),Z2362,(R Z3179 u58 58)⟩,⟨⟨Z473,Z4100,Z473,Z473⟩,Z1605,Z2577,(R Z3315 u124 124)⟩,⟨(R u80 Z790 80),(R u101 Z1895 101),(R u101 Z2734 101),Z3763⟩,⟨Z1053,Z2170,(R u57 Z2919 57),Z3940⟩⟩,⟨⟨⟨Z184,(R Z4033 u90 90),Z184,Z184⟩,Z1500,Z2380,Z3211⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,Z1729,Z2619,Z3384⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),Z2788,Z3829⟩,⟨(R u71 Z1167 71),Z2225,(R u121 Z2938 121),Z3956⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4052,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1541,Z2440,Z3262⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,Z1773,(R u60 Z2652 60),Z3620⟩,⟨Z909,Z2031,Z2815,Z3880⟩,⟨(R u121 Z1279 121),Z2250,(R u60 (R u57 Z3003 57) 60),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4001 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1393,Z2325,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1588,(R u121 Z2519 121),Z3292⟩,⟨(R u80 (R u71 Z733 71) 80),Z1866,Z2686,Z3713⟩,⟨Z999,Z2117,Z2884,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4020 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u60 (R u28 Z1412 28) 60),Z2368,Z3186⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1636,Z2588,Z3322⟩,⟨(R u80 Z796 80),(R u101 Z1901 101),(R u101 Z2745 101),Z3780⟩,⟨Z1062,Z2194,(R u57 Z2924 57),Z3944⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,Z1507,Z2388,Z3235⟩,⟨⟨Z546,Z4125,Z546,Z546⟩,Z1750,Z2639,Z3498⟩,⟨(R u65 Z853 65),(R u101 Z1941 101),Z2793,Z3840⟩,⟨(R u71 Z1174 71),(R u60 Z2229 60),(R u121 Z2942 121),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1549 u90 90),(R Z2460 u16 16),Z3266⟩,⟨⟨Z635,Z4146,Z635,Z635⟩,Z1799,(R u60 Z2656 60),Z3642⟩,⟨Z938,Z2051,Z2837,Z3884⟩,⟨(R u28 Z1300 28),Z2258,(R u57 Z3013 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4006 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u60 (R u28 Z1398 28) 60),Z2341,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z431 65),Z4080,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1592,(R u121 Z2532 121),Z3299⟩,⟨(R u71 Z742 71),Z1870,(R Z2697 u124 124),Z3719⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z2143 u58 58),Z2888,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1469,Z2372,Z3194⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,(R u37 (R u1 Z1672 1) 37),Z2592,Z3337⟩,⟨(R u80 Z801 80),(R u37 Z1908 37),Z2764,Z3787⟩,⟨Z1121,Z2217,(R u121 Z2930 121),Z3948⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,Z1516,Z2414,Z3251⟩,⟨⟨(R u80 Z577 80),Z4131,(R u80 Z577 80),(R u80 Z577 80)⟩,Z1755,Z2644,Z3551⟩,⟨Z873,(R u37 (R u7 Z1974 7) 37),Z2797,Z3868⟩,⟨Z1200,Z2234,(R u121 Z2977 121),Z3965⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1566,(R u80 Z2465 80),(R u60 Z3270 60)⟩,⟨⟨(R Z649 u69 69),Z4151,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1818,(R u60 Z2661 60),Z3654⟩,⟨Z948,Z2057,Z2847,Z3896⟩,⟨(R u28 Z1342 28),Z2267,(R u121 Z3039 121),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1385,(R u101 Z2307 101),(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4067,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1580,(R u80 Z2477 80),(R u60 Z3276 60)⟩,⟨⟨(R u80 Z679 80),Z4158,(R u80 Z679 80),(R u80 Z679 80)⟩,Z1840,Z2674,Z3670⟩,⟨Z958,(R u57 Z2070 57),Z2857,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u60 (R u28 Z1404 28) 60),Z2358,(R u121 Z3149 121)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,Z1600,(R Z2562 u58 58),Z3310⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),(R u37 Z2719 37),Z3759⟩,⟨Z1023,Z2167,(R Z2909 u88 88),Z3936⟩⟩,⟨⟨⟨Z181,(R Z4029 u90 90),Z181,Z181⟩,Z1496,Z2377,Z3208⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,Z1712,Z2615,Z3359⟩,⟨(R u80 Z808 80),(R u101 Z1934 101),Z2783,Z3813⟩,⟨Z1127,Z2222,(R u121 Z2935 121),Z3953⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4048,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1534,Z2432,Z3259⟩,⟨⟨Z587,Z4136,Z587,Z587⟩,Z1761,(R u60 Z2649 60),Z3589⟩,⟨Z902,Z2011,Z2806,Z3877⟩,⟨(R u121 Z1274 121),Z2241,(R u60 (R u57 Z3000 57) 60),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1390 u92 92),(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨⟨Z387,Z4071,Z387,Z387⟩,Z1584,(R u57 Z2493 57),(R u60 Z3281 60)⟩,⟨⟨(R u80 Z693 80),Z4167,(R u80 Z693 80),(R u80 Z693 80)⟩,Z1845,Z2680,Z3708⟩,⟨Z969,(R u121 Z2102 121),Z2865,Z3910⟩⟩,⟨⟨⟨Z87,(R Z4017 u90 90),Z87,Z87⟩,(R u28 Z1408 28),Z2365,(R Z3180 u58 58)⟩,⟨⟨Z477,Z4102,Z477,Z477⟩,Z1606,Z2580,(R Z3316 u124 124)⟩,⟨(R u80 Z791 80),(R u101 Z1896 101),(R u101 Z2736 101),Z3775⟩,⟨Z1054,Z2175,(R u57 Z2920 57),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z186,Z4034,Z186,Z186⟩,Z1501,Z2381,Z3232⟩,⟨⟨Z540,Z4121,Z540,Z540⟩,Z1734,Z2623,Z3385⟩,⟨(R u65 Z845 65),(R u101 Z1938 101),Z2790,Z3830⟩,⟨(R u71 Z1169 71),(R u60 Z2226 60),(R u121 Z2939 121),Z3958⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4053,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1542,Z2456,Z3263⟩,⟨⟨Z626,Z4142,Z626,Z626⟩,Z1787,Z2653,Z3632⟩,⟨(R Z911 u90 90),Z2033,Z2833,Z3881⟩,⟨(R u121 Z1280 121),Z2251,(R u57 Z3010 57),(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4002 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 Z1395 28),Z2329,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z421 65),Z4075,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1589,(R u121 Z2523 121),Z3293⟩,⟨(R u80 (R u71 Z736 71) 80),Z1867,Z2689,Z3715⟩,⟨Z1000,(R Z2138 u58 58),Z2885,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4021 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u60 (R u28 Z1413 28) 60),Z2369,Z3188⟩,⟨⟨(R Z487 u90 90),Z4106,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u80 Z1642 80),Z2589,Z3327⟩,⟨(R u80 Z797 80),(R u101 (R Z1904 u69 69) 101),Z2748,Z3782⟩,⟨Z1064,Z2195,(R u57 Z2926 57),Z3945⟩⟩,⟨⟨⟨Z190,Z4039,Z190,Z190⟩,Z1510,Z2392,Z3236⟩,⟨⟨(R u80 Z573 80),Z4128,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1752,Z2641,Z3500⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1962 7) 37),Z2794,Z3854⟩,⟨(R u71 Z1175 71),Z2230,(R u121 Z2943 121),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4057,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1553,(R Z2461 u16 16),Z3267⟩,⟨⟨Z637,Z4147,Z637,Z637⟩,Z1813,(R u60 Z2658 60),Z3645⟩,⟨Z944,Z2053,Z2839,Z3885⟩,⟨(R u28 Z1302 28),Z2260,(R u121 Z3036 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4007 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1399 28),Z2342,(R u121 Z3138 121)⟩,⟨⟨Z436,Z4083,Z436,Z436⟩,Z1594,Z2537,Z3300⟩,⟨(R u71 Z745 71),(R u37 Z1873 37),(R Z2698 u124 124),Z3721⟩,⟨(R Z1019 u88 88),Z2148,Z2896,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4025 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1470,Z2373,Z3203⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,(R u101 (R u65 Z1692 65) 101),Z2593,Z3339⟩,⟨(R u80 Z802 80),(R u37 Z1910 37),(R Z2777 u22 22),Z3789⟩,⟨(R Z1123 u88 88),Z2218,(R u121 Z2931 121),Z3949⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,Z1519,Z2415,Z3253⟩,⟨⟨(R u80 Z579 80),Z4132,(R u80 Z579 80),(R u80 Z579 80)⟩,Z1757,Z2645,Z3566⟩,⟨Z884,(R u101 (R u71 Z1988 71) 101),Z2798,Z3873⟩,⟨Z1201,(R u60 Z2235 60),(R u121 Z2978 121),Z3967⟩⟩,⟨⟨⟨Z334,Z4063,Z334,Z334⟩,Z1568,Z2466,(R u60 Z3271 60)⟩,⟨⟨(R Z651 u69 69),Z4152,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1819,(R u60 Z2662 60),Z3656⟩,⟨Z950,Z2059,Z2850,Z3898⟩,⟨(R u28 Z1344 28),(R Z2270 u124 124),(R u121 Z3040 121),Z3989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477551 ok2477551)
