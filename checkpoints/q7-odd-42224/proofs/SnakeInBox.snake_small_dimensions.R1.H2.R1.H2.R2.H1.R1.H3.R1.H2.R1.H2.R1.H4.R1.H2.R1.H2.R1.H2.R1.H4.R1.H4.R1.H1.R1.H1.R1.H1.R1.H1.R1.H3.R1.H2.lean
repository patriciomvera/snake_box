import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 126458065109076) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705591) (lf 57731273482279)) (node (node (lf 112710479126669) (lf 12080701492) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 876635) (lf 16040960177)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 103915460010125) (lf 990910679573102740) (lf 3457285)) (node (node (lf 972865490711134344) (lf 1695802) (lf 972865490711134344) (lf 972865490711134344)) (lf 1387141674136125460) (lf 53332555767837) (lf 3178801))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 15436071014) (lf 2886000675) (lf 2886000675)) (lf 106115624304816) (lf 1908841)) (node (node (lf 1695889) (lf 15033171975) (lf 1695889) (lf 1695889)) (lf 127005875364007) (lf 15906480325) (lf 8523817079)) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 118761685827734) (lf 3293455)) (node (node (lf 51131384569883) (lf 125357211287616) (lf 51131384569883) (lf 51131384569883)) (lf 11437512784544503578662) (lf 53332690034775) (lf 3473723))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 29139809902597) (lf 55530236715013) (lf 136904835915945)) (node (node (lf 11879456905) (lf 105563317338136) (lf 11879456905) (lf 11879456905)) (lf 97318121824393) (lf 53331750395977) (lf 16712007896)) (node (node (lf 100615582834835) (lf 12080070708) (lf 100615582834835) (lf 100615582834835)) (lf 26941055115281) (lf 66526426865737) (lf 3195163)) (node (node (lf 2214846491) (lf 15435874371) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 6510338081) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 99517145063557) (lf 98531217785703672605851654) (lf 1639370194860736556)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (lf 10994736881380318601250) (lf 51132995625029) (lf 211114689036352)) (node (node (lf 10330573011789929414664) (lf 13087719478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953460905) (lf 123709622493337) (lf 3309863)) (node (node (lf 18144022470681) (lf 14228774996) (lf 18144022470681) (lf 18144022470681)) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277151) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677893777) (lf 125358687682646) (lf 106113677893777) (lf 106113677893777)) (lf 69823216672799) (lf 108203214782563847118798886)) (node (node (lf 918820095555379332) (lf 1105978) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540137507) (lf 13826097346) (lf 130857723298000)) (node (node (lf 117110136283283) (lf 11274838056) (lf 117110136283283) (lf 117110136283283)) (lf 8707655931444491223180) (lf 52232641470487) (lf 3522821)) (node (node (lf 32437539397651) (lf 15301640250) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 12839366271999406604316) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 106115489988768) (lf 66527500755017)) (node (node (lf 1695903) (lf 15435874311) (lf 1695903) (lf 1695903)) (lf 26940786663461) (lf 15906480269) (lf 8523800679)) (node (node (lf 1237015) (lf 13087637548) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 48934106603593) (lf 3490067)) (node (node (lf 85837127663781805736230924) (lf 589891) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 93696104730988573316399126) (lf 69825498701855) (lf 3375425))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 55528894341157) (lf 55531042021381) (lf 16712016041)) (node (node (lf 14027202705) (lf 10201194520) (lf 14027202705) (lf 14027202705)) (lf 1044931881915957412) (lf 123709085556881) (lf 1810621)) (node (node (lf 118209782161559) (lf 12080185396) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 53332287234073) (lf 3391773)) (node (node (lf 4228112407) (lf 1032259) (lf 4228112407) (lf 4228112407)) (lf 35738222026797) (lf 123710025113761) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125906229502117) (lf 40136939708425) (lf 1941677)) (node (node (lf 46732801122323) (lf 13087506460) (lf 46732801122323) (lf 46732801122323)) (lf 1417261) (lf 12544200349672429731908) (lf 3195139)) (node (node (lf 84122774184073) (lf 116560447045686) (lf 84122774184073) (lf 84122774184073)) (lf 3691421747) (lf 1008925627905638552) (lf 3424553)) (node (node (lf 18143888220177) (lf 15034081376) (lf 18143888220177) (lf 18143888220177)) (lf 12685058221) (lf 13134568226422340206628) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 125359358771296) (lf 123705863905425) (lf 123705863905425)) (lf 105015575691422) (lf 131407277777063)) (node (node (lf 385041) (lf 589831) (lf 385041) (lf 385041)) (lf 88859811120685952352403462) (lf 7315497029) (lf 129757943038128)) (node (node (lf 99516071190661) (lf 13892911144) (lf 99516071190661) (lf 99516071190661)) (lf 1433647) (lf 103367511432038939215052822) (lf 3211529)) (node (node (lf 10404369013426501148690) (lf 12885450816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148048020) (lf 15101305037) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 811075) (lf 66527500738601)) (node (node (lf 2214731785) (lf 1032199) (lf 2214731785) (lf 2214731785)) (lf 10920940892388331929636) (lf 647239) (lf 7986798647)) (node (node (lf 30238650343447) (lf 116559775957036) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 66526963769431) (lf 3277079)) (node (node (lf 103914386137229) (lf 1695939) (lf 103914386137229) (lf 103914386137229)) (lf 12752183446) (lf 105784551419033653416149022) (lf 3547567))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 99517145063587) (lf 125907840311429) (lf 7449960547)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 1044931881915941000) (lf 5839167571) (lf 8523735103)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460911) (lf 103972048137830297584074776) (lf 3522845)) (node (node (lf 12819112095) (lf 14227767368) (lf 12819112095) (lf 12819112095)) (lf 33539064438813) (lf 1013431976714698912) (lf 3440973))) (node (node (node (lf 92919001325701) (lf 10200743943) (lf 92919001325701) (lf 92919001325701)) (lf 8412526040113757855906) (lf 99135754527523827993837576) (lf 130307497500845)) (node (node (lf 29138736029701) (lf 116558702215196) (lf 29138736029701) (lf 29138736029701)) (lf 59926403964941) (lf 12544200349672429617172) (lf 3260675)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 3959873587) (lf 6241869851) (lf 3195179)) (node (node (lf 53328528777233) (lf 15436734566) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 130307766132901) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238779502624) (lf 1071984270166769830)) (node (node (lf 9961593105864873607174) (lf 1695879) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059377319) (lf 14027432133) (lf 811091)) (node (node (lf 117108525670533) (lf 125355600674856) (lf 117108525670533) (lf 117108525670533)) (lf 7449485359) (lf 122609976533143) (lf 3162383)) (node (node (lf 18143888236557) (lf 13893107776) (lf 18143888236557) (lf 18143888236557)) (lf 30239992635415) (lf 14832803997) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 55528894275619) (lf 46734412161093) (lf 136904835916005)) (node (node (lf 82209907429036952849055752) (lf 94568200896536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10920940892388331913224) (lf 1695943) (lf 16712007896)) (node (node (lf 47832447049751) (lf 126455380754476) (lf 47832447049751) (lf 47832447049751)) (lf 26941189365801) (lf 66526426882073) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 15033172035) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33539064422427) (lf 122609909481630) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436579) (lf 1026937276495052932) (lf 1941613)) (node (node (lf 10134659219) (lf 10201579544) (lf 10134659219) (lf 10134659219)) (lf 58827831877675) (lf 5839151123) (lf 8523817025)) (node (node (lf 13745439023113) (lf 136351522422836) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766673) (lf 136904298930391) (lf 3522851)) (node (node (lf 12819095703) (lf 15435874376) (lf 12819095703) (lf 12819095703)) (lf 33538661785629) (lf 7181475939) (lf 3195219))) (node (node (node (lf 24740957921293) (lf 11274616839) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113757855876) (lf 745549) (lf 69826438291503)) (node (node (lf 46731190509573) (lf 126454307012636) (lf 46731190509573) (lf 46731190509573)) (lf 90673421238057828838834188) (lf 990910679573102740) (lf 3391749)) (node (node (lf 720660063086346376) (lf 548922) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840787) (lf 53332555817045) (lf 3440941)) (node (node (lf 53330676293657) (lf 1695870) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 127558718357668) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 136353669906516) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705583) (lf 61029942616103)) (node (node (lf 112711552868493) (lf 12214255623) (lf 112711552868493) (lf 112711552868493)) (lf 56628003282983) (lf 12175328519692063703106) (lf 16040927409)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 130304812884133) (lf 1761367) (lf 3482023)) (node (node (lf 972865490711117960) (lf 14227767354) (lf 972865490711117960) (lf 972865490711117960)) (lf 1387137825643986964) (lf 53332555702301) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 16644030584) (lf 6644097059) (lf 6644097059)) (lf 106115624304800) (lf 66527500755045)) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (lf 6715398561535624495238) (lf 13758931085) (lf 8121147495)) (node (node (lf 7822230220957885309074) (lf 100067101294636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 91277957943850287122169894) (lf 122060220711062) (lf 3326223)) (node (node (lf 85835946946058649289785356) (lf 126456722931776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11437512784544503578646) (lf 69825498701915) (lf 3506491))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 55528894308389) (lf 55531042086981) (lf 16712016101)) (node (node (lf 14026940553) (lf 10201096216) (lf 14026940553) (lf 14026940553)) (lf 128104984289447) (lf 53331750363153) (lf 16712007896)) (node (node (lf 118207768879251) (lf 105565196386356) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605713) (lf 48933972287513) (lf 3244315)) (node (node (lf 2214846487) (lf 15436636262) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 6510321697) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 125906229469349) (lf 98531217821735768159698950) (lf 1941733)) (node (node (lf 46730922074131) (lf 10469457948) (lf 46730922074131) (lf 46730922074131)) (lf 96218878664867) (lf 46734814781461) (lf 211114286383168)) (node (node (lf 10330573015638421454856) (lf 12214403126) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11879653521) (lf 136903762026649) (lf 3326247)) (node (node (lf 35736342749213) (lf 14362001487) (lf 35736342749213) (lf 35736342749213)) (lf 12953559213) (lf 1876069) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 108203214755541699262988326)) (node (node (lf 918828891648401540) (lf 12885426183) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540203047) (lf 1679437) (lf 130857723297968)) (node (node (lf 86321931657349) (lf 13087604776) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486540) (lf 103367511432038939215151174) (lf 3547567)) (node (node (lf 50031738724379) (lf 15435874362) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 123709890928845) (lf 3506485))) (node (node (node (lf 78582687194285503361908741) (lf 3539303) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11476967587) (lf 565315) (lf 66527500754985)) (node (node (lf 1695919) (lf 15436144742) (lf 1695919) (lf 1695919)) (lf 22542605918217) (lf 8707854109071898083468) (lf 8523800663)) (node (node (lf 17044108140563) (lf 11543314476) (lf 17044108140563) (lf 17044108140563)) (lf 16040468655) (lf 66526426882133) (lf 3162391)) (node (node (lf 88521223348365) (lf 1597512) (lf 88521223348365) (lf 88521223348365)) (lf 105015642742935) (lf 69825364451415) (lf 3408193))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 55528357404677) (lf 97926090784102505085681668) (lf 1117020816129425576)) (node (node (lf 7674638256168252833928) (lf 13892780056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560081976655523119240) (lf 14027432081) (lf 15906611389)) (node (node (lf 118209782145171) (lf 12080242740) (lf 118209782145171) (lf 118209782145171)) (lf 11879702701) (lf 66526963769369) (lf 3440925)) (node (node (lf 6375596055) (lf 1597566) (lf 6375596055) (lf 6375596055)) (lf 35738222026781) (lf 123709622460577) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 3178881) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692565637) (lf 99135754527527676485877828) (lf 15906480301)) (node (node (lf 15944596496389) (lf 10469572636) (lf 15944596496389) (lf 15944596496389)) (lf 26941055131661) (lf 12544200349672429731860) (lf 3219847)) (node (node (lf 119307280507029) (lf 117659958689846) (lf 119307280507029) (lf 119307280507029)) (lf 3959857203) (lf 1117012018962530456) (lf 3457321)) (node (node (lf 35736342732825) (lf 15301640271) (lf 35736342732825) (lf 35736342732825)) (lf 12685058205) (lf 13134550210374361710628) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 128108608413863)) (node (node (lf 647185) (lf 1105992) (lf 647185) (lf 647185)) (lf 96218610196643) (lf 5167947789) (lf 974947)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (lf 3288719403) (lf 122610110881991) (lf 3227913)) (node (node (lf 10604470418) (lf 13087801408) (lf 10604470418) (lf 10604470418)) (lf 103366241058964) (lf 123709890863261) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (lf 24741763391523) (lf 1614019) (lf 57731139051561)) (node (node (lf 3288473609) (lf 1106046) (lf 3288473609) (lf 3288473609)) (lf 89464347790445215167578120) (lf 778319) (lf 7986667575)) (node (node (lf 47830836387863) (lf 117659287601196) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 53332287348761) (lf 3326231)) (node (node (lf 121508719730837) (lf 14227767363) (lf 121508719730837) (lf 121508719730837)) (lf 12282282134) (lf 105785658228184424664121374) (lf 3227973))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 13745036271621) (lf 13745036271621)) (lf 125905424130211) (lf 125908377182341) (lf 7449960491)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 1400875) (lf 6107603027) (lf 8523604031)) (node (node (lf 7896026205551489900678) (lf 123157382692916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751766697) (lf 123709622509781) (lf 3359011)) (node (node (lf 14966595743) (lf 14362001480) (lf 14966595743) (lf 14966595743)) (lf 35738221977645) (lf 1013431976446263456) (lf 3178833))) (node (node (node (lf 92919001391241) (lf 10201653272) (lf 92919001391241) (lf 92919001391241)) (lf 8412490009117514285188) (lf 99135754527527676485877768) (lf 15906480301)) (node (node (lf 46730922074117) (lf 117658213859356) (lf 46730922074117) (lf 46730922074117)) (lf 90671650296583557193433100) (lf 121510599237781) (lf 3285391)) (node (node (lf 88520954912905) (lf 136351656640566) (lf 88520954912905) (lf 88520954912905)) (lf 3691405347) (lf 6107586587) (lf 3260715)) (node (node (lf 53330676293661) (lf 16643981391) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 128108474179749) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 136354743648356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691421873) (lf 127558852591782)) (node (node (lf 1187975) (lf 14227767303) (lf 1187975) (lf 1187975)) (lf 127005338443943) (lf 14832771277) (lf 811059)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 3154468903) (lf 122060287959238) (lf 3211535)) (node (node (lf 51129505521691) (lf 116561118134336) (lf 51129505521691) (lf 51129505521691)) (lf 34638307581975) (lf 14832738461) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 55530505183301) (lf 128108608659625)) (node (node (lf 10805715085) (lf 98966247473176) (lf 10805715085) (lf 10805715085)) (lf 97318121824421) (lf 1827023) (lf 2040040)) (node (node (lf 84022336846697872777953286) (lf 136350985551916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416622125) (lf 53332287332425) (lf 3473689)) (node (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 34638576050203) (lf 1843297) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 99517413531813) (lf 1630279) (lf 59930565189677)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 58827831861283) (lf 102157552558725185994768402) (lf 8523620417)) (node (node (lf 18143619751945) (lf 12080627764) (lf 18143619751945) (lf 18143619751945)) (lf 12953460909) (lf 123709622509721) (lf 3211559)) (node (node (lf 14966579351) (lf 16643981384) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 6778806307) (lf 3227987))) (node (node (node (lf 24740957888517) (lf 11275395112) (lf 24740957888517) (lf 24740957888517)) (lf 1368103) (lf 876621) (lf 13503516619794991923246)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (lf 90673421238059478307602444) (lf 120960776315028) (lf 3416479)) (node (node (lf 7969714099905612644488) (lf 1597498) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 53332555816989) (lf 3457325)) (node (node (lf 106113677910173) (lf 117661971955796) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 129757741613220) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 14228111444) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 61029808365607)) (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 1695949) (lf 15906709681)) (node (node (lf 99516339626131) (lf 11274764328) (lf 99516339626131) (lf 99516339626131)) (lf 6936768500368374268044) (lf 48934106587159) (lf 3490053)) (node (node (lf 1269787) (lf 14362001466) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 51132995575837) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (lf 6644129827) (lf 869299194305052832) (lf 57731273498697)) (node (node (lf 1433735) (lf 15301640199) (lf 1433735) (lf 1433735)) (lf 8486285992611741450374) (lf 15906611405) (lf 8121147479)) (node (node (lf 7822230220957683957892) (lf 11543199788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702699) (lf 1777753) (lf 3490065)) (node (node (lf 85837127663781805736280084) (lf 136352327729216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437512780695877238806) (lf 69825498701911) (lf 3522875))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (lf 55528088969221) (lf 46734412128261) (lf 15638241449)) (node (node (lf 11879587985) (lf 13087473688) (lf 11879587985) (lf 11879587985)) (lf 128104984289445) (lf 12396644407632502292496) (lf 1941725)) (node (node (lf 100615985504407) (lf 12080144436) (lf 100615985504407) (lf 100615985504407)) (lf 35737416572945) (lf 66526426865689) (lf 3277083)) (node (node (lf 4228128799) (lf 16643981379) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 6510223393) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 963883583311200390) (lf 15906676941)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 11678351531) (lf 48933972254741) (lf 3162371)) (node (node (lf 10330573015638421438472) (lf 12214460470) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12953460881) (lf 136904298930329) (lf 3375401)) (node (node (lf 35736342749209) (lf 14362992726) (lf 35736342749209) (lf 35736342749209)) (lf 12953559197) (lf 57731139264581) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 136353804124246) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 108203214782563847118569510)) (node (node (lf 918828892453707908) (lf 12886007872) (lf 918828892453707908) (lf 918828892453707908)) (lf 88858040197222780681601030) (lf 7315529805) (lf 130857723101360)) (node (node (lf 99516339658901) (lf 11274879016) (lf 99516339658901) (lf 99516339658901)) (lf 8707709974640019669132) (lf 103367511432038939215151126) (lf 3383707)) (node (node (lf 10404224882845128286226) (lf 16643981370) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12617949348) (lf 15101305045) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (lf 11476983971) (lf 581699) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 16643981319) (lf 927837191354318982) (lf 927837191354318982)) (lf 26940786663433) (lf 1695823) (lf 8523800631)) (node (node (lf 30238247673875) (lf 11543371820) (lf 30238247673875) (lf 30238247673875)) (lf 12819226795) (lf 48934106603545) (lf 3211543)) (node (node (lf 103914654638229) (lf 1695811) (lf 103914654638229) (lf 103914654638229)) (lf 104465886920854) (lf 52232909938719) (lf 3440961))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 55528894275589) (lf 125908377247941) (lf 7449976939)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 1044928033423917192) (lf 15101206673) (lf 15839494332)) (node (node (lf 118209782210711) (lf 13893009460) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 66526426767385) (lf 3473693)) (node (node (lf 10805829787) (lf 647240) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 1013431976714764496) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 3211649) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 99135164195684672269221896) (lf 15906676941)) (node (node (lf 29139004497941) (lf 10469629980) (lf 29139004497941) (lf 29139004497941)) (lf 59926672416811) (lf 12544182333624451366932) (lf 3227907)) (node (node (lf 88520954929289) (lf 123157516910646) (lf 88520954929289) (lf 88520954929289)) (lf 3557187619) (lf 1117015867454570648) (lf 3506473)) (node (node (lf 53328528777241) (lf 15302516836) (lf 53328528777241) (lf 53328528777241)) (lf 12684992669) (lf 13134568224772871192612) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 136354475212896) (lf 123708011454609) (lf 123708011454609)) (lf 4362592305) (lf 130857454854342)) (node (node (lf 647199) (lf 1695751) (lf 647199) (lf 647199)) (lf 100616656707747) (lf 7315628109) (lf 974931)) (node (node (lf 117110136316053) (lf 117659019165736) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 122610110881943) (lf 3293449)) (node (node (lf 1286173) (lf 12885491776) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 15101304989) (lf 3473719))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 55528088969251) (lf 1630403) (lf 66527500509225)) (node (node (lf 5435957257) (lf 85772107743256) (lf 5435957257) (lf 5435957257)) (lf 10920940888539839889416) (lf 909391) (lf 2039929)) (node (node (lf 47832447000599) (lf 123156845821996) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 66526426882121) (lf 3375385)) (node (node (lf 8117288054694580748428) (lf 14228676692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104465886920854) (lf 123710025162911) (lf 3211591))) (node (node (node (lf 22541129293829) (lf 3506553) (lf 22541129293829) (lf 22541129293829)) (lf 99517413499043) (lf 954875284410613892) (lf 7181459499)) (node (node (lf 5570224147) (lf 126454038577176) (lf 5570224147) (lf 5570224147)) (lf 32438747504683) (lf 5704933395) (lf 14093884494345342271550)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 97318390276241) (lf 136903762043093) (lf 3391779)) (node (node (lf 12819095707) (lf 15033172040) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 1013430876934635680) (lf 3211601))) (node (node (node (lf 684626317392527492) (lf 10469212167) (lf 684626317392527492) (lf 684626317392527492)) (lf 8412526037914533249156) (lf 99135754527527676485861384) (lf 1957999)) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (lf 90673421238059478307651620) (lf 119311307415701) (lf 3326211)) (node (node (lf 119307817394325) (lf 12214845494) (lf 119307817394325) (lf 119307817394325)) (lf 3691405331) (lf 12765570287955625000986) (lf 3375405)) (node (node (lf 35736342700049) (lf 16644694136) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956091) (lf 129757943210180) (lf 3178841)))) (node (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (lf 106115691421857) (lf 1071984270166769830)) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (lf 127005875314855) (lf 15906513101) (lf 679987)) (node (node (lf 117110136283269) (lf 136350717116456) (lf 117110136283269) (lf 117110136283269)) (lf 4228243495) (lf 999917878962077846) (lf 3244303)) (node (node (lf 15944730714125) (lf 117660629778496) (lf 15944730714125) (lf 15944730714125)) (lf 65424633159703) (lf 1008927826794610844) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 55531042054213) (lf 16712016103)) (node (node (lf 11879456909) (lf 100065759117336) (lf 11879456909) (lf 11879456909)) (lf 92919941079177) (lf 1958095) (lf 2040024)) (node (node (lf 84023517438318590189256710) (lf 11543756844) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416622121) (lf 66526963769429) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 15301640259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11584834534455804051498) (lf 53332690051153) (lf 3375433))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552453) (lf 56630687899719) (lf 59930162339885)) (node (node (lf 84672462880915) (lf 94568469331996) (lf 84672462880915) (lf 84672462880915)) (lf 10994520702001000833058) (lf 1744981) (lf 8120967233)) (node (node (lf 84628054144109948558278664) (lf 12214288438) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11879686289) (lf 136903762043033) (lf 3227943)) (node (node (lf 14966841503) (lf 1032264) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 7181492323) (lf 3375445))) (node (node (node (lf 42334217805837) (lf 11543830572) (lf 42334217805837) (lf 42334217805837)) (lf 30239321546787) (lf 745551) (lf 16040911023)) (node (node (lf 46732801122309) (lf 10470015004) (lf 46732801122309) (lf 46732801122309)) (lf 103915728511141) (lf 118761551593620) (lf 3424517)) (node (node (lf 972865490711134356) (lf 589882) (lf 972865490711134356) (lf 972865490711134356)) (lf 11363464594523139899412) (lf 51133398294557) (lf 3522861)) (node (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148527) (lf 1062977070777794724) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 123159664394326) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672815) (lf 108203214782563847118798918)) (node (node (lf 774704907479523460) (lf 475143) (lf 774704907479523460) (lf 774704907479523460)) (lf 30239724199971) (lf 1679555) (lf 15638077617)) (node (node (lf 117108525670547) (lf 105564391079976) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486564) (lf 52232775720983) (lf 3514795)) (node (node (lf 32437673631771) (lf 15033172026) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136010772) (lf 12839366271999406669900) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 87650737709102135901454371) (lf 106115624206496) (lf 57731273498665)) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 14832738445) (lf 8121147447)) (node (node (lf 7822230220957885309060) (lf 105564659515436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702695) (lf 53332287348821) (lf 3391763)) (node (node (lf 85837127663780156267462668) (lf 12885934144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11437512784544503480342) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (lf 29140078338053) (lf 55530505150469) (lf 136904835899561)) (node (node (lf 14027071633) (lf 10201137176) (lf 14027071633) (lf 14027071633)) (lf 792726454291169416) (lf 15101206733) (lf 1941693)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (lf 11215841098488869093392) (lf 66526963769417) (lf 3326235)) (node (node (lf 2080595991) (lf 16644595832) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 123710025179297) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517413499013) (lf 1035941177349128326) (lf 1941709)) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (lf 11678343330) (lf 51132995510293) (lf 3187075)) (node (node (lf 88520954929301) (lf 13893025846) (lf 88520954929301) (lf 88520954929301)) (lf 7084346957107568115856) (lf 1117015867454570708) (lf 3408169)) (node (node (lf 53328528793625) (lf 15033172047) (lf 53328528793625) (lf 53328528793625)) (lf 103915996946589) (lf 13134568226422340206660) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 14362329174) (lf 106113677861009) (lf 106113677861009)) (lf 105565935485086) (lf 131407277777095)) (node (node (lf 253969) (lf 1597575) (lf 253969) (lf 253969)) (lf 88859811084653856798556166) (lf 6241755205) (lf 130857454665904)) (node (node (lf 117108525703317) (lf 11274936360) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488437388) (lf 103367511405016791359471638) (lf 3178761)) (node (node (lf 10404368998033204142098) (lf 1032250) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12617949332) (lf 123709890928797) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 93469629776035) (lf 680003) (lf 66527500738633)) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (lf 10920688686960707141640) (lf 663631) (lf 7986798679)) (node (node (lf 47830433718291) (lf 13892943916) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 53332287348809) (lf 3227927)) (node (node (lf 121506840682645) (lf 1597519) (lf 121506840682645) (lf 121506840682645)) (lf 12752183462) (lf 69825364418591) (lf 3522881))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 95119098552483) (lf 117111747289221) (lf 7315742763)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 1044931881915957384) (lf 1008921229322190992) (lf 8523735135)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879702697) (lf 103971162662587912732344344) (lf 3490077)) (node (node (lf 10805829783) (lf 1695816) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 1013431976714764448) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 3277185) (lf 92918464454789) (lf 92918464454789)) (lf 6641602578041397330052) (lf 99135754491495030974873608) (lf 15906676909)) (node (node (lf 46731190542357) (lf 13892812828) (lf 46731190542357) (lf 46731190542357)) (lf 59926403964965) (lf 12544200348022960848916) (lf 3252619)) (node (node (lf 119307817394327) (lf 125356540198966) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 6376104027) (lf 3522857)) (node (node (lf 35736342732817) (lf 15435874383) (lf 35736342732817) (lf 35736342732817)) (lf 864795044384964764) (lf 13134568226422339960868) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 7084274890716363292816) (lf 15033417824) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362477601) (lf 130857454854310)) (node (node (lf 647215) (lf 1105999) (lf 647215) (lf 647215)) (lf 127004935774371) (lf 100344827939109294114897932) (lf 974899)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 4228259887) (lf 119311441649815) (lf 3178765)) (node (node (lf 18143888236565) (lf 12885549120) (lf 18143888236565) (lf 18143888236565)) (lf 34638307680279) (lf 14832804045) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 55528357404707) (lf 1613893) (lf 15638257893)) (node (node (lf 5436088337) (lf 92369177608216) (lf 5436088337) (lf 5436088337)) (lf 10920940892388331929608) (lf 1712335) (lf 1693419988264484952)) (node (node (lf 47832446984211) (lf 125355869110316) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 48934106505241) (lf 3408153)) (node (node (lf 8117414157133615939732) (lf 14362894422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104465886920854) (lf 123160269275294) (lf 3227975))) (node (node (node (lf 40133315338245) (lf 3539321) (lf 40133315338245) (lf 40133315338245)) (lf 125905692565667) (lf 1026932878448541828) (lf 13355938164705535475754)) (node (node (lf 82814444134824463330082835) (lf 136349643374616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438613270563) (lf 6107619411) (lf 8523817057)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 11879686313) (lf 119311441764505) (lf 3457315)) (node (node (lf 14966579355) (lf 15301640264) (lf 14966579355) (lf 14966579355)) (lf 35738221912093) (lf 6913040483) (lf 3342673))) (node (node (node (lf 756683911430455428) (lf 10470088732) (lf 756683911430455428) (lf 756683911430455428)) (lf 8412526040113556504708) (lf 647245) (lf 69826438324327)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 90673421238059478307651596) (lf 120960776315076) (lf 3350935)) (node (node (lf 119307280490633) (lf 12885426234) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 1810525) (lf 3391789)) (node (node (lf 53328528744465) (lf 1032271) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956087) (lf 129757943210148) (lf 3227993)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 106115557105825) (lf 130857387475110)) (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 14832738501) (lf 1666396739890462770)) (node (node (lf 6641530511650192507012) (lf 11275321384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 122060287959190) (lf 3260687)) (node (node (lf 51129237069845) (lf 123158187999296) (lf 51129237069845) (lf 51129237069845)) (lf 11437260579116744491030) (lf 1826911) (lf 3440955))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 55528357437477) (lf 46734143692805) (lf 15638257833)) (node (node (lf 10805715081) (lf 10201022488) (lf 10805715081) (lf 10805715081)) (lf 128104447402149) (lf 1712209) (lf 16712007896)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416605737) (lf 53332287332377) (lf 3522841)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 6510338141) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 98530627489893313900199942) (lf 1639370194860933196)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 10994736874783114616866) (lf 48933972369477) (lf 211114689232960)) (node (node (lf 10330573015638421454868) (lf 105565330604086) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751733905) (lf 136904298930389) (lf 3260711)) (node (node (lf 1318945) (lf 14227767375) (lf 1318945) (lf 1318945)) (lf 12953559221) (lf 6913024035) (lf 3391829))) (node (node (node (lf 9887797112474236461060) (lf 12080021511) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56627600613411) (lf 876623) (lf 131407076245678)) (node (node (lf 86321931657363) (lf 94569274638376) (lf 86321931657363) (lf 86321931657363)) (lf 103915728511117) (lf 120960574849172) (lf 3449251)) (node (node (lf 972861642219094152) (lf 647226) (lf 972861642219094152) (lf 972861642219094152)) (lf 1387141674136125476) (lf 53332555767885) (lf 3359023)) (node (node (lf 106113677910169) (lf 125358553464916) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 1892455) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440b881b0df61c0c3d587e308320f2c0d082dd09de1dc426886eb0e5a04f2551c995129224ac4dac35304b60b1a1cec09100aa25ec047805315920e641ce8025004e001400180010f061e243868703107e206c2f6864f05be1dc4375872d0dbe04f24bdc0050002175c2ec828f05be1f643ad485f8dfe1d2c0d445098df6213435b43b985c2023c048805300aa2b241cc839b016602c40128023004214243fa885f11fe246448383830f0e1bfc3a583b90aee19bc444c3e30d990ee60d483b912091fd61ea87f506fa21b651887aa90d7040c0bf485f8a120b84047809100a601545648399073609ec05980b100ae0094011805107061e1437d87ab0fea1ffe4ca89d712560d4c12f82c68feb0f5420c47d990b61dc23bac66f0bed142602a8057121a0b8402b85088ee713b42c3ca3f109914264a48509125614161f4838c89030f6c55142e185c20f4402b897c88f30244002877109022b32170c12904f6023c048805300aa2b241cd83990002000c282813d05c20e7405980b100ae024c012802300420144003800508f210643d487ab0e1a1bec41f87490eee1e140d482fb06fa15c43278acd09061bac3e3875b0dce0a3c3ff882f0cbe175c36f85870dba180c463475f936a007236fc4d10d3d180e4a48ad913a114264a4826313ad11e613d808f0122014c02a8ac907360e6400080030a0a04f4170839d016602c404980250046009c0108007000a11e41be8acb0f061e1c3c487c70f921c3437f87030dce1bac41f885f0ef2206c417886b0eb60bec147864f0cbe175c2f5869f0c06188c28486d50dbd140644e89e1015911e6094827b00a601540c2805700a211e446389491356224c486899513a20d8408a82c701ba28b223cc05500020244002827b011e014c564839b0732000c282813d05c20084013802300ae02c423c8571159a1bac3ad828f10da0e742c084d10a02175c34f883f0e1a1f74276852b0dc51d3617d85ed0ef21cae42888188a9f25ec444801c8a032524486899513ae11ee1ef8263071911e60d4874b0dfe1f8437089491356224c48689950ebe2742170c0b30162015402b80530122023c01280230042014400f8005000611e423d850107a206441708745106e1dca280c72b0df61eac20c850106fa1e1c37f874b0ef2153a395c7490eee153e0d4849505f51406245872b05f61dec381874d035215dc2c185850a9e178c280475f87be2a62280c8c7129226ac4ea89d108ae158408a85008e5719742a74505811e0244029805515920e6405980b1012600940118021000e001400180010e561cb439787310dce1bac37786f30e821dc43e487d9100e1d7c1478acb0902064456683d1011e0244029805515920e6c05980b100ae0094011802100a214140d487490e9a1bec38187ab0ef6106417d865d04f6153e2a78605921a19144eb454f8a9e1812370c4d109dd18164a189010c030d84167454f921a2b544eb450590d61fd4047809100a601545648399073a0e6c05980b100ae024c012802100a2001c00184950b06161417d87750eee1c3437d883f10be1eac42684190a9e136c28485050c021b543018ace8c0321ac370454f84f62b442d8854f0d3e175c30286010daa1adc56b4ad995b2158c4ed4ad795ae24344eb864713b52b6608a817e95af2874486894915ab098c1664ad386c21a3a568cad10a0e1a7c30286d50dc12b4634f8601159f1adc37144818902062c1704acd8f921d04049808f000e000c0c882d909052b2e1ec837d0f0e1bfc3a5877903520bec24a85710c9e120a564c0050006000409d828d0e6220dc3af4ac78c8e1b0a52ec3f314b92b1633685fb1587127c3664ac194b21d9255fc5550d792af61d1815f15771e3c430873495730264241871b10b61f2255bc3af076607640a84ab58c861ae2559c4a10d992ac62af8aaa955f1b6c4ee4aad82520372555c58d09f52aa631c86ba954f158c35f4aa582120e3a551c2690719209642888249543045454fc3df071d2a762c6856109f51e6638587989537218442f4a99871a0e3c0848a2c952f0964136801c8f2721443c94865889a12223f6c86510a21fb254ac663089a17d2549c2850c112a4629c89d28f1b1c2c3c64a8f82c22a363c28a8b90ba1cda544ca690f152a1e08184fa950b08440564a83907e1a7a540c2310bed29fe1b081ff084d29f61f983a280d70264035871910b21c3a53dc11b072529e63dd872381321bdc3914a7784760dfa53ac24906fd29ce1018215015929c63c686b70e16215a537c43709d929b606f838e94d7090c1bf4a698e0e1f92533c5250ab213ac532c4d113a508ae187830b04560b9a531c5630d79298652c884a94bf0f7c210482190c2208252ec6b1067e0a1420c83a114b71ea452cc8610f1d295e00e82a501b20eca52ac00d002e09ca529c6490d75294642887ac949f06a40d2807b0312061c526c00901321ba442d871a94970024524c6ef0dd9291e3c48a45907a206a521c36907011ebe20c870b0f5d29062cb8488947f21743ef4a3d8b22122251dc0df072528e600484830dda21243e54a378dfe1e1a51ac85d109928ce4268a3190ba1e123c0c71910b21e02517c20b03fa02b2516c25104c20072515c63f053a0b3a514c38d071e0984513c101003928962cd84888a632894298854713a52896503853513a9) (ReplayFast.packedGroup 6 0x27444e984d115322c8e54484ec9643175c2f5881b0e061e2454cc00700a6023c0128023000600041c38383078e0da454c818c963f285436d8a22869f0d3c1674b1d821e166427d4b1b95120e12003c05500ae001c4864b198bd6206c3818789070d2c5e1f187fe962b0954282474990ba1d22436c86d070d001e02b8053000e231a56ac3e9154719a4366460586ae2a8a23cc5cd0baa074c10b41918db22362003c00700aa015c0128023004e11e41ea8b150322276c1c387890e06206c3028b0315a9064658a8621000e11e41ea80b100ae014c04780250046009c01080030002191c32089d70322276258ac057000e11e405880250046009c0108aa713b61b644ee4aa787aa2c5455389d0962b2ba44ea8b138aca1b0a0c8c5d70bd6206440d86ff0e061d2c3c481a9070a15c41b4836b03222a66566813a88f3015c23c894890bf1cc43dcc8370f7111e602b889310be001c0c2812900ae02bc028801f1356273c11689d10dba2754149847912560fa45144293830205fc1008101015a007451682928ef31c0c429429385260b1c192822e845b045454c822d072111e600383d70a4a015c05980b100a6023c0128023004e008400180010dba27542ad89d309a213b43ef87e10df61bfc3d5874b0ef206a4179858508f21bac396813b12fa2c461f98418961f0d3c0564acf84c62b6242fc05710be19244ed486b84b6141242fc0570d76276a003c05700a6001c463422d945a0e2406e400780ae001c4ca40918f1a0e0a003c0070122065409480b100ae02bc0128023004e0084028801f06a626ac4e78893045a252443589db10be2744567896315fa02b40ff8179020600741278295058d2b3e353836907061e0c386878f07420fc41f1842090bf224c4e7835310be1884567896315fa02b40ff8b0e959f1a9c1b4838307761e144ea86fb042621340c085250d6d217e44989cf06a60b44167825f13ae2b3c05681ff10be06044ea85250ab6274c26884ed0fc61f94381870710361e2c58189d9053a258c586c36907052c0e2eb86230bd52b3e577829b12c62c344ec486b80ae007c02880af032a26ac449822d129204a4012802710d61884323864113ae27642eb85eb10361c0c3f189b513aa2b3c53189d0936b084c2b2818090d7015c44989ab06a604a4028801f05a2093c00e89b513a2158c43549b580ae007c02880af032a26ac449822d1292273c09480b1004a008c0138021136a02b40ff81810aca27545748a27879e25f24dac05106a60b44167833306621a2c1818420845b0d4c4da825b07b62c0c1c5822d144d2c3e2068426961b0da42eb862316170e0c584ca470bd52c161e7898695a30dac4c3485f90be2b4458283cf0fba0fc4206870d12ba1e3c3538b0786d20e82582c85f078a1082581c305060e12a40444acf8162014c04780250046009c010800300022ba42c084ef079e15cc2688ace9603206c41e87e295ff06040ff80ad15fb0a645794afb852a0eb2575c37b15d52be61948af783a202b257ac29507652bce20583ac95e310341d84aef869a0a641674aed8e061e22574c58103521d2c37f87870fc20e1434e84ee90bf217c56847518e161d423bdc83d0ef5001e02b89ab11262654495800715d12bae4d5889315d325241ef8a28946b28d440b4ae7869a02b2572c3c514512b8e42e8816877714f41ce8ad0800f024405980b100a6024c047802500460084003800300020f641c387830f0e1c3437f878f0e961de40d482fb05e615c424a864f090611e43e686eb0de61cb43a2813b027a064435983ba95c30b44167822904ed28a65148adf84a20e3256ec42915b705d41c743bb86e20eec1d0485f8fc2160442f4ad98cc617da564c3df0719024602a8057012224323ffca410d991dde109817a8ee314ac1cdc4d109d90e6648e86d7123d06861c6838f02022a5a048c1a1011e0244029805515920e641cd827b016602c402b80250046008402887770ffe008c01280b10166023c048805300aa2b241cd83990fea09ec02b805112921dc44954ad78dae2362551c6690d211ffe0288021004e008c012805300ae0154058827b011e024456480b307360e640d0877715461ffc1c187890e06206c4ca892b06a60b3c31085eb0bae2b5631f89d895a3160429e84f08fff01440108023004a014c02b8055016209ec0478091159202cc1cd839903421ddc3ff4acf827a0644566c72d1597216c3a04777959a2b2c1eb841905e61eac42e8776959b0f641be82f312f61e1a565c8c7129226ac449899506c20b1c51683df05c125ee4288778877313c41cec5870d6d068602a805703422432170c101071d0686048805505c20ee4047805315920e641cd827b016602c4012802300a2068445c839d11821fd445d877184b60d5c163439d80a622e4048805512f609ec0128023004e01441a989b511760e0c3c48703103617ac31082ce8343024402a82e10772023c0298ac907320e6c05980b100ae009401181a1073a1fd4495894913a2045412d8390873b024402a897b04f6015c0128023004e014455183830f121c0c40d85eb0c420b3c16ec35706c2249a0d0c09100aa0b841dc897b011e014c564839904f6015c0128023004e01441ce8383154606842f58621059e0d5c49541a185c2023c048805300aa2b241cd80b30162008c01380050006)) (q (ReplayFast.packedGroup 6 0x21343f28b73144227742a08b410d6e1a542768437087a28743368b3e9683272c4fc84890c4218bc31a8a1d123e19b45a085f70bea097c24c8b6107dd2dce4ad898f11fa0f3c07d836b07021e1437d884d13ba2dc6351854116df18a435b4b6d853a2d0a5b5c08503760c340c282d307812d7629586a50a06263c1b589cb13f212245ad8b5d01be03ec07a88fd11b228945b189a70e961b341f6893d13f222cc4e58b670f0a1bec42686b70c421b7450b84c713ba119434886350c5e18a448f8a1d144217dc15d861a96cf29dc1bf8b67123d2da636e8a1696cf08c41248a1d16cb19142fb474b939627e43a54b6387ca081436684a903792d764e589f90912199c4c789cb13f212245ad836b16b92d861b0869096bf05b41634b5d89a214ac35283810f061e143c5870d0df61c1c41f884d0fca1a7c35b87710bca188421b85f514392d6e4fc89cb078a0f3c1e688fd127a28945acc6730d992d5e14a83ae96ab11342fd47cd847a0ae2379c4830de61f325a9c085061d1bae1b8812d02621a9c00486e90dd61c6c04c8b5185020ff41d04b4f901e1cf25a6c6310d6e214c381876b109e1bfc3d681eb078a2d3420c82b107e209ec4c78b11075e25d25a6c33f07d224f25a5c3b3075e04a41f8815f14a310645288738969328b416682c9065203040564a3d93f222cc4e586dd142e28f4542855b0ba92d1e1e688ef86d629da018c8ef04ca0b342fb85f9094200c422a4a8584022a125a2c8d9168705241d94b418cda1b3424f8b3f8c6e17d259eca3d0d992cee358828507412ce62a386b6966f28cc1c04b358c4e0a141584b33850a18b415a4b2f8e9e127c2444b2d8c861aea595ca3306fd1fa607a838684f321843f4427184e2003c13c4b25841e0d7c2134aff83a62b9606280ac958f09ac12b801c90cb219427b48ef84ca114c2fc46c391d223bc57288f50d86131c24446c38d862b1c475862f11ee18d446d862106c2198c34846c38d86239257dc14501592bae47788e909112ba61088b0f0d212b9636b88fc958f2b1c35088fc958f1adc47e86d90dae239447a88eb0a4a23bc47485410a9a23c445a858d042613dc2ea849909112abe1b2835101591f1e26685d28dcf1b9c3e3848289c31a7c27085e6954f0dac1e3837e9033175c2f447e190b61ba23a7c6cd0e97199c24446518c9a19442f3457389a2143205ac471016a11aa149c0f50a860e0434e84ec845b17ac10dca4706fd01564ac82431435014e42887e0804f1ab420083a28047084c214400180aa000402b890c8003014c0008057118d00863e4848280071c1c3a7400180ae15cc40c85730006000409480b100ae02bc01180270042014400f89ab11262b9430188931356104c47581a30e961bfc3f0829313a20454116817902fe07342b0821a8527224c4e789ab0dba1dc44ea89d30ab60a4a301c10d07d60e3a2b9c003000204a40588057004a008c013802100a2007c4d588931292180c4ca857311d608140bc80ff003a25f455783c5079a2a9c4954aaf86d60e143c1870d0f360efc1f88afb12c610044ee45738ae625f2301c60311d62cbc5968b2f12fa0dac1e383850f161b7438389d50fca156c3b889d2954f0d4c2144a65930e1b5c4c74a298dae283a513c663134126d620089a68f0f093c16346f78dee1f3a2b9c36b079e15ca301c3d50f0d000e00080b100ae00940118027004201444da80030c05206657589948c0704a4475837b1356224c4ed860314520f140d1874b0dfe1f8440c8a270a4a157453284ec944f1b045638621165526d602b80250046009c028801f136a065451389db1532159455789d4953319243604a2782522c924dac001025202c402b80af004a008c013802100a226d23c3c1a30e961bfc3c38386936b273c449894911d6276c54c8995136a275451381a30e961bfc3c38ae913a2158c57f896306d20e1254cc3d5154e068c31086470c821d2c4eb89d90dfe175c40c85ea8ae7068c1be8a370e95000602a805700022432003c20502f1000602985730002001c54c88b4966304141c74a9990e623144bdc3eb071e0e340828a2c8ae7015c003857300011b0e36c88fc8ae723ac001c9ab1126000a0c8c2fb12f61f82001c3eb1451000600180530d8622ec0c888c1000e22d40c280010f161c1c3f28573119a2a6446588c50b1e08341f286cd037212a42444a9995ae23420c8c0530321000e361805715322524003812900ae0144000878b0e0e1f942b980028e83267c0c6c6d7134d023e36b8a048007265447589d1040a043c0bc4001800e014c04780250046000c0008b0d070604ec1b5872f031a1bbc3a14573800e014c0478023004e000c0008771027a1cb43758741031e15cc2b884ee95331b0c02b894916622a64596c9d10ac22cb254cc52515321e2c38387e500ae008c01384ed0dba13444ea855b13a52cc6003805711d604a40288b2f8302081c596c6dd13a92c9e1e388e28d87001c094805700a60094011802700a2007c3618b26965719044eb89d90bae17aa594c2cf04520b42593c8c7164b276c4d58893132a25244758205030205e429285630aba03fc4e889d3003a134427687e50e0e1e2c1c1836915ea258a590c29901591b0e02b894913b6015c0128027164a1b0c31086470c82275c59089d8964b014c02b88c70046009c29285630aba) (ReplayFast.packedGroup 6 0x2a5c1c4870d0d6e1a9450784c7107d1c3642588530e1a1c0c3c7876b057201440bc8129028225d41b886a714f90e760f98a170bf60e4421b849901be20fc50786a5073a1dc2427c6350a82213a512c7e503420fa449e83df134e272c4fc848909c2287433686ed144615041e286c91162247c19f86350dba285c2638a250f5a1bfc427c769109e2dc45a28a2104622d9631b85f6944b263c4fc88b31396106458883f112ea0ec40a48141028a2a5c2dc839102d61732458c26316c920fe0ef81eb0baa156c46c41a18dda288c4e589f90912138450e866d0fca1b3459e8577144a127c50b88fd0bea17ec31082630342247a3efc0ef171106862a088b313960e3c0d080df11b22e2439b873d0df61c1c3ef885509d61a5435b46ed89c22cb450e44e189c218bc3198ba5144513862708a2317261aea270c83f123e150421e87e5139627e4244848b139222c44fb84e104622d245d483df07d60fa44d388fd127a1bb437d8767109a2d125d4c0df17852d265d686fb109a1adc34986950bd62c0427644e1907e247c2a0843d0fca2d241c687e5139627e4244848b139222c44fb83eb07d223f45db84e112792d263f28a2d81be0e4241fc541087a1f944e589f90912122c45989c9116227dc41f8231145a2d2442686fb102e1bb42f788fd0cb22ea25a4c5410d6e2dc435386a5144225d4507829d170125ee32c86cc907f15045c9843d0fca272c4fc8489091622cc4e488b113ee25ec1c8850511fa037c49e84e10d6e2dc435386a5144225d4507829d07660ebc0a5814d16911386425884d0e1a1bec41f87df102e1bb427684f1049608dc34a86990d3a134c26a8bbd09c12e4e21e87e50c422e4c5118541176a2f141ef83e9134e24f45e486fb0ece21345e38b45123e2dc45df4b45867e1adc15c82b10d4e1a94032827b12ea2d145074bc98fca0fac47e8621139627e4244848b139222c44fb86ed178f08c41c846ef8d4e25d2376c8170fbe2eb42f580f901ce1a642ec85db001213a4376857d0dde1f2e3e58482978b2ed45e1c38f0fc92f065d784e897771b744d34bb5976a288c5dd86fb109a188435b86a3177f18fc5104bbb81be18843f289cb13f2122424589c9116227dc3ef881710822eb427684f10d2a1a6434e84d309aa13845dd83e9127a092c11b8bbd8cb628e25ddc8170c42210406f87df09da1a6434a869d09e2138432c8bb097730b4c1de4bb581be288c31087e5139627e4244891f0cce2ed45db884d0df61f7c5d684f1047e15dc49e83e90d992ede3f2838d176e206c38186b70fc61a542764bb787d224f411f8bb2976b272c4fc84890cce037c3f2823107122eb437d884d17621f8c381881b176717ac34986b6976313c45d7c5770d992eb63ef881717392eae3b5883d0e752ea651283eb0d992a2e54587de974f17bc5cccae30ecd2e4e4e589f90912199c35e8525087a1f945c9881b0e061f8c5cc80df071e0fac47e80ef11b215942ae8a17141e160426884e8973314942788b990aee285c366858107d623f25c9c7e5172608c4282893d047e2e96529891e9747175c2f34b938c4210f45c946df8bae134435784ed0dbe1f74430883e9743052429047e5939627e424486670fc92e561d8897496d724f45b588fc971f03ec517c58117351f964c789cb13f212244ad8a2f14462d6c5c78a1d06d61f9407d88fd144a1b341f6893d04920dfc3c487031036277421e86bb127a09243108b938bd6175c31e8a208fcb263c4e589f90912256c5178a2316b62e3c50e8b9511fa289436683ed127a1af4124836b07021e2c38387e50f121c0c40d8b930d752e7e17683bc972714943108b93173b17ac34c84ec973314945cc4b95931e272c4fc848912b628bc5118b5b06d60e043c587070fca2e3c5ca8a1c973714ec5c84b958d7a14945ca8a17173315644ee8a0f172f10f41cd4b958a4a16042788b93887a27725c8c43d09e12e3e5178b2d14452e3632386ba9717157435e4b8983da2dda5c3c6430bed2e162a18b7780ca05925bac5650d792dce10281bc96cf272c4fc874e947b1a8c5104a2f939627e45b98a2512b6263c1b5848913ba28bc5108b710c52212c426870d0df61e6c3c28a3d170a269c1e38aa7070208c406f8b6b16ce24f25aec149076128f64e589f9091219b45ba85d7143928be4ee8541139627e45b98a2512b62d745078a3d145e2ddc4d34b85939627e45c1ca2516f70f943664a2f939627e4512848911662de435b86dd0c4218d450b891f0cce131c34486910cfa0d8c51780ad0b6a17425bcc98f078e272c4fc8a2506d61224425884d0e1a1bec3cd8785154e0e0411880df0e962dac49e8a770492247c50e863b0bed2dae1f68b6a947b27744e589f9144a263c34986950d4e25d45bc89a7147a18845ba863716f528f65ae8a0f139627e424488b3147a18bc31a8a1d123e19b42fb829d04a6099400e8b8182960eca5bfc0f509d928f62a089cb13f228944c78b75147a2dee50e843d16f6092449e8b7d87da1b325bdcb09154d28f65ae8a0f139627e4244898f0bee17d4118843709322a9c3c587070fca13b407a88d90d1219f451e4b79939627e45128b7787ca1d3a5bac98f06d6272c4fc84890cb219b43398b5b143a24f421e82490436179a5b9c95b131e0dac4e589f9091223f41e780fb07021e143c586fb0e0e))) (q (q (ReplayFast.packedGroup 6 0xdac0f98a1703422814292855f0aa6288c4ee8a0f17521a945d6470783e6285c55089f9139606845028a41091222cc33384c7167a0f7c1f583e90e0e13dc27d8b1108f2113c0848389013e031400e82e50d221a3411786110cfd1c1e0d08a0503e6285c4e589f90912199c59e839d14462a8446c83df134e0fa449e83eb11fa131c06d8a41131e22cc292855313ba283c2328ba90d4a1adc42688550df61c1c40b873d0e3613fc21b873f123e08fc5a6473f872208c45818a210c7e186c15d86908e3722cc4e580df021204740b2815f003a01940948135123e25d452b83b28e171c2c39f439d8abe1af20f9c1f314460e7448f86490fc91bfe38d8098873b27e44e584890cce2b1c55088d901b6068450289cb13f212244c787ff078a2cdc22689dd143a15240328b17073a256c1ef83e9134e24f419f823f05721da43b586ff0e061eb439d841902c60fc41f9812917290e7606f89cb13f2068450287ff078a2a8446c8a410912263c12180ed16d623f437d8b8307da1d9c4d3839d12792cde4e589f9034228143ff8ac703e6288c55088d901b629044c784f709fe149406f89dd0d762c5c3218a1c962f01941e2837d12b60f7c1f583e9134e23f449e833f171208fc5d582b886fb0dac121837d15d32a340b24ac78c421f960f987e48e9f126434841f393f2272c0d08a0514821d3c56381f312b52b1e55088d913f2272c2448ac7094227745d48ae901da23f45c18bba958f2b1c50e89f9139606845028a4109fe037c574862f13b92ba606d8aa111b2152c4c7836b139627e42448b5b07021e1437d873702ca014442686b70dba1a8c35389a7144225d43338b8311fa27745c4891f06c228aa563caa111b2152c4fc89cb034228145208489131e19b422685f50ffe13fc2fd8621078a08c41c4895b06d62cac351863714412a864fc89cb034228145208489131e2774550895b16b62b1c4d38a6314462ea45748a170a8e2c5c50e844d166d2c5e4e589f9091206845028ac7134e2c5c49e89dd14c6288c5208ae9142e151c5d4898f1542256c5ad836b04922d025a2c45d0bae181a59bc4f709fe037c59b8b92962f19cc58b4b4186fe1e24381881b16561a4c35285eb141e10dc2ab84f695d3084c5a24ac7834228142098ac7143a2ba45318a22958f2a844fc89cb034228145208489116619b422687ff09fe17ec0878103158e0fba574caa112b62ba448f841313f2272c0d08a05148212244c788b304862a9c3c4870310362d9c36e86c7142e131c2b08b450b9a13dc27d81ad02ce2a14100843707de0d2c2dc8b030d221a34290860f14412ba64e589f9034228145208a6314462ba43638b6695d327e44e581a1140a290424488b30dba285c2638561168a173427d816704022ba42dc863f08ce1482550c9f9139606845028a410912045427d84ff0ac615842508a23142e1ffc0f9c3df1775036e4fc89cb03422814520848903be036c46c8b45142e2d0447e81f3134e2ecc550895a976f04541c74bb38342281406d88d914c6288c4ee8ba9139627e4244898f16b62edc06f8bb3166f0dac59b4bb9845e0fc45dc4bb3939627e424481a1140a29040ef80db11b22d1450b8a631446151c5db80df131e2d6c1b58b4111fa07cc4d38b9309ee12843ff83e3127a2ecc4328a1c976709245d98a4707092e4e2ab8b92976710dc5d94bb78342281406d88d914c6288c4c789cb13f212245ad836b1482077c5a28a17168223f40f989a709f613fc2928557094211344ee8a0f0ffe28745d486a507c624f45bcc24916572cac35b4b41939627e424481a1140a29040ef80db11b22d1450b8a631446043c5b18bba81b706845028b41134e07ac47e80db12b60fac0adc11b071d036e0d08a05139627e42448a4103be036c50b8b1113ba157c5118ba91682269c0f588fd0aa6283c3528525131e0dac5ad86b7109a214c5bc86fb0e0628843c287c108ba0e0406f815b09fe2ed621b84709753068450289cb13f212243178ba9089a28725a0c9cb13f212240d08a051482036c50b81df1622157c5118553141e1a944ee8525131e2ed43ff8b83078a0f7c47e895b01da0dac1c087850df6213435b8629168228825dac9cb13f212240d08a051482077c58885530d8e127421185d103ba16e206dc1df13f2272c0f681f911fa269c5c183e5084612a40dc81d5037a036c0c94b6b86d61e143ce838106fe03b4118824916d52eb653883809753272c4fc84890c4218bc50e86670be92e4e50786a50d6d2da64d38b6914452d162b08b118baa126427b41d783ae064a186c08506191de63bc876a952f19b43664a7d8e061daa52bc27b052e0a5451089750d62188c1b883f30742289653086b691630c94172484f853a0eba0d0c1a113b920fe00b80d914ae0ecc19883b08dd705940af805f0dd51f9635d8a228f1f127424d86cc8b0f1a9426886b70b0e13aa386c3b301b20e3a376c8510ed1138625185fa873b0cfc15c41a1939627e424484e1143a19b43f2898f0dda288c2a081a1078a0f7c1f583e9134e23f449e88b1123e18d419f884f0dfe1eb41ce88d901de07ac0328419162205941f889750e760ebc381827b0ed60ada1cec7e503420fa449e83df134e272c4fc848909c2287433686ed1446150436483eb11fa263c458891f067e18d44598a2503be07cc50b839d0462) (ReplayFast.packedGroup 6 0x203e44f8810901722ac40747fd90ee202a3fdc8a70ff91fe645987fa8fef21ec3fc47f190fa1fda3edc8930fe1122644c84888f4f225c3d34435809e10d2232c4b908c9119e25c846688c722643ed442d896210b2230c4b108c1117e258845e885b10b42314461885a118222fc42d08bd122644784888037006c24440118022122200cc019091100764dd801c907b231400e4837938e0072416c9610039209e4c9801c9027251c00e4811936e0072407c9c30039202e474801c8ffb26fc00e47fb939600723fcc90b00391fde494801c8fe326ac00e47db936200723d3c9af003910d621a801c890f121c00e44338866007237ac7a70de91d8e3d387628e8f1e9c3a340999016026238ac80b0e29002641b80088bc321242f044db9092136a3dbc8490fed1d76424875c8e5f212439747b190921eda3a9c85b0ea5008642d80208dd3216c374470990b21c22113c7b1044d00ae3d8802a8edf1ec43b7477d8f621df23abc8510ead1bf642886fc8eab21743aa471d90ba1c7238cc85d0e311bc642e86f08f3b21743ce4727901e1c9a06bc80f01ad02e640780b88df3203c37c47d1901e1fc23e1c80f0f851c8641e87208e0320f438047c1907a209a3bfc83d0f811ca6430872886472184191472590c21c9234fc8450d3d1d66423869e8eaf210c34f475590821a7a32bc82d0cad178640985e08ea720442f045758ff615d2394c7f90ae91c9e3fe857489b71f6c26d44978fa2125a191c77f0645089e3ac82268e4b1d4c11347218eae089a38ec755044d035e39480d68e331c9c06b40b98e4a02e204cc72101311c2638c80988e0b1c7404c402b8e1200aa37ec6fd00551c06380802a8df31c1401546f18df200aa004c6f100111bd637a8008949f0f44527483f803220fa3c0c0430f0100c600880308f9312d43e447e588621f923efc53b0fbd161e2958586965f10cc5974a5d87922972035c04100d530362968c0c9623162c5884b638b362d8a40cc6231031009e1b8802685230114148428d808a0a3209dc04302750a3e022828e89b710bc26d45e18862178233dc4b50cf516c625985b08b6712cc2d9444b8856112a034c04100d1019e020806688c7011c2314461808e118222fc04708bd131625784c4827f010c09f413d808604f257fc4bb15fd1156219845480ef012403b4075809201d2267c4b7099d0546025815082ab012c0aa414f8096053a0a9c04b02a50a9602682a48547013415145b7897616da22bc43308ad116621984588b7312ec2dc4465886a119233fc4bd0cfd119e21a846682e701240b94c0f8bae1822606c4d1026a143238fc71f0131302e09e87e180121f8439647338e661e9c41d46e98dd20022604c06f058d301e21e8470980b0a1415a4c03825214823d2c853148a17ba37bc7b10f49120e24186f70ec51e6e430879a95f3031457c4c0182960ec25ffc5e915071a6c1c14a498c6a1ada41ac86115051d0e0c7800914921d0a3e4c4830cf61f2442d883497fb2a6c4254bfb80e62eec0c184a7006602320a6c14d07612fe625284a706152fde0a4851c97eb22dc12188d297e7126c252868c97e318bc35b4bef8b5e16ac55c4bed89c613a25f5c5410a7a27525f4c09f013a10425f3c1470b6a14725f2c4bb096e174a38fc8370e3d1bbe35086ee97c714f42a288d097c3090c49b4bdf86d22cea5eec987131e16944c2466b8cd61a325edc3690d4e18c41218b2a97b30e0c39e82b089c71a6427185ea97af050c28f4bd589a213aa5e9c0df02f9187625e84b90c392c861d883af028a2c825e8c03902492f3e0ec80ac947b1a8451e4bcd881a102c0564bcb849208ec48c4bc986d229da5e2cbc50c6a18a448d4bc5921a18ac4ec4bc386be2b9a5dfc27910952eee03980ca976712f425b868e975b13442874ba98d2e1a545a04ba384ca17da5cac5411691168626b85a10a151b9642c86e500111ece42487b2972704a4287471390921c4a5c4c2790f792e0e51086b112e92dae50786b312e92d9e1a9842082e702fc016817300e92d6e017838a969b20843b24b4187022a242754b3d894e022259bc2e907dd2c5e1ef838a95ef03b456347cf8f9e120a576c5d70c4e2cd45cc85e8958f0594546838095430dac1e3838094b706845024a57879e0e02520c4c308e521961d983b106622bda40dc299075d205e1f883b68fff166427f47e58bba177c51c478587e60dc420c8a5b0e0d1e06098812d14991dae1218b0c8ed309ec1d9474b887a2e8a39fc3830d3a13aa39ecaed0ed51ce62ac86bc8e370a5455b4707826a1acc1d1470388ba182a1acc359069202b237dc781013114262a48b8883e7214439c40db93f2272c0d08a05148212244c781f3142e036c50e866d089a21942fa85fb0ffe13fc292855f0aa6188411883c50712288c507895b0d4a0dac59540db83e6285c55088d913f2272c0d08a05148212244c7870712b62d6c3a580db09f62ac42928553144627745078ba90d4a14245b540db81be1c6c06d86bd1445036e45981a1140a037c38d89f913962a843a587ff091229040f98a17162206b438384f7089e047c06c84990b9a074c2dc852108ce10dc4ee895b131e2d6c1b588d901b615345d483810f0a1e2437d87030e6e213440d81650d6e0194349891f0bd6092449e863f0c091c6e383895b131e272c4fc848916b6)) (q (ReplayFast.packedGroup 6 0x45c0824d21822e1f6a1cdc52d0735317e1f38c5e9a3f14b45ea4d1d830e07840d24c5f871a0e3c01c825518bd346e5e684228b47062c2d14d198cea1a22082c8f9020a202a68bc4d509d934562ec8c729a270c7c18c82b09a2317642f34b5186e22d421ffc37102620ffa687c6990c1534363e585db14951f663ec86fe9a170a7c30b4d0995c628fc224824517390f0e20083c29a0f079c09881629a0b15344e84d0387ba0f6c46e4d01838e0efa67fc8f5020a045c00e4cfd804e24f266bc5db19ad1ec63d88cc3157133ee4f589bd114a2ae267bc3df19ed33e61f58cf78d9a199c6584cab885232ac21147cd80b21f3267ac23304fa0ac24ddc3a113760e8a679c1f50e0933c622f860a99df016412282b899db110c33043ff87fe0e8a675c667108f27844234a91919600445484ce98d9a30b63318c2c99cf199c6134ce586820ae2671c6671849338602f81e902c930b64f68667003600446164cdf8d4a15ca421c843124d33761b58c1e99b7102420386fe97ff1964337898904862ffa66cc3c507c61fa411d892499af08d42f44cd580be07d40b24a9191962a42669c229075d33461ef8ccf87d62392666c3e907d62372665c4eb091e13b2664c6f310021622663c6e90eb51ca6269818b0afa33043944cc5998216c2661c42f085613b2660c4d30ade13aa65fc0f51541168e26985790b461ca265ec4d109aa1f863f0813e99770ddc11a85db09c620d2658c9111961219e43387c10c0d32e6133838a996f149427684f109a224542ac8581122d32d635d86430d9a0e341c786690cce00e400d82729967198c2fa4cb18022006c00c87f6995f10f464a8384995b0f8c28b4cab881a2aba654c75d0521329e269857909d532964fa866d1385020e041822a99471aac5064c2f87ca23c2423c011108d0106020864317c1010631080f50082190c31e86bd12fa26244c58525087a175c5cfc5eb103e20743c68a6907061a745bf404186d630bc3c1879b0f162d3c3c48a7d0c862914534862101ea01045cf80650a86327415a8161193e25ba5cfc33706d6188449589d70c7a0f344ec84270bae0fc45cf85e880830dac6178789148a29f43c1879b0f1a1e2c31080f505722f64020805900ca017c13d892b13ae258c4e689a90c7a0f344ec85d70bd617a422186590d9a0f9406d88eb075e1aa41f88759077a134c06b4ca180ca150c15a8161193f09ec09483b28e2f06241e0407f85f60bd403f82d90dce1c5a28bc429084610341ac412b8a2e0eca06bc0f506d60b5c16a82d90f961f3c525872309aa062409580d6984b26646124c9d8a86311a64dc7e9151a2e1264cca7d05712f8611d8be0992f131c3484c958f1629a45bf47b1808601040b0473d8e7a0ae21b6c7b106da117c1c1860719271f043c44c9187f20fec3824c8f8bae189c2f447d78dea1f5a63fc0ef0b0231fc3ef4c8d887a322e23885eb19132b8c3df4c878ab2267c4ca8581173610f4642c7e3148a17aa641cc771903207c2f54c7f8e6e28fc5cd4c7d8cce272a63dc6cd18f3199c6334c778ede1c2c6384c758cda309e4a68c2698e708fc2f44c7185720adc118827b07220ecc06f8c6f82520582636c27b18d70ebc1d981d918d303640a841f983f207ac47a4c6792ce006c0088019104d2d2e13d8b4a98cb1434631c2790e6931861d9833104520a9262fc1051025317629f80ef0b0213aa62dc0651329316619882a498af282411f893298ab09ec30d4c5381d203f451c47ed8fda142a628c43d0bd5313e2bc857f0f9d313626184c10b51118638287b108c1312e35882850c4e31262eb860a988f18cc21e8b9c939700444e54c4587c62972621c9f50d9a310633389c2987f0f8c55149c38022270a61ec861070530364fa8c17181916a62d185a9157130ee02f81f702c930e616b85df0e4930de02c82b4986b0d0403c82fa986723a45094c31925e199c6094c2f81ea307c5a38383078a24bc12186cd126e19b4609c011182530b600c87fa985713542754c29929a1b343338c27803600640088810984b006c00c80111025308e3b787c490871b343398999182e006c4214c21822e04144164a5d9302297260fc0f5070130762ac88e8983709541c64a5d982e297260ccb310039301e3198c06982f1b343398010982b18f435d4c138032006c3f84c1184620e32606c6cd0ce6270a576cb3b15820ac2548c01b003220da52ec6cd0ce6272e00d80190a9d211e00d8846938f03e403d843f00ba08f437849bb850226ea4e1c01b003220b24dfc2d5149926ee13e8780936f08fc57649b182c22aec01349af8f020a0419c82b6935709f411982b4932712c453c842c925324a446e83c911c5258631c89478bf217dc250845492530f2c1eb892492170b5c1de48e98c7a1ae205cc079098602e2462c23f0571227635683a0913328443188916911f273c2a389e890ef00742a5883690930da4424838110c328c43c8485d90ba2a44463485d8a6a1534467485b90b623442a689d490b7152c2a388c686db0db41b78a4a90b3128c27f44a5894a128427f48518d4228f414f87f880df01bc065484986d20e8a423c0190ebd211621984fe90870064409483f802620fa420c37114b920f63598c0c803b228c00e483790e620f2416c8af106d209e442882c9027223441348119102204a3afc89d0ebd) (ReplayFast.packedGroup 6 0x2b8c1c38383078a0f6452e869d124a260c5ff8baf09d537ae020898d1b3622fc2a6897c9bd301044c68de78dae036a6cdc9051b36263a6f2c2b11bc71de435b4d9b808226344be8de31306375c4bb86d7130e084c2b08d9a9bc7090c31880fb172b10f45ca4a83950617aa52ec3c507b229744924de1946a17a26ebc0411bae26326efc1450301377614e82cf030605fc0e78b0e9bb7163458cc4fb09ee037c21b8b189bb31d74382431986320c543044dcf8082373c4c64dd78db2263a6eac37f0d3617aa6e9c2391495374612185ee9b9708246e54dcf8d42263a6e6c26315b1372e0fd80ac9b9308142144dc79a1e142a6e2c8191b8728d435b4dc186d20dfa6dfc55509f536f60ef842698cb08342144a8f8a5a04d41b480f5151e307a2d3c1e70b4e31940b145b3900a16ca6ddc28104fa29326dcc2ab02c136de35881350a6e11746db850f0d3a1a641d28d430c1536de35887f30fde1e643e083a50d36182a6dac6b1026a36ce22e8bac9b63038c07986e89b5f043c27c4dad84922492644c5e7191211aa6d5c6b1050a2ccc234860a9b531f043f14da781da07ac574cae9070d367610481fb179a36726d2c43d1acd0c1617383049b47033c09d4da1866207742074d9f8662103a6b5cd6b0a2136761ac84209b3726042c685d509ee12644e54d998a42146c0ed80d9029d365e14e83b2996b32d42fa4d959282090c4c44d9389a2142a6c8c46b0c0e20843de4d8f89fa13ec2cb84569b1b04d429987070d3a14326c5c8210c0d326e07a8c9a9b13190c2fa84991aff1a44344832b0cfd323e0768508930b090c6474041930a25dc02089870db6036a6bac69d0d2a26ea629c5790afe314a6adc61b045234da65ac03d08a931f631285d719692f7632086ba94d70da45354b9f81da0e1a4c2cbdd173e01044c28c7d1a3715a435e4c7d930231f46ba4bdd930a22fc35d8041130e0f141ef83e507c62504471892501da19243218905179625f41c38a8d0a1126164c28b2d1311261635d89850c7a262a4c2c6bd0ac6260c4be843d14a624145cf898509a2149435d86210d5e11742eb8bdd0a1632d63f587ef15c61dfc3e085eb08e20aac3054bdd973e01045ee4b9f973e2e2c45f4b9f8d762e7c6bf412795122e6a091c123001a049a573ccb51a362f340fd8ae7084132d6104835f08512e7e35e855512fa260c5cf80f51b1225025cfc6bd0a4a0a9c35d86211302363447183e51ab6262421e8b9f1282362c65a4d5b9b16356c3664d8d8d7601044c38c7f0c8626226c5c9810b36272a6c4c3df14d9361e2c08d8589a213ac2858cd9947e1faa020c9811396164402088878cce1b32020c981139616441ce8983110e0f7c1f2894111c603ec35d87390d7a26142928565117e25f4324890519b201043c581df169e2e12020c39d1306221c1ef894107ca238c07d8c4500ca33643c58b4f02c204d40204d8380ca05826c0c0f5109135ee2f38b01960213a2443c8871af3260463e4d77930235e2443c887073a260a443cb2d12ee35dc4434d6781ea2e7a64ac5cd12f3074c2dc48878d76359c4c489810e72261426886bd0a4a159445f897d087a06844e5848b110e13b45bf80df07222502443c43d0e7226142688621110e25e44bf87e70e1636044c58d7b192a238a6c0c7e3148a1dfc3ee882104f21aac2eb845d0bce142c30380b50c9a19e45f74d7f8c922412545ca8b02bd35f641a8782992b0f141f583ed128224941248c949aef359c59689770d7608c41e289890e721af44c285250aca134445f897d087a35f447183eb1aed35f639c898509a235f407784ec9afb18843f387e30e1629146bd898b0bae17ac21e897c9af7190435e897d120a159469688be9acf26046b34d798b22272a6bbc941192b32543f44d5d821204742a74a5d9aba29726bacd5d0d9935ce12c838c9ae3215c38585089abb26046ae4d6f83da057a335c45d0cd535b63318b2f0be935ae3e8882898b331641d84d698f5a10626b3c9cb1acb16443664bab8c66019415c8bab02c5358e2aa851b0a42076c2db4d619302272a6adc9811ab5357e36c80da9abb165c4e54d5b8cda272a56cc64515b1356654483809aaf155428d47b58d2a134426a860b0dd21ed422f4d55887a18cc5cd8b010bdd354e1268382907b1c1c695883c961f0d8c5874d518d7218f42334d4f80b629326a6c54301de07ac1ea815f05261cda6a5c36907ee0e8a149ca31147e0a4a6a4c03902412e7e1218b9f0d361a645918382973f090c5cf4a798c12181c1418a7908bd318663083b09a8f073c0a74d45850a2cec3068d438f821e526a0c4f709f600ec22b4d3f80b203ac0b24a5781da295a57dcbcd075e0ec41508afa9a2b196c68a4d3d89ae136451c45ad8a1e144426c8a4b0f9616b4382412f826604bc526437386e60dd43744781826a14e451283a68cd71ac4316866b0d361a6459d8d2b0a1519ae35882850c1620ac41487990fa22cec34e850a86bb0d74265866a856f10dc2fa423d80ca18b43588285166626ac1d282b7047a0d043c04d3b86b60f6c2144d3987ba0e3a69bc61b0c2a0ccc1514d358ab21ae2699c4ed15160582698c69909d134be1df80d3077a0efc327818f0e8e1f3a696c0ef03d62e12695c7d10f2d34a646f83e11241349e13687f09a4b284c39c8a0a9a4720fc090410591f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c35e85250bc60a9c25c80ab015212ec1c6838f007209cc11483af0766103c0b58429119631a40ef80651aae38b44f0873715c61d2a52fc9f10d6a25344c2881f0f1a2d1c4c649b78c7a27c449789671b9e26041b889b7129a0f3473e49b7925e26dc19f8a5f133126de4b389b7125d2ece12182b48c3b0e341338255071e20fc231421b8cd2086a28dc51b13c9086e4888a5313ea18744978659096e12f4744899906c22ecc34789ed0c7e0afc4f8898115922534124836b079a086c40c4e8994a63a144fa4e87897212f430a461d925e30b430e8a5313ea2664742c6d913f12b4e0f587848c3b18744f88659096e12f456983610c421b1c4c085d71d0a25341b58249079a086c2f44e8595be297c1c6838f1b9e09841d980d908c5187631f861c9d0727842a288ca976719141b08bb29d0327842a089ce9cff090c4c28a47154d39f6121821b130939ee10685950ba139e62ac84649cef07240af43a795822cd21cfc3a70d2e0e7a73ac29f075d3246355895086db1aa42eb82b919de017c1b68c908e1f2a243b546e58dca1c3a739c0f511ad39c62928182995332a46484b55946a2c0a338c2570ce22d52737c3690e0d395e09a8e569cdb19cc00d4e6b8aba1192734c0631481022e0db81bb0176022a44ec4011139399e07a84ea9a1303cc6844c2b81c630aa732c43d0a823112048c09110ad31ee72d8c7a9cc70cd43464e6183ee017c0b14e5f947e1cfa72ec5fb093e115272dc59b18cd2f3e024842908460ca40608bce9cb31c7c398813e9caf01940b14e4f9c320ebc117832d081d370e2eb8dc318e535a63768d68918b18cc462414f8a3636640ed8d8f001a053a6d5c2430bae0da43588285074a1e443ca8ae314fa1f046d585ea9c37189c70d4d4b8d5a352a70dc5d70d620a143b58c930c1536262c080fb09a2149c5a047b580e605e2217c42f0f6919963328d88997b10bc65e47b58d321ed26d5c62d1b55377631f8ddc9c0b1abc727442b8856386a626c4b3189936761f08d9c9b7701146dd4d75885e35d26c6c6b31b191e063598780825f010c0974d458d6235125f7c4b317dd16a625985a8928f003c4a34da787aa369a69ec42f1a7932f60218cbc817307c405c48659c1e21926f6c63b1bd91c6e00a871a9b6b14a46da4d51809e354252bc36b14ad30e61bb8c38907f003441f4c0986aa30223a5c6250e9534a63568e0499bf14ac66f4993808e264a618c6691861214642886ee967f198c59f4d039a0634a2609c92f1825270e4fa89c29beb01346fa4467809e119a4c6c041131939561ef8d6c987b0da407a8c3d0749394e3838e518f321d62611cc2308e536a62eb84d108ba14a421e860b1b5213b2727c52908ba13442eb8625087a17ac40a881d04f21f0c534850f08e213b4094805101be05fa726c11104c20e42725c1350a6635ba6dbc2851b6d39260318a4d80ba2932723c15503013916220824d0bd536de3168db69c870f1c0204e418bae18942f44e3f8b4a20f2716c3df071e0ecc06f8e2c9c7b14942a4852f11ae2e845064e3b853a38ca71cc43d09d9302612e8c089c6f3834164824f105938d608c8107102138ce31d861a9c63166c6584e2f8096013c2904e2d8252057255bce0f156d38ae30d8465809e11920a6cbcd029a02b26f8cdf100ea0b32714c3e51c4f166c3664ae787ca2b9a5b3c3e316cd38960778a2e98931894624471b802e1c6a711c45709fd388613c850a9c3f07542074e1d8296148a381c6250bae1c0a261c4c308e9386e21d8441147138661d981d9075d385e33f868e9c2b0dc42eb86b105120b5c11b860b1c271c74411469f8fa21a7a708c7d11039383e025804d07652f1e2f580df178d3836164802f059d343e687850e9c13045c7044e0b87ea0102704c2610715381e27d84f7021210ca702c37108020ea2701c3df131a0fd44d24b2f8cc62cbc2fd4e0181e2016c0b24dff8aa62aaa6fec40d0b6d37ee14f83b29bf301dc0c04df782fa00b40c04df58c26119a6d2c5430c6636926f9c00d002e09d26f8c2c901820b326f7c0fb01da2332095c12b0c3537b61328253086a186a6f5c6410c35378632086be9bb7154c2c68d4095cb07345724c4193ea31026ebc0650a9205926e7c0a901561042270c4a909c136e61e883be9b5b0064008811e9b370da43538b2a9af303ec2c34d0d9b720e92070c24306de03841c14c4589da1a642f34a658d2e1a6c6f086b6804701044c6802314c92de6353836907b22de25ffc14107652ebe2ec8d0c94bb0d7c1a68bcd015a0ed60a283b4939705242ab852080472ffc6eb897706c2375c4bb8dcf175e01044c68d9b0d6e2ffc4e5898b0bae297445f8d77004624941e28249188a260c2a0897c988b14946ed4a5d9bae25dc6e78baf008226346cd86b70a4a15144c1858d14ba31146d68dda939735e44c0863f0d22131c4e54d9b8082366c4c64baf808226345d78d9b8c5e25f25d7cdd712ee215c3c68041131a366c45f80ed175e15144c1858d14ba31146d683869b37375c4bb88570f1a2ffc6bb892507b209241c380df01f62a744c14d7787c60d4c0114baf9bae25dc0768baf049224946bb8c44975f21345718a3f10ae1e341c38383078a297434d869d130617a42758659175d2ffe020898d120a18c41218d9b117e03b46e78deb0d6e215c426878d147e) (ReplayFast.packedGroup 6 0x28423bac6db0d2a1a5c21b88e90a4a26b42ac855513fa275407a8b7f1b4a1f9c508878d0c72307c1c183d304621dd449a49ad8142149435586950d2e281c2af89fb13a603d45bf8da50fce28243c68c1f07060f141188b2e93332e642f5494d9bfe376c01d84a11622047c0d686cc9223227436d8413054e1aac35686a90d42055c1bd8a15143e28344b98911129a280c6ff84f71332052c5c0851f07620a842da840e933300ec416811f053e0ebc70c840f1386393c196832909421134251827107da0c2a4a6c6a101521a8434a8697183e1e2c534894d086e2dfc4c0c54313b52536350894d1436259e6d289da929b1a843548b3f143d244635086ab141a1aa450f86db142a1a5434b85250aa6280c4ed8da5143602a460f878b14d2232e5bf8437167d227636d86a10d2a1a5c2bb88cb0a4a227450a858d0b2a280c48888fa913b14942bb86db0d561aa434a8697129a284c503855513fa275407a8e67168236943f383d314221e3444e8934929b14942bb86950d2e157c2ac859513f623cc488c0f507aa2d02465c8cb0aee1aa42c8858d0b2a253449786b90c7a24424a6c6a1138524be47489d89223280447c80f50a860f545d448cb8db61aa43508c331429227631c83830cde2a0244ac66f1825223e5058dbf14011f3654683828e7f280c2cc88fa8e2716642cb8aea897b2a844c644bb887a2dfa25cc649143d12de01e845686fb09841be44ad826a3602242c45d0a15118e6ec829086fb04441c5421b87be10a2055c3f5131902a61e3898c8143086c0508999015627a405488cb0aca26da054c21b097a12dc05480a113321a244e7863d13e202ac4f4873913ca117432489110e2627b4346835b125e08fc2eb862100ca14dc1ce8c8d13c102ae10d84bd096e02a405089990d121924488871313da1a341ad892f047e18f44f885d7139e0cdc31084b90976121405588cb0a9201941be89e51aae278421e8da50bd6253440f881d0e161dbc53482b31c4a09ec1428aeb12ce34e41d980df02522e6c2e1815c86fb140c055821b097a12dc05480a113321a242dd86491222273c46586bd0ad201942a4868d06b624bc38989ed090a260423186cd0b3213cc5758a9f03da0f444a680ed06f9118e24283c507be0f944a68aeb06d607b457b40ab843612f425b80a90d1218f44f889f90d52273c32489110e2627b453186bd13c214942ae873e8143086c05484b7097a028432486888143104c10d80a9096e12f448886890c7a02ac4b380a10d7a253423184ac8e7f279430ec43d09a2169422e8c7d0a15118e10d89cf0e2627b41ce856513c2369446540ab843612f425b80a90d1218f44f889cf1222118c4f4873913ca36dc5ba88ca814302a405580a1096e12f4346836707d21872389c21b097a12dc05486430d111bae11d83868437086c05484b7097a1a2210dc9f51d0a086a256c9e908c71b6c4fc406980d21c4c382439f850a0e7a10dc0a9096e12f44cc821b12220d84346421b933218844fa80a9096e12ec24284bd0436259c23189e90d1a0cdc1ad892f1cf62f9457589f90aee16344f0873f1b9e212c42b884d14b21c2c3b78a3f19ea1bac25688cb0ab627942c380df01f62a7c4a644ad99ea26b444a84ad0f9a03bc6158ce109d61ba466d8d748dd72f942c689e10e7e121425d84b71cf62bac4d68895095a174c4db81df119634fc07786eb13011cfe292854514bd118e23189f48a370dc444e421b9332086c465851b0e7e223a6e7cdcf0d6d3a061c385771caf0f14366451b897212ec29285390a351cfe25b80a9097a1a341ad892f1b9e086c4658621097212ec24286b710ae21343c68a3f1cf62bac5f285770b1a2784077858713ca38746e1894d04761cfa6e1c3df071a35241c74be5896e12ec366841f0ba1086e310888f136e373c29286b710ae1e3410d488f93d2118e36b89f8843712dc05484bd0d1a0d6c4978485043625345a38d60843702a424283df0d9a0e34170838f0072118c0868115045216741d9816b136d02a63318be50152086c4f6888f133219a4497823f13ea27b46e186dd13d1370e6e7833f0c42196425b84bb1b86232c4e787a513c216342b085cc9b87373c3108dc313c21e944e74dcf8d4227e26e1c4b7097616342e685250aa6273c4f280650d4a378c462488f93da2f9431080a913ea086c32c89ad095a12dc25d8485186208fc6e789f90d42370c4f889cf0f4a27844478e7b1bb6163457589e50b9a174429a856103be1adc4658857109a0194385876f15c623140b18d3f19ae0ce41a0812e911f08fc4e786a10f4a27844d68895097212f44f4888f0d6e212c42b884d04f21dbc5718d1518e617bc34c843b0c3e09ec15882b506720d0403284690b52232c28589cb13c9370e4fc86a1096e12ec6e186d70a4a27a42e689b70b1a3a0a6e7c9ed047e18844fa896713f2395c4e786a713da12143d289e11bb6373c4f28b4f0a6a215435b47a58a8210f43d286b69caf1b5c4f44dcf8b1a12dc25d85cd0ba2154c2b0852503be279472b88ca97cb02a44fa821b0cc62f944f686310cb212dc25e868f06b624bc11f8e8713e21a8c40c8ae3109a1adc44784b709761494740858d0b992f9610d82a70156028425b84bd0d1e19a41b34a5f919626de1098be4815330b410d86590cd224bc35d86850c7a27c44e789b714be)) (q (ReplayFast.packedGroup 6 0x1e1e52f8a2a86ab30241aa8787105936be2cc8dae9d130a7c30d4e7b9cf6149c29d89d29cf727ec29789d080db01b40c1422d845a39ec51186ad12e539ee73d8b8397061aa435689709d0f269c356895e9cf718f4018832b16d6157435c4b6d954e01025b5cb6b0d5a1aac4b5432b91b21ab445e422d806208b41958a2311ae1aa43558a1f16da2832733c0711bee05fc4f48039058d37c62338ba0865700c41958df10aba052429086bf0c82119a6f8c03117ba3762195cbe50c820a746f88de11cd6186a116c22d134a24741958e7a93cb1e6c1de432b94460dec34b80a90656286c02a837f0f1229144f28a0313b61a4c73349e594461aac50689e515ff18cc4ed432b8062235c3558a0d0ab61aa450f88af1d0a198c59f863716ca00f422a8591098e1a442ea85cd0d120cac57f4e858b1a3a0e22684f69cf708b458fcb1f134939b636d8a149ccf18cc6284e559686184c5d0422d845a00c439c86bd0aca37c646c86ab119d08b635e8df10aba08b46eec9a70d562672116cddd0d761af46f8855d17ca2aa453186210d261a5c72a891f143a28144ee82430459395635586db140d377635e8df10aba377435580da845b10f41164df1806223644608ded8db623426eece4313392f965f286a90d56282a6ecc8d90d5223526e7c44d0be936fe600882c9a0b15146824b2788ca187a51eca3d14450f566df83d5164d372e4cd83c7130536fe4bb83cf11c936b62cd89c29b3b367435186a51415367650686af143d36062cb8d569aeb0a6405649e58b1a154c4f24d6d8022006400d880e9aaf0064008801b003933d631a863113ad32be008826e889b114c22684890032006c2194cad8032006c008880a9957036408f4c8d80361f6a4d6c78d13593176025804d07592abe5578516986728443a58a12982f27f42ca88f097cb28843578a0e8977150c25d4b998b2e3092590cb2117312f3e4ce86af13452f364ec853714152f0e5e1890d0c4a246a5e1c6330c4e27625d4c065158d2c863588b20973325c43598a0a965f24cc357893896431abc4b5414f829e1482587cbcb17c223fa018c03101b502860508bce961702845e14afb8142395257cc0a11cd92b960508ae494bb028452e4af781422cba573c0a115cd2b360508dac829b02840a64aaf81423672546c0a11bb92a160508dca8a2f028428b4a81814235b2539c0a115f5297e0508b0e93f3028465549f5814232b2008c0a100210066050801893e3028460b435981420d6200dc0a1003527b60508bcc93d3028457c496781422c82432c0a110c925360508aae925f02845424775814229ca056c0a1015912f61e7898c80ff0f341c240318d5a1a843ba89730d52287c03f891d053a1aac50681570d2a1a5c4a680f513d2276c2a18b810062286c25d87e70f1a12f44d2898d125e0e141248966925f0f141e6892f127512f634a894d0eea1a8403f891d0d52287c3558a0d0d5a25cc4ed854302ae0a745c08031143612ec3f3878d01ea12f2018c63b006127a64a680f50d5a1a843ba89730d52287c03f891d053a1aac50681570d2a1a5c50a853f170218fc4c686db134a0d8471b82c913b600c449d823114360f34657494d8d5a1a843ba89730d52287c03f891d053a1aac506815706f6280c4f485530b1a13dc5c089c3089a25324f4c6a10d521ab4355877512e6287c03f891d141a27a414e863f025527a63ba86a1142a1aa435686ab140625cc50f807f123a0a74506815706f62e0436d89a50c7e0d840188a2b1c1a01d46c780bf023e273e1f28428936f13dc01d84fa8f9b165c4e147758d52305403f891b0d4212e435d40319bda00c46f8473f8db6241a061c0c301920b3a03fc9b70d42273c50d837b00aa1aac03f84dd141a1dd44d2869713b627a439f858d01da1f3450a49e98c661a5c61f89e5188624ec2a983c507ca29dc50a88fb0f1603b44f447cd8f9a14224f2c6930d2e13dc27d80df086e2c2a4dbc07f0d561aa460a89b6939f1a844e786a9143e01fc4f28b3e93d32d3c28449e5889a270a4f0cb4f02c1273e03f86ab0d522aa44dbcabf1415232e5448c1e80ff1aa4465807e935b0f141bf497b93a627ec6d28a08919730545008b2d143236944ec407f8eea1a8434a8697134a280c07a88cb142a14fc03f893b04760e0c3c58a6918ba399c47d857707ca310a03fc07f0d421dd44d2837b07c625ec11880550cde17ec187803709c211524bdc6a10eea269450188cb142a14fc07a86950d2e0e0c3c58a691cce15dc61f48cb8d421dd44d288cb12cf25ec49d48cb81ea1a5c465407f8d42280c07a8775134a1a5c03f8a1512f624ec465c23b07061a843548a1f0d2a1e2c53489671436276c2a188ca92f70f8c497cc0d122316444e1407f8d42280c3ba89a5131a01fc1ad893a80ff14fc19b86a101ea1aa450f8775134a1a5411d83cd168e2ea43c587890aee15fc2c08579169e29a43bd8c3b16fe10dc03f8b3f143501fe47d83e5138a27cc224897b00fd2276069818f159a04fa447c6431a691dd644e86db0d561aa448887751416284c69a888f0c862862447c6a90d561dd444786db1426282c69a86210ab21a4c34b824307061e2452285eb086e13dc5008da5125d223e06f80f5111d1dd636d86ab0eea23a44d68a070abe27ec4e98da5167e28224d6c5590aaa27f44ea8da5167e) (ReplayFast.packedGroup 6 0x4041c84c558f52296462a4f2195be0df478fc2e100393afe75f8a53056d3c6e5d184549d7f3c6c75f4f1d83a616da567c63f159d1d1e0c78747189d3c6e15b8a5318b9087e10f828e964703f42248b231e353bde0748ef69e3703f46a94f1982ee0e4278bcadf1e2b3a8c1c74d1781d2345a787c641052e186a15bc2b71e1d3c4e57185ea9e1f3c3c75f4dc78a5e18b422e8dc69e2312347694f0f98ba0ade15b86bc9e1b134426a813c95470fb45514827962a209c2824c538a76314a784cf091e033c04614475589c61d52785c8e912ad3c261f583ed12413c1e23289609def13545a04c0f850a303a777c2850a3535161228ef69a6f0964136882c904f099c405466b84b209b440544e58c4e2f7c2eb879114622b8c3b584e50bd50ade15b85631d7e209c15b456f850a1c0a15bc5251dde0adc4b68917133e34dc2ae8a0713aa0fdc60a8a130cd6117431686cf0ade3512782c19f09d13c0e3218a809a6f0adc75f456f86e2261a15bc56f0a4a1b6c483899b11ca31742ae899d132a13442c08c151346117475587eb1d8228fc4d08a2709d2190c15b4d2b81f6290a2b7cd2b133e15bc2b18ec89a5715bc413c56318b91cfe12c88268c07113427f4037806e115a2b7ceef0e7e267c2b789d50aba281c4b6891707ee149460a8a130cd6117431686cf1a8a0da430189528adf1cfc75f4495892a15bc5d7473f8e7e317477786db0aba257c6958603128534ae4ca899d1336149460a89a31a6e34aa4b0c63912c13c062cd8c269dff2f1450f862d13b53bf676289349df712542f74c5598aa146a69bc28508ba18b475587ef0f821b443064d2b88ba2f7c6958eaa92c334dc30d800f0452258277cc3a1074604dc6dd4ef7889217aa77ac937087a24aa413c26d104d2d565b8843d16a93bce21e8b029de3363c01e84fc9ddf3ba4531874116d13bb67028a1c9dd31d047748a049dd709241c34ee98e820682773c5bd08d505fe7738ee502fd2c7e58f899e9dcf01c408a839104c6363a429c77f10a505fe08a817f072239340258251086613f2772c101028205fa771c64914be0b3a770c11310593b7e00884549afb0dac6be4ecd87620ebc094827b1ad71c0c297845d1ad51d0676687410d793b76080811108693b6e169822e9db3052476b8dfb1d453b5e0a4817f02fa02fc4324ed58e2623c2769c6e7105e19823a0c74114a63b4c5b440cf89b2033c2874ed39d9a294c3a04d8781f6361a768c3cb078e237a767c25104c20072766cc5d1d7f3b244cf4d8b8dd21d6c1464d7584a209844094c7d82220e4262ec6db163f1b5c4d24a5b98ba35d41d647418e82296c5b48741963e14943a08907133e268c63e89a50aba158c4ce899513361694268845d0a163b047634c7d9d6a1d063a086db1d963afc2ae8a070ac627f42688b1f1426275422e89170c5a14941f48935165a28442eb843d047e31f42f5850b102a1b3c6c54b018bae10f458085ea9d7f0e341c78101022205ac75f801c9d971b6c764c6d914293afe11483b28e832c7c29287411d7e250c4d289971322222c4d38907133e268c2ae8563133a26544cd85a509a21174316850b0fd6314c763cb2d13413afe3a08b1f1d7e254c50a856313fa157450384d1122e284c4c6836b165a284412185d71afb35f45534ec587da19a43668ec38b36355a760c43d18f93afe3a086db1446296e2b18a5a9d7b23ec2b188f09d7728342b189fa8e831d0436e8eb29d730a741d981491c320ebc593c40f066a2c9a75bc1010222204a66fc5a519bd3ab6752839097ab160407d8bd493132654232862f1c6626823ecc0231311042e085881085bf1f6416f4b1f963e3ab43a04eb58dae267a756cb1f1d5a3ace36c8a169d63078c0f787049d5f0fd44c34ead8dba2c7a755c5a51b251186258846098a710f45718a3f048617ac5f68c470bb2176c6294bed887a2b8c51f8bed17353aa659f866308aa00f45b24ea787660ec4150829f1d460e442078ea5813a07440bc802f00ed3a8e0808111105939ae14e863f0c3537ae14e8e6b1bd52c7e60a8b1e9bab21a4431878d15c63752750c0ff0216203a74fcaa7131934be1288261105934066808d2e845b2b7c1c7822d07193a5e2268b3e9d27281435589fa9bfb277435589d29947328c5114c91806232444ad4a5d88e202d403349cf849224d234bc5971521020604081bc88c70114231403180621a8406d40319d2600c474f4693853a2972116c039105900c60188e9311ae22bc11686950d2e288c35686ab12e628340a4898d1d4227d46fe893b14360f3412486930a4a155c50189db087a3a5c4f689cf16460e12349c249045a00c474988d70d5a25cc3558a0d131a0f340a48ea1115e1a4c34b83b1030205f41f889ed00a201cc06f891d07660e144ed827b0f061e24319879b14fa29142f483bd05da0aca750c8af041e27b41d84dfd845a3a4c01888d714461aac35689731bfa13744578663167e18dc5b2803d08aa29cc26583650d21273e06f80fb02f223ec06089ce9bfb28340a48a030aae0ec428f8e851bf93a7e50f86a914453a7614e8a5d059d3a6e73a882c9d3316dc2914e979d2600c446b86ad12e61aac5ae8a0c9d2b083c0ff80ac9d2700c460a8dd917162f92748ca170d56281a747cdad11f53a36132825310593a2e2ab8b1c9813004400c801b0ff5))) (q (q (ReplayFast.packedGroup 6 0xe9a1ebcb2d074e22ec45f8c5b116a3d3c45c83d7067e194c46388c91186104c4698633087a28b445e823f1d5e2354474863d1cf21564467837118aa10640ef81ef03c6397432c85ef102a207c52c877d1df201ec17d4e5d9d962a4430a84c70cfa3974348809d06cd3d3e1f486691d961b32757c5d7067e08fc4cc8b34945b234c46388bb182a3d3c46a87391d5e233c0948a2c96fb16545be4f538afa13ba64cc0650fd2326c3c4841719313d466db896e9e9f2dd41d888d502523aba679c1e519e53cfe3f987e709a214b42858ccb0b563cfa638c1f30dda31c27a6c5ab02793d2e1de8f4584420a3a79fc5891a3e16c278ac8ff07ce2cc4610838c9a5f0a6415d8e16990301ec125805b00563202016c3af0766386406c8d2f045a0fac2078121065200b41634dbf96ae36fa772c43d0bae1e747a247878ab611947354169853a22bc1d98e1902d21e1a752cf350d9e181a6d0cda107223a9458a8f491b420e444578ee51db2119478a802f85420a7c4978273005e060a772cf491b42156c2328ee51e2b0ebc70c840f0cfa187a772c55b162a0e447a488af05420a7c4978273005e05e40a280ad099a1b2472ec5b90ba1368675183891e2905d60ba83911a6e05041c8826d04b2198c5ff82a51b42027c03b8ee49b430a9404f8327066601dc34685cb02f105d63318f4902220e2472e85fb08ce05d422a8ba1098e368479f4f499222310a7a3c63f1e2e0fa47518297045e22c416449e58a520f1406f8ea3172e0a5c11789e50fb93c162f38c450d361a6478283be90d310f42eb886910c61bdc7a2cae3077a1d2c17785ea9e8701cc0c14f41943e18843128a1b0cc632cc5d18455098e35fa659c64519651da641087691891042e07f810a9d4b34dc0a083b31d4a0ec278ac29f1c9d3a9675282a1081d3b762ad81491dae3c5457a8edc9e7f24442e64f158ab62e826d0c5d5040216e20bac663022204040b581751a6e17ec72e8455098e0ecc1d88da10ba12c561f48b151e293cf62ad8bf69e6b134429484849def08c451d4ecb8b222a42516c3b3066209ec1528da9045228b2757c7390d7a2cb446388cf0a4a234c22e8e599d822eb26d4c6251b51387e697891c9c17236c13087fc98e7175c3138c729843308412d825104c21fc2610c8ff04ce09543fb43a78db60e9c48b86d914a628521d3c6db08262da446884dd0b7e254c61083a707d224d419f83c507d623d40fc84190f5a07cc69689d49c1307d437f43a78db6104c26e85bf12a630441d349e585a62792641c2590bed308636d8eae9833308447d43a7882613741d34bf9808639624ddc63f0cfd1d1e032863505710e9e3a38ef70db63b2c1d38e0b14a6245c07781eb17f226ec49a4bf9922e07ac0ca83e917f2261c1e58e1e97f30cdc33486cd065f1674115cbf9094e2fcc197822a93770f5c19f84190f5a07cc79a43a79d961b6c77b88f507d6382c1d38adf1c1230621d3c6db122e3bdc47a83eb1d961d1c37d833f190625b4781898714220f241b883a7142623a470f81f503ca3cf429288a11372279c4ea8633118a1d944dd8a5916a21bfa70fc4190f5a1bb470f8f3d80ca27524ddc7650ece296468489ba98c72eb463181609c3f0ae44ea86331e062842641c917067e23d41f5838f071a33fc12c8a110d761af4310863d0a4a284c4ea85d700ca10f4641414b872209841288d2f1b7e052c5c080dd0662387a79dc8870035396e63c8e5a9c63236c47f86691c621b3272dc8e11cb61b324ddc373137510b623684750c5210b2606cdad18192fb63198bec9def16fc36d895298b3036462c8b809d8b2e040904c5b87d62a442cd88868e8f2da46f6465387ea22fa2dfcec50ca616fa2e1c31d0c1116fe76285bf120e294c58f45bf9d8a16fc5b4899f1336230429f80f51116265c4bb836b0802100c20283830f162d3c5348c3b0e0a1cbc1ea87470b86375c4ca474781ea3bdc68f813f18b605822dfcec50b7e194e3298747113b294c48347478462090c4d08a27170d194e7628b1e8b7f3b144cd8b691182267c29f80f51322265c62e83d50fd21e0c3c5879b15362d3c5348ca7113a170c2c085bf02be25dc1b583bd077e1b5432981c701a61d1a44ecb6911820f543f4878b14d2267c29f80f509e210dc4ca889d087a241c4d08a270c9217d244ec7e90f1629a429f80f509e2347c4ca843f09d61a746538b4f0f061e6c52c8991132e30ec3ef8c9b00ca079c0b089bb113a0efc4bb43d5878a0f546718e2718493ce626a88349dfb1f0439d4ec59d8a1b6c4fe4ec59d962da436d88d11e723bf476281f9130e3cdc4688cbf0f162d3c07a8f35970a275277ec37b126a3bf41f7486d867e08ec43684189dfb0f1446880f5032a3cd44c38cbf07ea0dac3c1878b146e1e6c5a78a690f5a0ef41df82d51142279c5298ab5122e149419f8cd508320794391871f10061d140c78efd09d5063e26984d5031d3ce65b486db1d963c0c79a4f3794a6245a79ac8d11422294c799c9171b4a275277ecccb0ae2162237dcefd11e90d1e37d83469e63110c2784efb8b362a4272fca311cbd3afe1b78ef6891f123c77d454b8a962f8c4664b699d7e2da40d08f2f94c62812796c26d07153cae08081110ff135660748d591a2d3ca65848dc09e4f018c6dd43a7874e2cea5b4cebf16d13c963108b289e47) (ReplayFast.packedGroup 6 0x8fc3828a4b01f2112403d8d450e9a207432e865b14d23d4c55c4763877a0efc16a82d705b206240c581990dfe1ba455c84450cba1d32195c7631075052e195897317062dac2ae88e8805b00b40a547b79bd63782393c3711e96146a370c44509e115460f18eb10f6e154455c84d30e4d15462a88723101a1b8455c455189a616ac66084ef087a1542370c5b108861b82607c91d11ae3c5c4ac4c0d857e303a075c0eb181910c625984309603189458047a58c5e1e922d3c5330b4d2e5e0188b9695131ac45444bd58a4e2f52533c52714cd314e3128ee4987b294c7a34c1d8c66314a607c29d1a5d30362208c8097cf07647564bb18d5e371a24ac0311af910c621884948b4f04cc2d34baf895e3c425d3c431175d2e5e2938d8697271abc6b54b6d8016399a5a5c55d1ca921260188848965700c45954b0787da3032545c36f1ab12a263138c0e94cf1aac755456f8d6615ba256c6b3095929463168daa92f71abc6d44929806230f2447c6af1e691c0e357870290db0f7463d48338a8e38f23dac20f0f69200e0188b068feb156c5f3410b821a042a2a5c5bb0a951fa61538efe8f6316346c0476987be2b7a3a2ce791aa100de25180368da71a6427740e981d20dbc1c041a78b0a01f40d346d183d603bc0af46538a52290c5448b968553294c154464f80c22b1a30ac54303d603bc5458b9688c313445cb87dd07f7117413c8b930ed10f5e0f28e0886db0da460f433d8a522e5a154cb2d05520e9c48c833d06da240407a83d70f161e245348a45121a150c21e8b9709e224542bb85591a6a35443108521188a2e740948659161e353436683ed11b50f5e65f804086db1af415483a707ae236c19e890d123215641b6891487af165467c436d887a150c0f580ef196e1f9c385815f025204d44818c150766246c13d8da8867b0aa432988b6855f175c14842a9874e1374154837b0c2a0abc1d382a907ae010419e88eb06da24ac1f68b4a86db0e9c72189d704861fa43c1879b07ea0dac1de83bf0f1a22444e680f50b76137443682d503ca07d4391871f101a200c3a2818f1afa175c4ec846111d23cfc2ac897a867b0e9c1548e4307ae0abc4eb82430fd21e0c3cd804107ea0dac1de83bf0f1229143c58a69169e22444d489cd01ea07ac0c4818b030e0db43fa833d068a1c8c37f883307f623a42928a671a7e161437482db0f610fee12189d91786175c73f85eb0c9e33b21b6c2af074e0f5c15489d70486390c3f4878914fa1e2c5a7878304f2224407a84dd067e21b41fc83fb0da61b441b685ff11d214942ac8cd512f611846c9436d87f2090c44889a9139a03d44ec8bc319de0ae4158836d00be09fc268852d025e1432157c3a70552390c1eb80f506f613742a18da500ca1854020836b158e07ac47b859515460f5c1d382a91c8603d403285431b4a13741bd861500820dac56381eb082e0fd466e87830f360ef41df878914fa07d40f289eb114a2c3c49b8c99055e0b5416b82d90c4218b4679871f1a6a1d742f0874512f60a440c78e5285532cb41eb83a70552252402083f5111e0f145b6488f89ba01044eb888f125223ac2ca86cd0cce2b4a494cb4b02ae01040ca892914a2258a5a5c92b145a2b4e00c8011191924a60f5833f10822b4c4944a51982a0e3c1c680391a45223e1f583e911d624ac0f580ef067e08fc20c87a90f5a2964376888f12c60dc45698b3b1253274c60e89d8911f1aec31086bd056214945a542a9874e0aa44aa8041111e3b441e28f00911f0e9c02083f5129621fc4a287d51e12248446f888f145a309a3eac3f5087a18cc0328543074e16ec19f823f118a1d943b3876d0dda28fc57187c30f5a32742f78475083232ec6d8865d03ea1f54262488f887a18cc0328543082606540778d2d07de1cd439b873b05d21e6c51f8ae30efe13b43948f0508ea1a74788864f07790aa602082a907960f241e289290b2a1f5e61886cc855301041fa87d7055229446168d6518110aa61b883f500ca18cc21e82a917622e9c2ca888e974f2e9c5ac88dc974f18cc0328ba6976318cc03283eb199a2e9e19f8eaf118a23e43b288e914b2156438388f28faf055c3eb896f182a1ce4528838f071a20fc635803904521fea528c3eb07d223dc49b81eb1a5a0cfc52847d780ca055c319843d0fae2e9c72d838f071a305439c8c6b046209ec11482b5020a1d9c2eb8f12974f10f42a180ef1a5a2e9c39b8669147e2ec23ebc6330b760fac1f48ba711c2239c43a88dd0e721f5c4794ba7887a18cc2a180ef1a5a1cdc51f8ae3172e2e7439c8c5696db0f2c1e488eb1256165451689f10d9a2be400c87da92530f144948b5995d628b62c88b58911f1b3432c8c31067e08fc5d388c485530fdc0f580ef1a5a1cd439b81f314b228fc57187ad0a36327415484188faf10f40328543067e08fc4628c7118ee1d9c3d687c50fce207c684841908ea0e6c2f585ef03ea123426280e30bb61f5a1ebc3a716ea0f5a20acbdf10c229aa1ebc4dd074e0f5c1bd8615082a231a30acf030c86198c44784650bee17d401e8455098e19943488f0705fa3a2413744159192230c43883a71c86234c5fa8633087a37545b6878b0f1229a453e8a451ba217ac34d86990bae2354474863d0a4a39e46ac84e91646186c30a849504f619d415884150da90f5e1eb865396ea)) (q (ReplayFast.packedGroup 6 0x25cc029802f12b2235c0188a030bfe175c15b82f508262da405488af13b6119c7a0843d05e63ca450682490fea24ec52f86690a0e1e0c52180fb0a3b2df447d450780a619a401789590062104c46b8b6907ee296454d8d4b025214742cf86d50cea1a34222c4c713850bd6018841316d202a4501855b13b628347a082f3887a3ca4329824901f624ec47d82eb8cd22df216fc05314360bac02988d7056e0a9c2ff802f14062564018841316d222b44e289db08ce3d0421e8ba1141a3814294845d05be093411c87bd0fba297468b86e485d7014c46b82b7054e175c2ff802f14062564018841316d222b44e285250ab6276c5068f41087a117416f87bd0fba205423880b51a2e39142f5806704721b9216fc45d0bae00c413c88211d490b362f58a471d3d0ade029802f12b2280c48e82430c4e175c74f8789148a1eba145c49513190a1e0ba82b9067e0d1416f417580ba3c9a029c17514c6014a0dac037036901b6089806c80a705d402980310826078a029c02f00a6253a0bac02f02ea0a1c54c88b6850f22ec0ba8ded0d72188455a8031055223342c68e43050e23a446a428791a60a9c5fa82238bae2c620bac8bb00620aa40ba88cc83df041c08c8836834f175c7288b3a82ff199c548402f86f6014c209802f034e05fc5018973022a1ab40f7417f834e298c1bd8053034e00bc20989690d5a078a0bac55f1bd900be1bd8053082600bc0ba8223140624740bf85570ac2328c3a0422382ea00bc1bd80530826298c48987b716ea28043548ee882eb00bc46b8a53116d00be1bd805308260a9c0d38175140622bc08a8b150722088c50f82871db2328c5b4858d150e13e469b803d005e3a6c70c8b26850f155c2b08ca3056d088e08a84130d5207be54e8b6882eb069c153837b00a6104c0f78b75056e298c50081751d2507be20986a903c72dd45b441a786f6014c46688d7073a37b20ccc11104da0e420cbc6290c46275a0a5c047008a182a029c41300a61aa4356814b12b2235c6518a1f12e605246cb8ea68297014c356814b182a37645f2855d1be105d62ae8b4b0d7d014e05582a912b20aa40ba8a1f074e3d241f4893b131a0fac47d83c513e6271445788ad11ae104c029891d0c7e3ae44b9837103320cdc1a184170676069c3cf8793004e146c094827b05920b3c1c48e1f00e6065c0df8139015a283433e855b0d1e2f5c2e4817c832f1c7c04c87310ec2065a0d3c371077a0efc16b82d905d606240c3818b01321c1455c87611496161439380f90f221d240d4419985520e9c7a4898d0826235c50f891d1d7225cc1b88acf143618fc1f4893b07d623ec1e289f3138a22b40c8879f0f421e6c3ce87930ef61ea443180270a361064094827b03be078c0cc82d5050e0c7c36a81a7019a04dc70f8a0d0ab630f40be41a782520f144f989c5115a235c0d3823104960b343748f190e5a276c0be89e50279069e17982f500fa01ec32d8a4b0dd21f2c3968f4c8333078c758872f0eba065e786828f04461d5a0c8c371077a0efc16a82d705b206240c3818b032210640f78eb103322ae43ae8a4b0cba1c9c12582fb0ef61e520c8c371077a0b5c16a87a90f5a296401387270eb61d84374809901f201ec125844900021bf2029c2a9143e0e9c7a483e9127626341f588fb078a27cc4e288ad11ae104c153833f051625cc1b880530c6e198c59f8c830bee10dc75182311a6e03340c883bd077e0b5416b8185034e1e4452c8a3f0f5210640ef8eb1032e066c0cc8a4b0de213c40288e70834f2ab40134191867e1e7c3cd87930f52009c28d84190252077c0f181ef02f236ec02880f900f61bf2029c371055224ec19f89f3138a22b41d385bb143606443cf87a30f361e743c9805300061ea443180270a362d4420c81e303de3ac438f80990e5e202441c8f0d0eae176433d86d5088a06240738137034e15442be85b0888b3c346dd813d01f2112428384ec83230aa449d8a1b047e0dc419f89f3138a22b41de83bf05aa0b5c16c8189030e062c3b186990dda07bc75881970336066455c8a4b088a19740c884ee8ddb24ec19f89f3138a10643d487ab0f5a2964376851b13b623144e38f268ec70dc41df818703120ef416b82a9143608fc19f89f3138a22b4420841903de1d8a420c371138a22b43d487ab14b220d40138f0d0e5a2dac374428b9b423d220bac2a9074e3d241f4893b131a0fac47d83c513e6271445688d702ea25cc1b88841123a373450d89db0bae189421e8c530f22009c28d828b05122f1c3cf872b0eae17ac3a584d309aa092c32e8bbc978f314c3d583bd077e06240c38bc7083207bc7588c550496292a5e3c5d706860bb438f874b0e622054786883490833d244c6837107d224ec1f588fb078a27cc4e288ad167621043c8879d077a0efc16a82d703123ac45258b6b938e276a0bac5ff05520e9c26e8175123a3b744ed8dcd141a3d0450d852908ba175c21e874d147e2b8c5e3833c8e9b208c3f586070d9e364a0bac2a9074e3d241f4893b082613742ff82a702ea286c11f86270bae1d343d7c5eb087a276a3a6cf4907d224ec19f83c5102a207c3d78f49131a0fa449d833f16d61e6c15385ff07d623ec1e289f3138a22b426e841303c607bc0ba8a1b0bae189c11f87630d3a0ddc1bc874c98ab175c3b14b6b85aa0a0c33c83228e9b) (q (ReplayFast.packedGroup 6 0xf141f4898d0faa24ea017ca53015600bc0a7855511d20a420a7c0ab0db627f415486a9029d07e61e482de829f305450940ab8e7200be59680ab001226340178c91055207e4486894913ae27441e382430db627542af858d029e27645e1822283f300bc64882a903f2244c17a855f0b1a0cac65841f9805e01940fc80530db6254c50882430612369c19f86fa83f301940178c91055208842af858d029e07e429b834503be07ac20b8b110baa12fc1e58309156223dc08c845709ed0c2612186330e7a0c221e5c9551e160bcc319845d184623121a2cc91055208842af858d029e07e429b8065068a0f1c1b58ab101be2b1a1a2c58d184e0cae2638c95162108860328413129e27fc4fd89df1366372c1b582430c660c2429b87830f161e243cd8b4f14fa0ef415c82b506260d1420b82211c0204bc0b1430984862a9a179cf0911bd07e650489511416090c31983c7044500be01781f9073a1b6c4ea41f9805e0bcc0fc82f58db6245a0fcc06505ea07e436d8a1111ea0f2c16f89350f622b5217ac59907d61b3433386db1aad0bce1ce802e85c723cc4708db711f100be171802f0db63a4415489fc85c737f415489d0805f16ec01782a9122627fc03282e312620f2416f81eb11e2305c1f582cc85c70fa4516884685bf0cfc6b488c4859b33ac36642b781da2ba2148c4671ac50a2e08e8390845b2a9411642878e121f4c262405380a62754029853313a5089601885be82f726dc703414f8abe23a2054c555029d014e2a48537140d00be60a873917c90026209802f00a6256446b803116d2002405482250ac22aac0b481130b1a08c4457895914360154124891d127613dc4e18357162205ec171892e850309ec52c880282f700dc22b84a1061105a60818ee0815302a40bd802f00a6256446b80090062104c5b4858d0ac22a1c0b440a980a605ec0178959050225cc1b483f711ae0024018841316d216342b08a87155602a47a4810f02263704363882d0f0613dc4c683ef049e1e6c01b8357077a0b4c184416982d220b41298ad8850305ec004805311ae00bc209895900622da42c68561150e2aac7a4810f022620b41f78295049e393a120c6690d1908962c68561150e08920bdc05311ae002401789590062104c5b4858d0ac22a1c0bd822582d220b45558f49021e0fbc33889c282d3114c0b4417b80a6276c017891d00122564018841311ae2da42c6856113e6271450d8633015626341e3836b154e2c643c187890bb22aac7a4879b148a043c1f783bf11f60ba427b89c3031610dc2458ed30bdd05a608984f8827718dc5b285f51d12018e01e8432801300bc02989590062104c46b8b6913e622b450180090cc602a4031823115b217ec5b2891d086e287c11d824112762c1c4c688fb07ea0dac07d8aa10f061e2c3c68a590f362a6c5348bdf077e25cc0c5818902761d6427785850fc904ee50184d10501018e0298009005e2564018841311ae2da4331813b0c8a2b646598ba308aa131c34886891afe0aec03181691c6504ee029802f12b2235c018841316d23a7c3c18a590012198c48e80ab027625cc5ef8a1f0c6e3aa45b284c70d12356c03181698ab6119209dc0ab00a6276c017895911ae00c42098b69140602a474f8783153609e43cd80090bc616ec4f989c5072a05ec34d828702d2270c4c68a0d09160efc1de85290ae2195411287cb0de61cbc2f08801111e11742c485af175a062409d428793b61e0c54d8a0300620a0434c878b14d21e0c13c89f3115a14a475f84e9086e10e421f8b3f143e223c2d587e482f702ac029802f12b2235c018841316d23a7c3c18a9b001205ec140ca0d02d3156c0a486631742147c233859f0c6e3aa436a84c71a310026029802f12b200c420988d716d20adc50f8009123a18fc50d8169049224ec222860482d3014c46b802f12b200c42098b69056e002448e816912e60fdc50f863f1d3e1e0c52c880304f60a0430b844500c505ee0298a0309a205ea140c02f00a6256401888d708262da415b8009123a05a44b983f71d3e1e0c52c880304f6287c31f855b1c5505ee029802f051625620b4ca1f0c7e22bc0b48787053a2a341d98071029205042328e8910590026029800913b5018e457867d125e24442ea400980a600bc4ac8a031436090c0548e9f0f1229f43c1879b14b227cc45689c50c6610f4166869b0bb2176c004897307ee200c6a58281131a0efc1de80d3038e0a1a004c053143600bc4ac88d70062104c5b48a030c66090c054843d059a176c2ec86990d363a7c3c48a450bde196451b87ad14fa1e2c53487c30f062a6c13c879b056e22bc4f988ad138a0e5416f80090292018c49d898d07ea0efc5d0845b0a3a176434c843d048618cc2f780fb031606242778baf091e11bc02e8ba680c710f4319833f118a0ac4028806305e610640ef817b01be13bc2bb85d50b9e13342cf85b5015a1b54188867b06560a42179c3f9195100262ed86990d3610f42f78031115a235c4e28a0d0a520cf454584e9164603ec0048577086223ec3988573040e368c2e781bf0b710b7e46b8633048602a421e82cd0bb6176434c869b1d3e1e2452285ef146e1eb43c58a690f0609e401888ad138a14942ad8a8b09da13a45918a0d14960024247843110621cc42b986611b460cfc0e481c308310ade0298a1b05be) (ReplayFast.packedGroup 6 0x267a0f1c1e313423a5c3328c2483c7131427780390bc609d41388df31286078c28fc3ed023d131652989a509de1314129824f04ea08c428f810f07dd147e4a189a1078a00c406f88c1070e28c442689950a0f15345f844f98d6e18bc4ca44c5898a269401c88130d76037c13a83c509de250c11883870f162d3c08388e50206230415f86bd0aaa157c4ce8c6b133e392c4af44c584ea13bc01c8813020e0fbc277894304ea0f1411881031182097c4d0897706d611544ca427589de141c01c851f04e209d46f98943006213145b484f9023d147e4d38a53134a131475a451d95f21b32283cc250b2e2a5a27ccaf90b321b320f1c03103c513be1c48b990971139e2a984f6898b163425ccce30d9912562af848f8b1a13da23cc107102511be5b480311285115631784538a9a2caa222c9a1124e08fc4834193837a07340c944399016188c3fd443184c61914168441984223a545b444178d4a1174314860a87f3090c15c43f786e20fcc38343f593fa155450343d784923902126c24d1ba50f2e2bf857909ce07ca1e4c6b714c21c1a1e3c59309110a4e01885450c5e10f435b829310990e9e13f872486770cec505435d88ce148a1a3c24916550d167998a10868715fc798433f86d20dac4ae432385aa0c8a19dc957095a25c2016c02d05490cae59d8d4318950c4e2f684490e850c2612d838c834302ac0d042f586d62d0216fc62f0d6e28d4732423384660a4613f8c38848f16040d2423d84f625ea0e2c1c51ced088e19e8cd9111d08864e288ad13e6270c2458ab883f312c46c989e283eb03cc37041f3974e17aa0f5c2eb16b1079664b8cb50bed063e3318cb30c8a3c6a0bfc0fd048e0e1a068c17f0d9902ae36c800880b70ef413d8eda805f005c62c402d98d6029c1988c69076100260178e6d005e3d240178e6d0156016c2c685531d06016c0558dff01be16342a984f7005e00b44ac898d06d60fd41e280090062055c2098ddb09320e042e68b110f06167c2da81ad042e2a6c36a83ef0cea0d7202dc3c5001200bc01689590062276c4f988ad0826280c2df854301ea016c48e898d07ea0dac65f87830f161e2451b879b14d229143d683bf077a034449d83ed11f607ac0c38ac708320184189834681a326342dd8959140603d44ed854313e6271417482d907de06540688a1b19662b6421b803d16fe13c422a84d309163322068c0f50a86092421e84bb09e21a6426985ed0cba332202dc02f005a25640048a0301ea276c2a183c5006202ac28189f3115a27140328da5131a0fd41b58cbf158e1e0c3c5878903d607940fa8a590f362d3c53e88fb077a0efc0b083ed01a624ec16c82d505ae0f5c5fc823d15961d4c0c78834805b00bc736802f1e9202ac01789db00120f1470183e907d624ec47d81eb005a373448e833f08321eb40f98d2d01a100b6017800907d623ec0f583e91276263470180ab13b6055c2098a1b03f22474016858d0aa637fc6ed84f716220e2426384a102e611e404f836305a226ec346402d805e00244ed8e03131a0fa449d83eb11f607ac50d81f9123a0f1405589f3115a27140ab84131406150c21e80ef00b60cec1a1802d044215dc27887dd0fce1e6c3a88a4f03230ddc485402d8d521ab450f8973053a00b202dc0ef087a150c0f581f908321ea43d587ad0f3628fc0f984ed0da2059434e805b077e314c1de818703220b5c65e42219436280c19b898d07d224ec1f58e03078a1b1c4e184c70d221a34310863f0cea287c33f809f014e0cd410b84790ba2167c28a86d5076221a41b8897283f301940fc40d1940616342a98e82815700bc36d8a151e9200bc068895901560024111893b0cde0fb447d81eb01da08842c689c3089a131c2fd8301095508864c6802f01a225641b583c713b60024506853704422b1c032891c84470344055802f0012055c20982e907de165433189c3098e088c2b585cd12f21752111c44d095606c427f4221805e03444ac898d0156276c0048a0d0a6e280c2688cbf01ea1e2c6598a6914dd03460178e6d005e3d244c683f5015600bc4ed8009141a14dc1e283e907d624ec47d81eb1b9a2474032833f08321eb40f98d2d02ca280c06f858d0c0502ae0178e6d005e3d24017800913b6283450d80d112b226341fa80ab194608841ab866907da23ec07689c31542131c3c186050d1a2084310863f097219d45a2422193b6283450d8959131a0dac1e3846513e622b449d8249154e1e0c52c879b0e0e0ef44b982d905ae08841248aa70f1229142eb86251c821254722865d1a79034601780d11cd908867358a1e81a302ac01789db0012283429b89f3115a27140ab8413131a0fd4110858d1e922b541e283eb127623ec0f5822312e60dc409a87850e0e0cec1a187930f2e1e7c5a783bd077e058c0af82d7030e03446a742238b1a22bc111839109fe098422b8667098e30341d78e1914be398c2074223823a042438d882c844302ac0178a1b13b6002450685371946280c7a483eb11f603bc30a833d025204d451f89731b2e287c7a085d708ba1d32055c02f1cda00bc65180ab13b6002448e80651436283429b858d131a0fd47a4822112b201541848da7067e23ec583893a84430f140328ad507d624ec47d81eb05bd053e09785ac815700bc48e8a1b13b622b44e2800914060e9c6d289591e92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc4fe85a50bae274448982430062226c4d989df1262125426782cd07ca260c478836b074e03dc0728847091614240c882d704fe1c843d04509947234f42bd818b0eae15d2267c3cd1305126e2eb8031080d125633a8493041e0d943648428874f0dac22e85d70c66090c018838507f61e0c16b83a68927124c24a835108161a343658420892b14040a28af08927126c26744798b4a10263ca87970f821f445d8440790ce1b521fdc24907b216ac1c2843b08821e0c69e8e2087f3059c06c8d4687ab122400d8011003210cc27b42fb8cba0bec24985ee843f0f942cc81638d9a13fc252801108ad0546155821e829f169409a85370c6601940f68bab02c60d0439a873b14b209e453e8d8d0a1a0ad4204869909b203ac6dd41178bae10f43198999166500be529802e81c303b4725402f8d7a265460a89a3120e1aec32189a101c2045c55f8559133e26544cd843d0ae623042eb862d005e0e441c782310bd620746688a691c49045e4ca80e10ae6230435d86431342149460a89a3120e00bc4ce8bcf08ba36dc4af839118c204a408b855f1cb2266a08bcc15132a1aec0708907134615cc460899d1b6e257c017839118c20e3c5e786431342267c0a781171d99053e2b9864303b205441f48a5481c31aec32189a10a4a30544d189071116265c4c8894307f2090c4ce8407118236946db899b12be0e744cf814f01c21a741ea837e81c3090c032846f04fe0a0c0a780e108ba00c42eb862d0b4e11e4303849507f6205224ac45d048600c42eb862d130a39142f5864d149610ac38285a1171239a223cc031104620a457187c30fa23914734812f0a1d11be3168703169a0ad2203c45d048600c4292862d1116265c4c885630aca266c4cf84d1087a3b0460e8b010a161efc77343f9957e266c48389431b4a2e2c46043cb8a2611920c6c18d13490abe31886b6844b019429f8b330ece038e3198d0915c628fc5f68c4701c60f2a0a7c5d700ca117431680310f061e2c3c4827910421f0c5228c490c0e39a42398e411c8a09fc141864d0982053a0fbc45d0c5a0a141b4803106fe1e0c3c48a59104229f459d83a50c162ccc2048407026e177c724402f805e265208bc5a5134d014e642833c805f3b1c24a80df03ee266c21e802f133a0cf43f387e30f1a2914029894314a6241c31982431505014e2b98d1a805f07dc4cd843d00a6178c24a899f022e037c5c588c1044a1aec52986210c7a241c4d1802f18fe175c0908c5f088a17ac40e8cd114d211e2112c495044a250a0fbcabf00a6298c4608a53120e01943198495133e15241ca811701be222c4cb8991133a11bc4a183d5048615e41c381e703da07dc3c5878911ca2d3c53e8a45020e05841fc82b510260c5410e8705025e1d741578e4488df26740298a53120e298c4608495133e037c35d811b0c7a31ac47289a304f6142477e870280a7014c4a1846f133a22742b988c112be36dc2bf446f80a6250c2b988c10bc612544cf8a53120e02a44cd8c7f199e11ba054c0a90aaa3542237c0531286294c4838573118212544cf80df08de11e65cd8577097111be21e80650c6615243f387e30e161dfc6eb85c508e9014e23c89a308ce00c44af8495133e037c4d3846f044a358c46083d5133a014c521845d026a1e0c13c857088f3037c24a85890062257c4cf811716d2230411283d511d2290c2aa878b133a11945a78e4b1e1e11e4472458992be241c234857f982a268a24acb2d134212542bf44698ed61e245228a7d0c66090c2eb8e1b166611a42f544958ae6250c2b28a63092a266a2bfc39d13362cb44d080df0afe1ce44ce8589182a164a2bfc94307aa0e744cd88c1165a26844a18da5120e037c2bf899d0ca6257c5ee859398d608f44d1457f8c9234d205bc45d0a6e019412180310c4a175c57483870f061e2c3c48821169e1f0c53e860702c211c42398133087602dc6898286892b2a6448382431b4a23045898b8b0c7a267470289a2822f045c4cf803b007215fc2c98495128516ae5848384892b2dd452988c1120e26546d284951335164e01c803b0afe045c4cf800f0ae604744cd85930e72294c60a802c8b2715cc4ca874501be16244ce85591b3116262b988c112be150c21e84d1026a0cf469987dd00ca09e44838db517ba268a08bc03b0072037c2dd857f0b12047408b88e5133615cc2f186bb071a346c52986bd182a18841f489a3088a175c64345898b76250c0188b69128600e401d857f0b761624472894307aa037c46081ed0af1162608c82fc8aff268451386430bf915e65298907132a090c032854915d1089611289a688df11bc2b9c57316ea2da46ee8e870aba3b5a2b9c1010222204c5ba89a716d21aa46ee8e8713460a7c5a145718b4a144202dc3710dee1e6402d83a08aa322dc1e283e307be22e445d836b04762caa28fc5250a823a0c46644ef86d62caa262c36b04920f341bf42fd806216fc06d41e3984a2e6433684ff03c617ea016c02d18d509d600481a11409078e118803909de09d426281e30aa226841388df305fa0c0c4d389071286269406f83c5070e28c442680310c621adc292888d163e147c2c68b19184a175c58884c7134624bc33e868c8aa3037c13a83c509de250c11884c5120e078c4d283871462213401889a70aa218d44ca4551934a1adc62e85251d0a) (ReplayFast.packedGroup 6 0x71212ac255043e284c284858d0a25142610f8a13115615e43ba834d0b7e198c32285088b7f262c12a88d501ae287c0608957043e284c2c68c3f12720dac50c824908aa27622bcc98b0182255c06b8a1f11aa00c419d83e511f2295c518884d06c227642a685070d6e286431086630a1332cc348849919590cee1b0842884ab280412a81a11346087c50983610c8a079633181e4820b0d4408242558342268c12a83c5043e284c060895706c231942df42559432235406b8a1f0182255c14989d8820b215c3c688d5018215e44ab40d78d6a142410f8a13020a288446a89d90a8603044ab80f5043e284c4f789c1115622a419d891b1b4a019450c83510cca25c439c8a0b131613441b582f519ba2b1c2bb87830f16077c12a879b14d227d447c839b199624e42be81e9033610fc06b85a68ccb087c50989d90182255c46a833b12360d44032854308ce03d43328a0b0ab2290c3c58b4f180605821a8c21f14260d44289466591aa03044ab80f513de22a40128a8f1a3e15dc289433b91aa150c060895701ea087c50989ef11521ce4692866512e2009468f85770a26262c200833a8ccb087c69288d50182255c07a88ab15ce2e3447c8a1913160cf41b583cf1195194e5b18cac8bfb3a540b78afc8af333744c545138182255c1e286cd195a262c33983cd127109561f28254843f15e44ec8a1f0182255c10f85fd1236090c4c5836b0a2623e41e7837f0f1629a45a78c8f171e23545318a008a27144c4d1861519590df61f2859906f918563338e288bfb15e45298a1e8bc30f946e445c986d6092422a45c586c2198c322868b02822bf433f45bf91f20f3c4c545af8aae13ea2d3c36b0781168e2cc866316f5087e50c8b2d043d16261f18af68ae703044ab836b13150ade2a48065056d144e36d8a20873b18bc4ec40c1944203042c442fb813e029c10c42558d9a19b465640c187be03020a7c0570e0103060608a19029e284c781821f9bce287a0a7c0c11432198c1a886cc818315cc50f814f14260304082c39d140103060608573143e053c5098739179a276408289711a4a04d417d88f901de0cf43f3870b14a6360c48d414f84aa24e42b98a1f018204144b889ef11521aec35e8a530c42149448d89d9047e01940a78503157e280407187370ece1efc68388c5056a301c1a083151325053e11f810512e227642dd85e302ae27bc4e08a0b164215a4510814f11f2046c10f42558ae6287c06082551402169c28989ef1152164c50981ed0d7618844ec843d1c4a1f743f387e30e16291406d8cad071a21ac413898b091608c448d80cd0b4634fc0f94593945a32b22bcc6d7144115ce6f38a1306a20df6366866719590d462c88cac85f70d44082820d0b2a10a43668329082232b40ea84a90371095655282551836164c1c540c186a223542d783f10566030456d86bc818315e4170837d0b5e2f0c4ec88ab020a0d442b980c1142624e448d823f07e225c44e08429066e25341b28a21170607644c583710656157450585a509a216fc0bc80df021a0cf447c87dd0fce1f8c1e885a30f362a6c41a877d148a0ef417d86d50bb20b543e445bf80ee05dc5ad40c184261ce4589856508520ca406080ad03ba1a1c2e940c1813a030472345af8af215cc49c82e106fa246c11f8a1f0c622edc500838f01be16bc5a4843d13b116be1338a1e86fb2b7c1be880a8af3286417085788ae70b8460d82550ae5169e296853f1a49144e28988f88af319ac6b9857286a3108c455842106a223e40fd894c86a30654210898b06a232b406d838d071e22ac2d388d5020a25c420083f906e2284c78e8579154a280471f835d141515e601c81210b2e221a1a8c8ab06a23a52082c579020a287c45583df14421b5c50985a713f2102c3ba45ad8852108c2068b0a8b4f108421183510ee9164e08e880a838b071450f45898156268a2bcc9a30aeb02ac51041058d6a14242c48579071a0e3c01c86bb0d7a15d40828195024203641d982bf18c104162bc838f071a22ac47c810519a627b410489f88b1315e41c6838f00722a9408a880b0aff08a455f8ab68af31ad41ef85098a12268a2bac38d071e0b8401c816b10162b7c63045738716044440542678a82276212ac26704aa202a289cb311836041465c880a8a1f043469c450980122882267c9ab135d0c7605580da838b1b6451041518a9a2762058c1ed056d0266317806b805e2692012c13501ea0da401887dd0fce296413c878d0e1639bc1d28bad070605840af81c5063a343401280b100d6026422e876102a1126e018836b106912561f28af68927050c29044078f9a310a1d3c4070daa1a643f642cd877e0ef40c38189137d0ace5298a6305662cb44ff42b3859a253c60a8a0105661af41ef8adc85670b344a783df06ca0d4428081ff037e028c1ad8931066e244c50289d113f2108c4b481d913060acc195cdf71bf10ace14285d70d5208fc319889b1366277c29285650aba27f44fd84790b4a11742b78d29080e38544158829026e19e43b787c3056639a452642cd940a244c4e882cd12d20da41d3863d1402119c528832b025227ec2ae8520874f0da44e886c10aba27ec1958c1514010cae22e832a859b2e2c4fd891313a218cc60a8b750d7a28044fe852508ba169424d8675059a30fc1f1835b0926083c21442cd9402)) (q (ReplayFast.packedGroup 6 0x1a8435b80130dae084c00e404b81562b244094049974205242ad8e98807f10041b8843514b22a6c28d802716761c1c13d81290b0e203c2918675002b167c36a4013801620dc21985250a8a21dc247875e80170134005801500261f6c00a8013001600fc082804914c620da024c0150026002c01f8049101e04143fb82e71b6e1bb2024c105009e012c2aa8520807f087c00a800b002600fc41b87f700921fec08286430d760412024c0150016004c04d80a5014614043ed81050e5e1574407804902162042024c2e700920054005804b00260c44387833c8217041400a80130016157440784d1087a095400e853b05ce0dec08587fd0b0213a43ee88210ade1bb201fc00b002a004c3fb8105165a0054009800b0136029405185010342204c1738255003a041444b803f0ff61f6c6d28c7f10221ff41ee86ed044a08c411f838b0fe234ec1ad81ab0609095608282e7014a028c04d80150016004c39785250ab2157c2b2880f0a021f6c41b813503421344409804d0fee095403287fb087a3694699881101be03bc69c87fc8e5f1af4082c105115d17fe350800882a317fc0a845c58bfe1712393c5ff18c100b62ff802c86bb17fc1ae42e38bfe0b8a09dc5ff1c2d030609d80c08e4b365c06047219c760302384ce6b01811bf62ff87e88df7262406046f39ab60302378cea901811bb660a80c08dcb37ec06046938d260302370c5ff1b391b6e42780c08da317fc61946bf8bfe2f0a35cc5ff165d1a262ff8a3c8cff17fc5c1467d8bfe2f92338c5ff1bb119ae74480c08ca73a74060464b9cea0302095c12b018119062ff8d7e8c7f2d94060463d967e030231dcbdd018118e653980c08c6f342c060461f8bfe20fa150c2a101810a6e14d80c08c27184c0604297852e030214fc29f0181186e33e80c08c231844060429d853a0302307c60f0181186631c80c08c2f18fc06046018c7603022dfc6410181164e2ff864a854b17fc15245878c3e03022bac619018115ce30b80c08a27186c06044898bfe19fa233c5ff08cd10e651580c0878f18dc060437d8c7a0302165caa90181095608288af05ce0e5402782a71b6e2584455421f802a004c0058813020a0952026c105002a002c009804d10260024459404d820a22bc324804d00921802082c489002a004c00581050b22087a082c00b0026005408287fd05ce1a9c45986d90dae22344518c3f10fa0df4440851307b20f1c5218a31109a10e435b86210596229c284c6631b9d10e62928e2f113e14d444943c78016004c00a81050ffa30fc43e888107b2144c17386a70ebe0f1c0928a430f1a215c35b852b0a8a227c284887286fb0f7c1be43c7987e013c02680150016004c310843915f60f1a21cc621002a002c16588a70cc607942fb836104dd0b2e310804d0092005400585e30c6209dc165887a878f186c21c4105802a002c009821f078e04141bec37d0d99041600a800b00260f94082451381be0294051809b0092012c07d80ed0a0221cc2b087768a130124025855b0eed042e1028049002a012c0858178873b379405982b486fb199c244435180ca3012165c361059503c60788d528623037c07d8179040a1ff2173ce0f1109095600487f8843f00740c7c6d70ff1041640986d90ff1035e00d82e6818315d44d181050182255c0c78255140203ec47c80df01ae15d432989a2831f035c10f8a13031e2dd450f426787e221220c7c18f04ce282c12a8a010182255c50c824913b20cf428987e70a121e342b9838484ab087c50980d70ac215d44d1821304a9099e0c782671402035c10f8a130ab615d44d182130b1a175427384991bb5099e06b821f1426156c0608957031e286412485751346084c13383110b9e165447c846713b20f6479e839d0a82164a188c21f1426035c2ba89a3042622ac2da894d084d099e0c78a191442035c10f8a130ab6140c35a82e90aea268c10988ab04ce167c2da894d0622027c26685d51c2e16545fd864a86230fc40608957031e286412485751346035c0ab8031115627b40568971067e262c1888b0d079a1e0c424879b15360efc1de86d501a6071c16c867b0e6604f2133c0c112ae092410f8a1301ae15d44d182131156173c1be859513da23e44b889d907b20e742a08d9a831f161c50585bf1402087c50980d70aea268c39c8a1f06a203042ad8957006222ac4c5836b070228c4426818f0b6a25340f2862104ce1ada0c7c57513460304500821f1426035c10989570062173c2c8818f13b2246c332c5411491161e2c38a010b7f035c10f83351425164e6cd89708b0f276406b821f1426161c5898a1f0a2603044ab80d7043e284c5898a1f13160dac28483810f1629a43b884371965144e29480c112ae00c448d8bc50a25161e29480c112ae00c431086430c8a287c48d8513847629242c388570aee1e3428983868af329c4695450981ae15d44d183c5043e284c10980c112ae10a41a98939079a262a1bec2110f8d0cd62b08e8484ab2c4465641c583ba16e20a8c3350cfd0416284893881af03044ab80d7143e2354018825502a228042a2837d02a20414500415184aa246c0e28a31109a03044ab80d7143e2354018815106fb2f1435b41c5843e284c2c6851311aa03044ab81c5134614241be893911f208ec5cf4509843e284c1f1859284ab09544d181c581ae) (ReplayFast.packedGroup 6 0x5de331863e82db1dcc35b407f80fe3acc4cf407f8002254c1ef876900fe27f40698cff032a04c41b0821b08420bec0e880ad017e031c2188a11071a08c41b0816d0c2e1d64348416d96aa2752098c00112a6044478f40d380022a7c4a9407f954a0074767828a80031b4449a816d026201fc00080d3133e25b41b48a1511a205dc50a88d10062355c4c386671c5223d452b8a31109a216c35b41778c42355c4c38a95079a2844124845513a9034e50a8935133e034c48b88d102ee215c3c6865311ea16644c3836b079a13141c08a1101be180a0bbc8d100620d8438788f5130e03b452b878b169e216c0fa86b681a7285415380310f0a28c4426885b01a50006368893502da267c098807f142a00c445089b913ce05dc48b80010f0a1e0c518879b109a034c25683f10816133c4c38735015e0dac1e68501077e0ef41f282d505b223d40c3818b1572122c6ab44ad96ba14c2069c4ad122d0006368893500fe04c40b68177122e25b43c2807f026205b43688177122e1d6403f8a1500621e0c52c816d133e261c5a886d1126a0f343c4877b14fa1e6c1b4823b114226e44f38a170a36009c200827d077a0efc16c80d3038e355c2458e2911ea062c51c86e7157220bc61a80010682197c31882b88f0b2d1c4c34177926a267c50a8177086e355c22684a10932284412483610d2238a430b88f5130e2c0c52383f482ef24d44cf817714291dde0c882cc8ebb133c188472f8e6a06020bbc0310f62355c4c384f709fe0f34292816b01be040c0bb8113090e2bd44b68a43146221341b08f250d6d1bc628d8027051e04b466346d1826205b42e2899e8ca7295c4c345c58f6230fa1fac36b079e0dfa0b6c07f02d90bf60768ba882db3b2450b413185fa04c403f8a1507ea05b2271c8570f1a21347408e5e87eb245c4fe80f500620fd427188570f1a1b42271c91713fa1514256ca4913a904c603f8a1502da27f42a280f500620d84098896d0e1e23d44c38a570f1628c45a7884d043e07d60fa862913a907d614e84390766014463741318eb200c407a854509c6087c3108a1706d20d8445089b913ce1a2c33a85c514222a041e283e307ca261c1b6893511ea10043c1878b095a21243cd8a9b14d204c40968191077a1b5439482d9198a201c4028a4b004216140fa45c5806203d42a284e30a0e2752271c857109a1e3451f8b0d148608c41e28af71422092449a8c3f0aee13c421e89d4864b0c94397416d80fe23442718917142a27f41b086f112da194c2e28b2514fe109c36d8a5b015a17f40a4816d0532281c57782c70c8a08c45088e0513a917161b0877507c6261c1b585e111ea03ec1bd84cf00e610e44ea85c50c8a28442eb843d0eb917161b084cf00e610e416882cf16520eac3da803915c2171400e47758a02108420587348ca718844ea86290ca61d8e36d8073099d1d4e26784268de30d842f088f5160a27f40188d2b17d628c442686b70c422754314862f1422198c378874f0c7914761ec8eea89c701fc50a83f5054e27f428e8a111132138a368cad10705138e01889d517d610f43d286b71692196442680fb147e2b8c47a84e307ca2f0228ec3f513fa00c44c3836b0a3a0dfc518884d13aa2fac52443f58462090c11d8a110b1224d21a2c45b1769035e28d8986816f0514056407f816e01fc20982fc80ff02dc4fe8b2d133e1d4c46889d501ea28444cf843d0a860d1431d85d70c4a01fc2bb84f10fc6291436885eb0cb208c4124893507c60d4c5b3830f060e129c19680d680ff18942eb843d00820dac3ae86cd0cb21d2c1fa881f126a1e34124807e8ebb0f141f189cf0b551d4e5088b8b140e1d4c020836b13aa1d6c1e283e307ca24d447a824901f62c6c19e475b8d9a1d663338d568ea72754508857700820dac5c58a0709a210f429484e90fba1f9c24d878d0bae18ec48b82431aae166c47a80fb0c330f3c1c2451d879a0f3c49a88f50cde38a46ab40b78d6a137450b8009133e1ec41fa89350a3a298c46889d51aae11343368e290bea23d405b86188a3b284479b86b50012267c3d8804107ea24d41e6836b09ba1bb473e86590d9a0f9447a8a6313aa02dc46843f587c614744f88889003a19cc00c40b781da0f645968a111e6e22844f380b707ea1af23a6c73912a51d2608a85ae8e8b1e3426243a7880619e41d3406180c2290218bc2791042343a0e4c423064e073c06280ac80d30a141b48031074a2f7c0e48b3517660c5c059806886330a142eb8369006203d44948b0d1c362f6409a81310f061e2422f882114fa1eec18c8bb300be1c8a2d6c35f1775002e00585ac8bfb002c2fe474180162aba20cc00b0831018e00580628183002c060417b801605ea39ec00b1dc51cee00588448d27002c349473580163a52329c00b0ca51cce0058b0a8e5f002c572470f80162b9a375c00b1c0d0536005814c8c73002c54245178016145a2e4c00b0c7115be0058a5e8a03002c4fc44e7801627d21acc00b06b110ce0058432890f002c24344cf801627b21c5c00b13d10c460058966860b002c4a640ad801602b2173c53516dd0b361e882cc84ab08fc3d242258b1a139a10fc5450d6d06ae1ec86ea82171dbc3858ce100ca133c0b0410587ca166467440a5879a1722051c63508a5026e2b1817c8087010c3f0404f81da35ba026c0ab1026))) (q (q (ReplayFast.packedGroup 6 0x277c247c7b1091e1b322e8c159129614942a685411192277c10987b10b99173e23f8093012e11dc23e809519f602ac4cb89cd02b211544a543838706159444345cd87be16443c783828b97084c2c843fb82b20fea2e3c3d10eed0c663138318807f1ab401f44618d5e11820d3c6b1034d0e9e35783a685cf1abc17343518c5a0d42022c0451b15139612184e480c3152403044858d5e12122b8c6ab0ae116b610785ac8833027c20c42a98bfe0aa22ddc6a90d11159e2dd8566843316ec10c459d8b7616722b6c5bb0ad915a62dd85688b6f16ec2db40018ba600022dfc5d1000116d62e780008b2b173400045918baa0002108c2110001085610a800083fb07f4000420184020002101c2030001084e10980008b1f171c00045538aa600022adc55b000116362e580008993132400044cd899a00022c5c5b50001131e26380008b13162c00045658b2200022b0c58f0001081e10380008417082c000455f8b2a00022acc561000115562b280008a23156400044b58abe0002106c20d0001123e33383838036006400887a685d7265c0f2c0ab13ed05664fb81eb096a243c30b855500020bac4f981590a4a153429a85411192278c4ef838304262c440f28dda87070bac11289f282b30bac4f98159044b1b644cb415980620bac4f981eb096a243c2aa80010b12212c42a87c310ae1e3413c8617096612c425781e513d618bc239846b086e10f44ef848f044a171446489e3125a142c28882490d3a05641c145898c2e1adc36c862f132e27ac0f2c361196611340f2455585d61b9c4f944b585d627cc31a8031095e12c425a88c90aaa162423584370b1a277c21e89eb03d618f22c6c43713ee123e17589f3091e1b5c000448f8ac2123a2c4c031095e12c417589f3096a232429285470a6a150400089df13c627dc36c8997042616345888e831bb5155601884af09620bac4f984b511921f143e1878d10aa292429285470a6a15044f189df13ee000417589f30db2265c58e8dff0b8a23b406f81ab125912d631a854d00ca11cc42986b685d71aec0f5837c83f329ac6498a8883d707ac4f981f9139a0bac46485490a6e155400042eb85d627340fc81eb13e612d44ef85290aab1ce44f144b583d6298c4f942eb939a07e40f589f3000214ec29789df157e278a0fcc2eb13be07e448781eb13e600c44e682ab171a27aa155c4b5096212bc2eb8625087a36420fcc1eb13e612cc25a84b1095e00c42aa81f90fe61fbc3c6877f0f8227343168ec108e618342bf89eb05561a6c1bf83c51e0515560f589f3096a12c42578031139a18b42aa8b8b119203d403284730f7a1f14410878d0e1618342bf8b850d36077c1c18285183e08ec4b283c50a2e24b22aac1eb13e600c44cb82a913ed0bae0f589f300620bac2b18555119227344f1833514a6243a19ac4b3096212bc032862d08e61ef413c88210a161a642bf42eb83d61af44f941eb83d627da173c5bf177e0b9a0f5c2eb0bae27ac34d8031066a243c301899712fe07ac36b80010b120f141f1892d14ee1e0c52c86470cbe23222c4c6630d9a16342c889cd16e2211a0f5c8570f1a2d1c36b892d00020f8c2c481eb04620fd219ac2eb0bae27ac34d833515b2191442b8231135a2a02175c2eb0c06265a175c0310da227ac311857f1042212c415878d0d6e27dc36b80010eb224b41f185c505d6277c476854501f623241098d770a02243c3b589648eb31b444f58623006215fc415878d098a25fa393c3d914e91b460188335109620842bf862913990cd639386d1119227345b8833513bd1c9e00086e78dae27da368c0310cbf2734329c54d16dd191e31580310d6e149432389df0ca6278c29a89cc8ca700c423389cb12ca0da41428c030749191e5b889cc8c071b644fb45bf8a6a12122bfc4b1096a181a298c00901b5078e22681e289bf0f344c6443982ca05840e18bf8823f005c007811e85f71cd414c8b5f15f90a2e3b18438826328cc52b40d7841e3d0a069c145065501fe21e86de803b0504393400180fe00044cf8009142d000603f8a150dda01fc50a800112a6034c5c58a07003a28441ef8f21122e0a2c2bb80d70d7a298c29289fd026227542688935047e2c02069c07f142a1af406b88f511a20bec4fe80ef0a4a0a2c2bb800112a601fc50a83df13aa1aec31080d30c8e16fc50885d7087a13c43f18a45182217aa069c00112a60f7c1c682fb00fe285400089530ad2034c06b828b0072048406c84df0262295226fc3df05960d7478e85b7065f077421142fb8f620a2a0fac3df071a2a7c01c8a5504e615fc6e140d78002254c1ef8ec30eb501fe17d8ec305f63acc4cf81f50002254c1ef807f026224d406b896d071e14041978431095b187c6e144318eea07fc182432f87be0e341c7803908aa29541398dc302ce1b92098c3df0cd20d6c19740d780fe245c3538a17086218ac14281310d6e035c425443180fe245c17d857703ea27f400089531d66267c22a8a1111321a9c4ea8beb0d6e213451f8ae3086111561e38afa886310f411f8d310bd50bee759899f051700044a983df0eb504c603f89171d66267c0fa89fd17c60074508823f11321a9c2eb8285130e0dc428d8401034e1e4426f8f1281af296406b401d8002254c1ef82e11ae600740988f2c83eb00044a98eb3133e0f7c6ab87b1110d) (ReplayFast.packedGroup 6 0x25a477781bd95820d42025c5e3185900ee2f18c2d03c600ec2fd86cd093e3b7a01dc03b0d8e2e1a01dcad900762634025836b06f6036c00481e3140632944e189a5123a17ec2fb84370932127c22889db037a0fc4201840112e60a1c61f8c43092a24ec1e288fb047603ec1c2878b169e29a41cd88d705ca2d745ea8a0c8737024c07d854300ca0e6c6708a8b08710a1e01d8ca50c7d06f601d89c3194a17ec24f8e570076270c65285fb13b6127c21b848b0096078c56c891d01b6280c4c686cd012600244d288ad138a0dac1f283e311f624ec07d823b070a1e0c3c4879b1b720ef40c8818b03120b6451c807b00ba1c02025c03b00962b2401d80db02ef0024035404b98ea2e1c4ac403b8126078c06d86b50d4200ec02581bd10fe25044a78c75184e17ec2fb848b086e126424f84510c4225242a086d70d9a38a41e283e311be05dc322892112020c3449f86b71096215c42688550f361c2c51f87c305ca22ec03280ef02ca11d40b684f119c207840cd82870d3a0b541e042e584260b9430f8124861b1a845128eee837b06f41e28ac50032006c0088d6108660f3444a85fa837b178c0de8019003600442198c2d0bf506f633685f70c4217ec24f8499086e012c0f180db0d4206f4186838114621b5c42686b70a4a34142c882130a3e231a186c69d06d6260c4be854102d906f6336804b03c606f41b58e2905d506f656c81bd0cda17ec22885f70096078c06d8ac507ca0c346f786c3146607aa186c30d064b1b5c109430d85d6037c310849f09321a8435a82e5064a0c3442586b70dae14942c8432591c203ec4b442e5864a05140a481410b7210cc2df856703060eec03b822f013e0b921ddc3ab060a109a192c3b1076605f42068df5009216e42b385be861b1e6c52c80270802146c09483bf077a09ec0c282d3045e037424342eb930603ec47141eb91e2307c45a41c39686184c02441bd8cda17ec24f88890097078c01d80db0d422b646af8c25120e250c4cd89770cda13841b585fb093e26542a08a4910ae1e345a389271cae0e0406f80fb11ca0fb45a9830d03760c940de403b87220e341ef803b01b602ac56c89068077024c06f804b0cda17dc31085fb086e036c35081e300760334080838d0a0a0f7c1dd81eb015633444ca888b132225dc460854100ca087c0b6884b10ae213434e84d10f361c2c4e38b7719c2058408581c30b8e100c5fc403b81b6078c025866d0bf617dc24c849f0076188421b848b086608741c6850507be0fac09082eb07771b644cd42eb81260f7c1e280df0d4202ac6688995124e222c4c8897707761504524816d1096213434e84d109a613543cd89c7133a28e42ad82d90b220ef420c8167080221944af404b81b6006400d80110095078e06d844d03c617ec33686c701563094175838d18e9078e28485f10962165c36684b3089a12c42cb84ff01b60e2429584090db2078a204c4b3089a12c42cb84ff071214ac20480db07ca1b5c23e452b81b6256400482eb134912ce32185088963113425685090be2036c00c801b0156204c1758c2707be1b343d886d70f9a2a7c27986bc895f02ac4ca44ad807200442cb84fe88ef02ac6124409889a32ca175c44d0bc630b42fa86450bc630b422685f50c86188420481570b460baa204c44d06f611dc26e840888fb1ec423e85591d0511f622687b109fe2b3408f866d0bf61b3401c83e304dd0bae22684dd01b60dec33185fb04620bac27f8c3f0072047c137440988120f1a218c4c70b95102622684770c86113406d86630bf611f42048431091f101c23fc6d70f611026118844d08ee188406d83c507c61b2474184ff0a4a155c0b58559007209bc11483b3067e2cac75d8973131a24744ed85a5050a1004204880288fb113423b8621117e235c34b88c70862147c2a844778bea17e4336866f08a7006c65744318cc61b321c1c0ef1ae2087a19ac4ad071d0bae76a82eb1386006400d80111ac22a443ed836b079e114a175c5650b2e0b9e36b8a02855710c4280415f83be18e40af812915e5089605588d883d7068449341e5840602b20acc3f90721032626385890b29024e04982ea812f144435e4093812605640f5894b07be0e0a04ac5650d99024e37389f302b2024c4e68b2d0d7a2afc4f5852513be0aac35480da812702544f980930c86025a049c09513e60324049815913c61abc4f585d70afe20a43e881e513be089432489cd121e14bc19a8a631191089604a86bb13e5079625984b10a4e364a064c09513e6188435d4097812a05640f5894b01b62bec0048996812b1b9c049c15913c61abc0f5894b08fe11f423b8097012a024c25984b1044a07944cb84af13e60324464853905ce277c6c982791096087c310862315f633ea173c15903d6252c1ef848e8193056425980c90ab227344ef84d105cd03260ac81eb129607944cb83df0426108c21483290d5e12cc25885cd000215dc3d880c913be02b429581d917a63612257c9e3095e23242e7c5550d7912be0ac86af08fe11f423b8097012a024c35e8525096a27344ef83350556243c5c68cfa844b173c4fb822502b207ac257894a8b9f27dc0ac81eb129600244cb84af87be0cbe2dc81d3065d05664fb81590dda27ca0acc5cf139a05644a584b1095e1a8431786d90dae265c1ef85d10d6e21543e1846b087a)) (q (ReplayFast.packedGroup 6 0x2146d68b728103028c0258017012a036c03186a9030a0a9c01d81e3010204a40a480c11406283426885270b4a14343f58a3f17aa1022060c04b002e0a1a051c04b002e025406d815f018102061d983b1081602d2031c01702be012c06d8063012a03040258063002e0254051818503c600ec11880db02c2263450189db06d614ec0408e2911f60f3c2c083850f162d3c5348c8f17aa13c446b8a0d086e2d0c0858df50be9020606f80f501f6235c47d85c9040a36b404041618dae0252031c0630075028e01d80a300c7006400d80630c79028e00b815f0096036c04a80a301831b5c4ac40a38096005c04a818503c600ec11880db0dae0cfc04a898d14062714456897313b61024200853b079e0fd407d85811b121e0c3c588491d7e29643cd8b4f14d2146c1df8c8f09e209f40c3843f1815005e0c282a703c6057c01d823101b60f141f283e308a6122c051898d140624ec4ac88fb06d603ec1c287830f121e6c00b897308020efc4ed81890441005e0f1815f014625644c6836b007608c41e283e511f6280c07d83850f1629a45a783e3030a0a9c22980170d92012c0b089db0386235c5c287df03be131c06085bf079616420e1c9db01f6172404e820f02ca14ec2c08bd509e2283421b81c30be9059604e84c90b7e16442ad85b882c3078c0af80a312b226341b5803b04620f141f288fb140603ec1c2878b14d21e0c13c8185054e0f8c22986c902c2276c233810b141a2f5444782130b3e131c2df416183c6057c0518959131a0dac01d8231078a0f9447d8a0301f60e143c48a7d0f162d3c0c288d701f6276c37e8ca08147057c051818482172d74024c40d009102d611482a48147024c01d82a707c6114c05189490c6a078c4a7854107ca237c490887f128a250406d86a1002e2924425884d10aa1e6c4e387c302ca042c49f830d08020f1c31e86f30b8e10dc22d80b48217024c01d82a707c6114c05180db046225040f1894f12420f9446f89490a8218d43508a4910ae212c3cd884d138e005c0b2810b11761dbc13c887f128a1b2402582ad04f608a41ce826f00c6171c01a863d07e212ac5ae84c712a21174533410b81261dbc385887f128a01940778ce102c20ad408585c7025209ec40b893e82cb024c06d803b046225040f1894f129215043508a49109a271c42b876f0e1621fc4a2869b06e20ddc1bc893f0dd21cb41c188bb00ca03bc670874702ca058419c81e1025e04fa1c1c0931292078c4a7854101b61a8452488570ede212c41082790c6a21fc025803b04620ab413d8229073a0ac403183390bea18f437f8df5082e06fc0248950855b25241d98b43025211941d1895081470f940f1803b04620f141568a31109a1b0c36480db0d42028c07d878b14d20e0c52483bb06d625f21ddc1e30d920e0c1e2804b007608c406d8b2b0c421b5c2fa84c7086e1a443b8841f060a274c1ccc58b0b7d0e0e2928d050a8214f421888c68147260c4e8836b0146292446685250a8e10c2175c4c70b210ab61bf8387051f0dac175418582be0ab40c28383123a024c01d83e3120224141b58231078a078c48983e511b603ec1c2878b14d21e0c3cd8a5911fe2424364848b0096036c48685410e520e6410e83bb1656240c31484010a360ef418d828f05b2120a1ddc03b00960eec31085f509321a4420d8cd28777078c489890d0a8224141b583c5007608c459543a39b6603021ccc01704de018c01a84ab0dae131a00bc00d002e09ba1c1c3830559088604988ad138a0efc1de8191030e062c16a82d9044228e403c843f029d0e0e025864506c21d3c2fa42e58e420a745c08464855b012c01d8019003632c403186450be906160c2864500962b0c2fa42879bce02520c2c04b073202520afc18502be00ec1318cb101b633dc36b856482bf036c0c286a105ca0a1c57d862107be00ec12c826d04620ab42a782e1117e019410f8857078e1dbc599815e855b0a1c17281850a82036c3508afb0c420f7c01d8231055a0e0c1dd82e107461d1c3bc821e874718841d188bc877718841d1873e87070b9457d838300ca0eea1f6ccc309a2332c5f74383850e0b940c2854101b61a8457d86210706087c63b885687070eec57d42ad8a82036c3508621055a378c1c142ad81b61a8431083df0076019415686b71096296428d83ed07770f7c01d82630096078c1e383bb0d990fb645e82e10e7d0eee1ef82ab1df60cd21c1c33707be00ec06d83bb02be0b843ba873e82bf18841ef803b04c6012c0f1815f152222f41e38e290669057e2a080db0d420f7c01d804b0462078c10f82b510ae09ec38583830e7e0e3c6e1850101be057a1c1c3df00321c3472d838301290eee2a0862107470c341e3418585ca0a1c57d83df007609a412c8263009608c406d8d37123a24ec17088d7077625cc0c28351078d06161ef82e111ae263420083710d5a270c3b28a590f360e8c09483ed01ba06146dc84099c5223ea1f6c0930eda2d3c3b2879b0ece150c45689c501be306467089c70b8d0eee1c7861f078d0b9657d82e513b50e6e1b88401050a2bb2172c03b04c6243431083df0076096413682630096078c06d83c70d9a1f6c4be801905c238a42b283350a960c344b1428795f6078c4e8803b04c6078c48983df04da09643af82e1119a260c423804b0462036c1e38e29066a) (q (ReplayFast.packedGroup 6 0x153e367860c8a970b0417d800b0a1205e40c081130762106c267850304d62eec01984e70a7b0234295c4a70389149e0c882cc85830d3417d807305821d4a089c5030a120bec00581130a4e133c20d807303020b4432485668a4f14241d8411382260d32284c34d09c30a64284434d85f6002c270873308360ed2089ca6305f60a6414a8113069a01c40bc8509828a0eac59280ac869b0bec1a6850910590d3628186d7069914260a083610f6a1d4a089c11302d10d3617d836109c2109c14a84cf075601cc3da818105a219242b38a230227044c28442fb869a0bea28fc4271bbe1cca05bc73501ae02dc0be450d80e61d72284c103031d14160b48a0285171a4c14544e1858e0bec0398752891b1244246846a8403084410080ac899306b410b44b3847618d459544b18b7216fa0e2c4c7038a16fa0dbc5610ab2043c54385b503ae06da24fc5590f622a1a088c3df05c2236c3b487fd1c16044458b434d869a1cd21cbc69d072e143224ac3df12ed120e10984268213042408e848688fb156427d446f809623da207c361081e1082231c93f10da2382229c0f908921b4c6a24245848a30da0a6c4cf10360532228c41910c9113620c80ac869f0a6c1a744478cba196c22340e78a8218bc21e85e71cca17bc68886990bb600a407384e90dea15f42c2815e888f08dc15644398e8a215a1d1c2491b35082e10580ac86a3111c0b0408f86a2280c1d1899b07be023c136cceb04d910c61ef82aa86a31ad41a8442b8b3a084a207c4cf042a002a204c79b01250f9e0c4818b05590f1e210842304061cca1ddc99b074702ac50243878c36103a1bfc25b053a185c1ab82c886a304bc4cd800914090d1621480bb861e0c1c05d81e2810710842058083099d078e0e881e2865b0f9c3a042cb84060854056426d812a211a12fc565108d05be2668000825f1bb4502812f0566097c09782b307e205bc1828145076105be09782b307e2109c35e816f0761097e1368968825f097c1f8812f11e20f94210842303f60c12097ca53122607dc4e8812f079e260a136c4011305097e12f8a53122509ae266858d0ea509a61f0874084bf23340fb89d104be2cb44ff898304d223c41e7812e837b06f45ef426986d60194018824304ae25a43a08931079a2d1c73e87830f121e6c53e83bd05da231212fc3c5185e04be466806503ee37bc09789fb165a1af44ff85250a22090c058412f80ca18b40fb89b308ba14dc59689ff0486175c645838708de2ba4220878b050609fc0f4812f13c107de4a783df13061aec4e88649122628144a786ed0d5207dc210842907e20acc46680b512d2304412b40b58816133c1c6838f0d7a18e410a8039016a3b142b44257850a0dc41a88ac1074107de4c186bb0c8627fc32489130c421bb4502833706b60c14498823f04ae14040fb4257866e0e2c0e783b103ef0e6c4b441e3865a02b20e5c56508ed04063528101141e08440a4886481a70274069410180621a944ad8a0f0ab61bbc5a181491dae37dc080885083770f74106850083331234330401d859606ec0cc825904c600743fc41bb8332298c79187f90c86251a0bac3dd1661022e0458859037502f64638871118622d445e88cf079e07da025cb2d002d00ee35a80db001200ba00bc03b03c6036c00b804b017a09641298257015625dc4d2899b124e250c48386a1168e28c442686651329012e06d801708ee012c01d823103c609ac228826d0bea18840558977134a266c4938943079a0dac59581438a82265205ec31d002e036c23b80bd134a121c12f8907007609a446081e31336012c06d8477132a18d435085410d6e21543e1884b153629644bb8231078e18f421b8499028609ec6f283370d21050e4ca8991019a144c2b9845b08ca19d423881430766257c20080270a3605d40e586d484d3078c4cd80db132a18d435085410d6e21543e188570ede00ec1188065056a09ec1e3863d068a144a12fc01703c6266c4d2804b01b611dc4ca854112ee00ec118825f04c6180449389430bea0f341b5849f09322cac3488a8118ba15bc15d83ef0df607f41cc40bd802e0c744d281e31336036c4bb8477009600ec11880bd128609a4518884d16e22652134c36b07ea0dfc47283c51c4d02f601d8269002e036c23b804b18ba159436684c707d619042f984ab010e02f41cec09f09121a32049c0930b8d01a604980688633024c18c41f7812607da1c1c09308c500960498024859b024c16640e38126038a156c093147107ce04981f282eb024c0ba4287812610aa13ec093189d09be0498dba8443024c68041e1812634f2097c093025d070e0498a78830b024c66d416181262ae2010c0930041057e04987ce8217024c39140c181261c7a051c0930dfd020604987ca80c7024c382404d8126293a00bc03b0462078c06d815f030a0a9c00b80630d5202044238d611386309c229836b0c560244548804d07ea2bac10280a31096296477784e718cd028e008801b0032078c4238b710fb501363158011003600643c18a3114b22134777804d0a2e319a048c0f50122087a040c017030a078c025803b0462036c04a80a3010238a436b898d1406235c47d83cf03da326c4ed40859ce6280a040c0a30096005c04a80db00c6061401d823101021b5c4c689731dde1e445188b0d168e0fd406f893b11f6) (ReplayFast.packedGroup 6 0x104c1d88d9f076501c67918c7d07221fe406f816b076608f4372400f813a05140078009144621940388a05022a026a038c00f0012288c00e8a1d1c3209ec04e814510ca0ec44ee80d317ce157406f8f2b141e25ec372400f815605140078a05022a2f9c1d8400f828a0ec436e81450766051400786e51e562f9a007c27b020207444e48145037e027405382a5001e277406980770a822dc42ad81791096213450780df04f2208451f841708ba13446c985dd00e101ce0e680dc80e3332c66080210b6501be0c5818702c1019e037807300ce01bc0a4852303ba16dc03840b7815623f2046c009144501ce5a18467053901c6033806f0292156c5a18299053a01c405681dd08ce2fda038c07304220602033cb5d00dd0126005806f0092156c2ae818c8093002c037814915ea012440980b7128601c4018818116ba2db40e8829908990126005806f016e250c0468103133603fc4728b81053a0a6413d8c01019a2644445814902ae0a9c4ca84671742148c292855d0ab607744d280ad009202bc033804b1341019e018843d171e175c3ee87e310421dfc52286091606179c7228651049208e412686f50dd220c43dd87110332019c216408d82922bd400580d710262e04600829d08ce023206bc00b029201c405b894302f200c422840b782922bd4005872507623adc233808d1c9a204a046ced70ab6052406e8e1d03aa16da037c00b133a02ac50740498c522774257800b8a1a06c45a18113001606cc0a0804900de023401c818e811b002c05b406f83620c44399811304a60a2c00f825101ae012400581b3028204a4118806f03060814514808d0dae3bb2046c94913ba23ac66f8cd917a901be12884dd0bc22f42024c00b03620c44399816e801706c40248bff001501262fe81b106221ccc06b84dd003e1ad4089800f049e159c241826b099e2eec29585e10119002e2fe81b106221ccc00f80d709ba1ad4089800b0ea601bc2b384cc8017002c1bd85fd03620c4439982cf0226139c3228276801717f4024881107be002a024c525003e035c14586a3022608c41308265007225444aa804902520bec4a441b189c206c2037c03500dd06c614c87350362002a114c565003106c614c873509ce0124089838900720aec15f804b15c1035e06b8aef0e6a08a416682bd0ebe05040c081b1052a0eb20d8ca05003e1b5c2ad81b0852b0a5408942bd81ae2bbc15e8112859b08a45778113059a0af601c8049028a0af2114c11304522ca43998311881a0ed2166c3110ab20b340c7c18f003d0c4657787350366377c15ec733015a0b3c1d58b2481af044c15f82c5003e035c15e8311007200d450286d70426120c0c184cf04d62eea188c113003e0afc162875f049e2d0c50286d70426120c267870f099a14f42d642bd803e05045c08afd075a1cd450281810dae06c206bc0d7059a0af418887f9003e0a2c23389cb141e14d43108113046209444ad82ab078a13bc4c743118516119c4e58113058a0c4410985591bbe05be2dc8213090605bc26743118dae007a180c43b0cba322206bc11313a20b3418087db04c2099406b43018226094c12880d781ae2522166c1410206012206bc28b003e27744eb85d708ce272c4e989a91122044c15f8621046225f41b58bff057a1f6c10e824f16ae24ac1f884cf079a02bc38788eb05a2035c06f85ab070a1e0c3cd849b077a36e416684d705b20b540c3835085a31b5c2ac42bd822600f425641b395fa1cba00fca53003d05a6022849b0f0502de05b80d708160c42024cafd0e6a05e200fc01f13b501161b58618803f044c1458467003e052457e82bd0e6a06040bc855d007201246df401f822608c41458395054e05a409481410366149416889c5115a28343708e1f08ba25647468a1b0bae189417d8a030ab2007c416821d049e24ec51185a50ae22e4c3f587ef15c61dfc3e085e91c8a1234303865b0cf2078438780451d7a26341b780e503121c6200fc2d114460b44089825d1276007c0d9828b046205a409485250dc228340a08e8d14360bec5018559054e387c4ac845d115a27142fe81450e6615c43f986f70e1e109c75e898d07e2133c1b580af01250b460b481b302e217f40a282d085f711745d68e1105810b46399873d0756109a160c5d70c4a31420d9c50d0366083c3ae41b38366133c28f41b38366060c54c828b0cfa044c01c80df02d2051439981410252119c1188395054e27144568a0d1066387c4168a2308ba256410e824f04a62ca42d285711276286c31082230fd61fbc2eb8b9314062b8c3e0810f0bd2391430388fb0c9a19e41fd836f008906ce0c18169028a1ccc0a0851f07560b3c2078649099a0d542c881b317f505a657e8735057a06040898afd0e6a05a41d682958576109a0b4c1690363133c1af811315fa1cd415e81790072103c1358bbb060206c429e4169852a2bf439a82bd02f2159c57a8168857b044c15e8073099e0eb214ac11307660afc35d411381b60a2c17d800b069a0a5428482c102f20d8416886210c8a19242a886d705f6002c1a682950a120b040c0817902260d8421384cf0ab609ac7508bbb0066152a2a8c0df078a14144ed8ea3131a286c4ac85d7087a0dac2d5824907c624ea2a5c52b07c60232089c54b05f6002c28482c102f2060408983b10836133c0d8826b0b59))))) (q (q (q (ReplayFast.packedGroup 6 0x237407d81c0845b0f940df41c1842224840188203078a24941b583811462213449e81010d6e18840e088ff149224aa101c1bf075e07261d881c9084107960e780ac8347080c18240d3837e034c490822d153e0794069892112620e2466981a2845b034c4908211959206fa0f2c0d31242044e0df893d0816040436b82cb07be1402069c93101a624f40df84cf081a102c08086d70f620b2c26681e5022616420f2c7b1059613342df41dd82021ad400b40d3926224f4080892b026223fc0df803103ba0cdc18280d31172153452488570ede1d1c0258b0e81a704040df81ff05a2034a0eec10111fe18d40df86b5084e108449281df078a0f941b588dd03aa22e410985471656005c58741d58a9a0bf2098c1bf020200c4005870f11721b6c49288dd0262194a0e0c1bf0826040416e82c90dae0a6406b41bf8202357c49341b38aa613da0ccc6070c160c7c146418f84b2349a09dc1010db224f2095c5411255048e05a8cd28203040449d81230276012c49b812b12420f7c0c788dd033223fc31d8769071e068c498892b03630f7c71287e3148a304416041a3954a04743f84199925624ec37682a7031e04ac49083df1276012c09d815701b60e340fa867f124a08c4491840104ad063e095892107be24ec0258937024624ac0c780df023624c41c682310dda0b0440e8a69173615dc3eb418f82562a7c490412b925606641f2812b11fe012c49b813b1b4a063a0ccc13b025623fc0258b0f024623740f6892b097a0ada0c7c9310b321f5a091c93b031e12d44988511034604040cc892b024623fc09d815700961b1c36289371826369424e8921071e0e34197803914aa16fc1068120834724ec08081991256048c47f813b009624dc609809507be24846d281451261066649d8101186224940c784b5126224ac09d804b126e3bd460985d70c4a025471483c507be237449080ed14a62c3c1b585aa831f1af449d418d809624da012c025097505be1068561029b13dc6a084990b21051625a86bc8277051449d813b126222e409588ff0d760df45c586bd0a4a24f4495893308ba1ae45338b2d1d8224da0a2c8b90b9e24ea0a0c62d08ba0a1435984d109d21f743f1827910420c5c3bf85a10c1604dc23584710bbe1774260805d055904ee45c8a63127504ae49d86490d7624ea091c63b1275040649e8009124d035610385590ac216d2063c0d5026a136a03cc07b00f2030e1b8852680e719dc16c86570dee0ef200ec071123a030c00e808d00e6283413d847b07be286c116838f1406037c4bd89da80e701c448e80c305320074080808d029a2b2415f80c7043501c648e8071011a040400e80c300e6048c46b40c7818e04ea091c04b12b209ec45689c5143603fc1e283e507c623ec49d898d01da092402287831872276c0768249008a1e24522878b00061e0c3cd836b0bae18941eb80eb02ba196c24883e7078236e417883f11b7a068a07fc407140502be2a9852080e713744ac829911ae1c3c0918141127601cc05780d680e703d44c68141127603fc38788fb053202bc09d8427018e02b40e7812b1436198c2fb80731d1904ae2c08249008a1e2c5348b9b13b503fe1b586210c8a276c50d85d7087a0572057c98d0e1e23ec1e788ad138a0fc426780af13b604ac07f414187c62d9c33484e7099e02ec0638c0c81af05140f2842681870074080808d00e2247406b89590282280c04283af131a0dac26780c314361c3c4ed85d70c4a10f447d815d079e24ec2d584e707c619a411880ba82bb0f3412485aa829310f42d5414181ae247400e8101011a01c446b8141075d051610a84268283256445689c507e2133c057898d0e1e101c4ed88fb078a0f8c49d812b1436030e322866301861a42095c0ed06d6175c1248625070a03ac20487828227154c2dc4103936e32ac27d40d7923a007408180d71405040e03888d7123a040c70f8b81141a14b41318a1b046202342dd83b302520bec4ed410395920072080c01d06c2247207fc04b1435035e1ef822c819f1e2c3c48a69148a3112046c91d053a01c430b80cf06fe0d5c4ac8031011a269471b82cf0592383436d89db00ea2e0417283f10186283463584651436288c2ba867501ae16942b686d51de2218c5018085147e0cf206bc357081e0c0c34840cf923a185c14e80cf0e4a38642b782c91c3e036454f801c819f24ec48e8617053a01c446b88ad138a256401880cf011a26941b0898d13b60b3c1648e0d0db60dac028807507e202bc51180ff079a08c45c080d71d1a20b42a48a1b0cd618dc095845b0cea04041c280df1de104063c1878b0f362a6c3e183bd0daa0b5416c85a9189a10ec23640ff8e361194390827681af154c30b829d06c2103c5c08e0d0db6107441683b3029a19ac06185190001033e4ac80310c2e0a7446b88ad140602140d089a506c226344ed82cf0592383436d83cd06d6150c1d98051046201d41f88129070a02bc51187830f161e6c54d8b4f14d20efc1de815d03820b5416c810b101a20ec33d86d507da33042e085b0819b2f5407d8b1a81371c0c41487d110462b8c415878d0c4a11742eb824906d60f5c72283850cba196c067815f0dea0b5c1134071923a007c00ec08d1349003e007801d143a298c50289dd0d761af45c58525141e01c4118809b02520df433e82fa8137) (ReplayFast.packedGroup 6 0xdc420083bc81c701844ac854d1291010e09f80430e62177c13f87b919e10186376806103fa1aec3248901009625540af823f01c5057e4a4804b12aa10f40ff88bb0a86018435d8649120201942eb8625191611740f340e383fe22ec4a4854300c21aec32489010096255417980ef0e9a25446db8461127d0186030895103fe22ec35d86491202012c4aa894912b61ad4004894310fe2afc4a780e310461cdc0dc805b02be19d4544893f04d21f7c46f41b983fe22ec35d86491202012c4aa89490d6a256c0048943047e06e20afc94900962554312806112a22afc4a7843d0d76192448081ff117601942a4887f0d6a256c004894301c61efc23a84bf06b60902071c549147e2b8c0718e250e9608c411f865900b6340c1ad8345084101860ff88bb1292152435d86491202019402589550bae18944ad86a9128a21fc2d28db708ba24fc10184850b4215c434e84d90266327c3818941105620a41d387c300c211c408580a3088210ec0af86e905b608d4113420383fe252435a895b0012250c45d86bb0c9224046db893f009625543f787c10e0609ec1018e190609080e4ad894903fe22ec35d86491202012c4aa87ef0f821aa422e85d70c4a181c33a80650a921dfc23984bf19ce1a320ffc6bb0c9224044ad86a9009625544a485cf17161af42b189510a4a18744a741fd828a253a0f7c4e700b5079e3a6895083bb09a401e41d786b6016a0e0c065022d06e6160881d14d2389446f83e51e0106de04e81ff03b60caa0c2c6270b4a14cc09a8285074a0e7c1cb87f30e161dbc730824506e606120dac3df0426108a0d9c3e300b5066666883e311be131402d419394ae1f62082c9a113fe041447b41198efe1f0408c418f88ee036a0c6c65b0cba00820bdc4d509a60ab20b1c3210b8504660cc8a5d0e2a1d82046c08d12e5043e315830c820f0f446dc819107cd04060fe820a81a700c4332403d807a034c1f2899481a704ec087803d132a058c10681010232041c0698c8c82c71b5c4ee413b821e04ec4d283e5080d04ee087803d027600ba0adc90d1cfa275a09dc3e502020464083813b0fb5043e4cd8a05025e280c36b83e504d900f601e805b021e266c0978913011e253c50183e504da260c2a383cd06d612ca087c99b021e280c1f28a050dae083419d410f825e266a06ac10f0b3203541038559093e075c0da8dae807b166402d803d07ca056c0b188c1021e11f20b1c05b007a0f9401783e507d6250c0b1897682b70f941f5894312ee0f140ad88c1005e058e4d280a5002e26820adc36b1d162674017852f134a005c4d08099068d00f601e81318b32056c614403d807a0402095c29b058d04062cc804b02c500f60808599007a036c020804b0d9a04c4095413b8b323cea098c667003504ae32c836b00b60f340838119021e037c0f784870ff615241248a7514a61e0c3c58789196200fc5a78a7d148a31cc03286331bae30ec15a88c519ae079c18a8382807b00f4080805b020a37a4095862f080d04ae2628a31109a00c459c8406811700744b9403d80b600f44a1808b021e230402589a1005e269405289768117166404587fe823709242f7408b9566309201ec599023613fc08d812b14f600f42cc8c250096022c2518a55032504ae08d859914f6098c095410180b604042cc84b8825704c436641018b32083402581b701a6358400d801907aa004425a882d0e76046c6048a91014a38d2069c5990d9a1e3c25284a90b7e041c0eb81b880b730c4080805b078a036c36b818e80b7016c4988101025624ac09d817b124204040698923031a2f6c47f82dd00b624c435381b30c5e15e446e41bf946634aa0d9c10102f6248402d89310276249c02585e1126e0a4c45c417b80b605ec12781011262151406989230276249c1ef86a7009624dc0c7865912561e942838231109a28fc51d82de831f0254609417b80b624c445c813b124e0f7c1708211031e24dc0808c21046224ac2a086351dea29b45a4405b927a24ac02d847f020105be2a984fa80b7016c492413189fe129425b839280b7034c4918101026222e435381dd126e141c42b884b14b205bc490817b1266040406989230d4e093c02d417b81a6248c09a8cfc80b706cc2a984fb1a8205ec25080db0d9a10041e2838900b505be0698923020204c445c86a7126e141c42b878d1096296452b88dd127a034c49183710202100436b86d90e0e249c499855302dd04c609883c50fad04c60988921022a06fc08041318262040406989230d4e1ad400b89370c5e1adc42b878d1486037c0dfc93d0dae11f2098c1010a4a14d42a68547126622e40988b1d0b5e13dc08a804b1a82128424c86cd0b22084c1f741318202151c3d8411386ea3ce2069c0d3037e093c49e813107e2102c26782cb124a044c1018921083608e2098c92b01a6070411881bf020209341e2892507be2484116813104790936126824f82021b5c49e424d837e068e21181a30841080e0df8203084508b606984ef0201034e069812b020107060df81c107e2133c49e8925045a106c20e82391592248211ec63511fd08e61e281010d42034c0df836b0dae0f9446e84cd01f60e043c18a311536213435b86210d221a3c36580158cea00542df422d837e0704101c40b081a24f408086d705960c1421441c181a608444908203045a)) (q (ReplayFast.packedGroup 6 0x1b04310837d003e120c1f882b30002133c04e896f12c6240c030802d012e09dc4b54001801e155401d821315321b0400f8483005213340008b8b0b710276267896f12c6240c14e8b8b12d500a604e81d90655007e10983050d0e06dc000400f8dda055c35a800f131a033400f89750cfe25bc4b189030bae189454c85250ac61574097896b087a13442d2845d04ea223c111823500521fbc1bb8118803f1ad400f82ab17160b8c48c890d122a1afc13a83df03662f2c03040cd8d6a003c01780091749003e020800f00c20ba4066862d058e0b24154802f171628244b58d6d0bae10f415582e100b50ba635a82e3005e002479742e394c604ba170c15d07ca03ec47942c99716283a163c2c70c5a0a7450e42c788ba14ec01882a90b4a299c0178b971d8223dc4b783e5055503361b589dd13ae258c1548243171600bc4e982ab078a0f9406688ea801f0a9c35e8a63001e157435d808f005e1884163843112c50b1e153800f005e0b1c218896a858f0a9c007802f035e09dc218896e857b0bc46a4414b8bae189c0a5845d0e06181c13f864d03c10a76121827484f328247a888d284ef08fc13ac2c1103a1f0c40a8279087a1174702852909a2223c2aa846b0b7a2c02003c0fb00a2001c47940258a6e1344012426181ea386c02382430631096e1b580310f3620d432a85a684531a9c1e441af84b600b4114826102920ad402d81af0b3905d60ba8d20801f1ad4004800f12e90986163825b805e1ad4114827481e711240798b9c845308a40b98211108608a40b98b988453084415a86bd09e60e3a0b9c6b50a6104ae47582e3116900b635e84b5011e1554016829d04c20bcc04b825b058e05cc13b812b119e245437680650452045c40781d7186208c4019826a84ef0a74163826105e608a43ed82bd0aca0042114c29d0aaa12d40ba822904ed0b1e130838e805b1af414e8097096a1554016896b12c604ac54f402d853a098404b838f05c200b214ec2ff05d1096e17f82e904c20e3c04b81730096282448c89d70b9e051416486bc8257036c17f812b05920a740b9c26104b60f1c1468429059605cc19882c6853b3c5413b8565196109de13082bd053a048413b8018859301fc28882a7005a09841c682310592023c06f86bb0c421bb46db896f0bae014a127c1351361014e21e8052805b098417982cd005a093c63542ff8d6a051413a42e9934e04ae10881cb1085016e095805a83cf079c02d403d85d200f209dc2e9027508ae115805a8107020c02d42fd865a016a134c26900b502ee05d805a83eb0ba40fa42fb8b8a016a179cc1b00b50bc61748a5485cb0ba422242e18612016a16fcaa300b50b7658a805a85b72d9c02d42d190d6016a166c51700b50b26240805a857f0ba45f042bd93e2016a15dc35900b50ad661f805a854b0ba4458429d9112016a14dc60500b50a6617f805a852b0d2c02d42938692016a146c35300b509ce1748272810f0ba4043428b85d20d9a140c30b00b509de339805a84e30ba4138426d860e016a135c30f00b5097612e805a84cb0d5c02d425b84b6016a131c3e100b509861ed805a84b3117413c88210a9e223a12bc79b020d094e02f8ce4849f0a84165424d9042344c19c828302c60c8a120c37107fa0e8418d83bc847300c452b8a33043d019e4af8067120d038e07188ba844f0fcc4da4225830203640c141499a76016a05ec20105d502a62b28d6c80bb023c4a7402b8292016c45f8225116a0f4408f88bd11b2100402588d30056233434b82271176092406988d714a622dc05480bd179211941be87830502144a015c8d900fe00ac36b88d6805701fc11288b50b02052402d88bf07a2047c45e837111b21004548848b0096234c43888c314a622dc11f88c70a7610f411c8d5509e2196c3ee87e70f3601e4083805d005508e606f80fb153e22ea112c61515210526548812b8ce60f8c1ad822b187d047e06988d70dda04ac06988d7044a230435e86bb165a1884469811f118e175c54888bf0cce38a445a824111760dac1e78239119a37bc0a44239917e08944608a910cce38a445a80d311ae04ac35e824111760f3c1b58b2d11a6122c03f86bb0ce223642eb88c70c42149445b887111862afc34b88cf187e11742d2805b046a135c04d827b04fe0ebc11c83f10cb601ca120ca910cce38a41ef8a9f044e13cc19a42398472078211ec4c1060108e600280f707f508d634f850a845b135c0f0827f013508461f4805a8257034c52988d6823f08c45fa8ac91175034e56b807e81a3133c210407f91b202ac460821101a2034c4638227117622fc1b583e5116a1bb435e85250a2212d446788cd1bde2cb403f88d281a7236405588c10422089c45d811f01a222fc46b8c3f00b622dc5a38a31109a1e24522801711a609241b583c50c622cac29288c701a6233427b814d1a8210dc25082cb083e131c581861b0d19047e46c80ab1182084411388bb187e016c00b88d30492235c06888bf06d60f941e28361118e18bc59585250a82233427d89b71632053408f81730bae0b2c13b812a81a30844068422787be03420aec36b02b908462b28a90829b14940a6420b95aa016a103c66708ed080e5048951141a25ac5ed891483ff1ec471141fd8fba13aa0f3c35b07c619a405d842083730dac1e78d8882bf15942af8aea827f) (ReplayFast.packedGroup 6 0x319c17e8dc2805b269436b81ca804b30c41088029011e068406d820b004a241c23b82650455009602d80248053084406d820b0002123a012c2d11961007e2008414801b13dc4db8457098e03244bc859080031af4012800d0052258c00086ed13ba007c0b9802f0a4a12d40978a531122231c35a890d04c201840d7803b131900a600f800d004a1bb42eb85e302e600bc35a86bd14a60514288890d025e274c268898d005a0104475802900c2090c0b44041841a0f942af81a3038a2b4a016c173005e00340a2812f004a294c48686bd0a4a277400088c7003e03bc07a805e804b1af400f800d02e600bc00084b50a2204bc012802d008201fc37680ef14a62454481833d19b236d2020c02d004a05cc017800d096a04bc2888525003e000403f86ed14a603bc2308914805b00940b9802f001a12d4097801f000200b408f82a70bc636940148060805b007c319802502e600bc00684b5025e1444000807f0dda369407785d700c206bc11f81c100a625aa012c173005e003425a812f004a05cc017800d003e00b4000807f0dda36940308463035e08fc0e0402d854e178c000807f1b4a01840d781bb03e90096376802502e600bc00684b5025e1444292801f000201fc529891511b606ec03080f508c100960b9802f001a12d40978511003e000403f8a5310f2245446d89030abe009467b8060803f2cb435e800d13ae05cc01786b50dda00b447b80410c5a00044698065054e28743548525096a14440978a0904f203bc268845d005201844c683cf06d6318c17a8cdd158e04cc2c2857d03361e0c0f4825b19f60a0c12c400d801a2cb400f804194a6246200fc00d003e2cb40b9802f025e1bb406d89d70002234c03282a70d6a00b447b853f131a302402d83d1008225bc0148061047602c2020ceef15761f7a016cc2d1c52302200fc00d14a6007c0b9802f09ba000401682b5185a00bc36683df009600ac0308105000e275a016c00d0b2e2cb460440078476001a00fcb2d1231003606d800d003e00b40b9802f025e2afc52989150b4a14cc37686a9121a1afc22e80411206077446d8cb10d6a05cc0178abf00022634376891508ba21e448485d70b2e016c67b83d100c203b41b5823502ba135c21b809b18da13fa020c533026a15c43f9870b1962165c3338e2919ee236c0708060805b294c0b9802f001a007c016806109ba178c0008cf707be06bc3628a9f071a32c417880391c520482016c173005e00b4529805b196100b607a86ed0bae1aec5298621121a10f40ae8040803f05cc0178001005500360b9802f000200ac15385e301b605cc01786b5001a007c2818abf025e14fc376802d11d6263402f805906d60f340ad86591c522b4a02fc6b502e600bc475898d07ca1bb4448812f054e000403081af0076118c5648a9f0a02048c0ba403b847e189c2eb82851dde10041b887910f2a069c68487c1085e0b5c38e402d8dda1aa43138173005e04bc29f89a911220a9c2f180010d6a06540168061035e07d411f8963131a3bbc1cd83d108021e441a0879d1a12030a016c0ef0b0207b4313853f1352090c13080591ace397c28e83d90892208c39b878b1d7e013c0018043038e091a00fc173005e1bb400f8c9100c200340008059007623ac01e84dd0059016602d8ad2807703b44e985331122189c2eb82430d6a14741ec87830f161e240588b4f14d229f4522805900be013c5ea89850bd62634099865d089609343d98062803f003415385e301b605cc01780010d6a06bc376801f032a22444d489d3131a00ec0fa896280771aa4313823f050a0614200839b06e21e443ca83410f3a29f41228092805306540d7800103e9007e0068001005a06bc0b986b509ba04ec475400d854e178c0b9802f000215240068061035e1bb400f802907be00ec09881f5025500ee000802d8ad21af2014c061035e08fc0b9802f0dda01941538abf03ee07041608463103e1c2c0b9802f0dda00041ef850103be02d40e48e2c803f05cc017800d0dda01840d782a70bc60f7c0d8812f153e0e3435e811d09e63cec139400d81b605cc01782431b4a04bc55f86ed001a00a400f81ed056e0f3c020402982e600bc35a826904c6263463d84010379007e0b9802f03ae1bb4000812b036630c40418aea801b175c55f8da5048618cc03285490d6a04ec003887511ce23cc2d2845d047a322c220804108ba175c018836b079a39f411a865b0459001e0f683d9056d00065968a5314c6000401d86ed0d622e2c006812f1cf6001c50e89d7114a26f448c8a090c5a0a142d2845d08f2223c3f7877f0f8239a4305860d0bbe177433c80411a5204e409b80a302161ba413e843f0281001e01d812f17161bb400680010d7e007c03083690052001c4ee89d309a2010420081a6800f090c14e8a5108d2045c09480df000d00a635f8915123e24342d2845d04ea2e5c5e588db04c638c200fc6ed0d7e04bc5c583df003e245448f890d0b4a088c77b8274803f04bc37685d7171639ec358801f13a6134435a850f153e263447580df06e2160441a81fc803f06bc11f8b8b0dda0b0413b881d14d2143c54f88f301be28ba006c03b0aaa00041ca86c1003e120c5f4800c801f05445f9400d8aaa1b0400f8483042600a40008395065600345c58154801b003403b82248003003c2aa803b1532))) (q (q (ReplayFast.packedGroup 6 0x196c0b686b7003303e412b884a80270afc19f8b2a8023002c03280010036004400c802b002e0ad43668c09078a0f7c11f8d61184e0dac5958013016202fc423402b8022006c00582a7000200ac03a83df002e0094139838c80eb084c3d8825f02be157c008801b003210d40008c27024a03ec054855b174205f40c18c670252051c0508097078a099a015c7b104be057c2af85770032004400d800b01b61a8403f8013024203bc35b884d153e309c72f823900963652005c06500160f7c36680950abe1ec4008801919620d8410d838f04260482005c06501b60004005848b0aca131c04a8e29002e0ad41e2800f005625544a0890106c21a4434689490c2e054424483330bae120c03f80e301d60ebc01dc87f128a1a8449f86b708020dc4425879b027e0b64083402b8002002c2b2801700ca38a40078095078a0ad4263802b120a2f2c1b5803b0a4a2caa01dc0010aca005c48c82b505d6084c03f80a5121900ae15a8001002e036c1b086910d1a185c0a884830d4201fc0c98a31109a1adc32985251a0a275c2eb82491631002e6588c2706c2019456980190022006c06d86a10076002c03f80130ca6215c426878d147e00ac1f28d6114ae003a015cad30d9a00ac2bb815f0f62097c60480ef172100be1e283e5005e290a005c2130162002c2f0884718ce10a40078b71078a06fa01dc36100ca2b4c00d8011003210cc21a863d0c2e1c2460486910d16319c266861b059601d401d80b10bc2211c214800f0a822de40d940758462092415a81b30abe2cf4135403b8022006c00c801301b601fc1b486a10076024417d884680cb036c3508667186230b400d8011003202ec03f8013016a030c63c8065196201d4673824906d200ea03ac61706c2086c165821500ea0d3a032c0db0d4202ec03f86670022006c00c8013016a030c63c8c2d1862198c32c823f14ca00ec6138065016e33aa032c01b00221ec4375855303fe2b4c6b680df1aba0194127403b80760e8a061c6670022006c00c8435185a30c433186590e1232c4139823f15922994673803b165502d633380110036006405d8013185a30c432c80b5046209245648c268177199c0588ceb017602fe2a08ad28177084c33380110036006421a80db0176309c0da83df0a0210a463c86810d0a0ca41b08d6119620a8c08785748177199c0588ceb185a30c432c80db0d42092405bc7a515a502c63d8855907a900ee048803a815315dc0af825f015202c44e140b58d463712058cd79184d01860308958813b00244d2409b8002247204bc3050905020e06f810d145e003a03bc6990bca13b202fc43d070a16ac3c5869914d238e201fc0db015600fc07d8249132a18bc5ca403f81b602ac0a180db015600c401f8a31109a13e202cc031055d00fe06d86d7001e02ac01881570abe265431786b7087a18bc44589910492213442a8a3f15c61f0c68b8ef302362e742f5865901fa1a6c2ed86cd0dd20f14388803f14ee29744af890708b61c22029c0fb0a3901163c6804480a30a340d984288083098c007403b87a600ea01fc62f074500ee1ec803d001d00be076800e805b008c12183f4801f238c02588f7000223ec36188570f1a00b42098199001e23c45758713110d003e007802f11be02dc668402f88de003c471800111f600b40d984390d8500b605b88e4801f003c0d088e511c623f401f802d11c200ec46f845511ee000447d86a111ce1b0c4258857109a29643b78a3f15c6009c28d812904f600bc318823f008222d41928429066e0ae402881790302037c2928c4711d5010611f86310a8a0ffc09682531a1209ba017c45511ee236c017861706c23834167821b017e01d201dc3710802003c00088fb11ce21d41e686c31096215c52c879b0f1a146c09f819114ee05fc07482d5198e3d12016c1a111ca00fc471802d0076237a01fc2b503ae30c41158aea805b068447282ab001e1374025838f004a370c01680d90e49003e00781a111c900ee1e6836b000223ec26e86c310ae1e340f588ef0016236a007c04b001d00ae3228a80801f000447d88f70c46104c35188e30056236c1b0802f116a00ec01f804111be33443668421001e2baa020c36b012208c412481e703dd00ee47188f70826000447d86c310ae1e3401d82b5098a237c66886cd007f199c575403b800223ec361884d15c6215c3c688f711c600ec32c8c310d9620642628231071a237a01dc00111f623dc015802f116a151447086c3109a28fc2bb8c2b11c61a8c4258a5907fe215c3c6879b06e2236c1b085d70c46104c473887511fa146c41a828909a600ec46f8cd1043610845f481d10432057a01dc37101e202441b684c50e8608c41e283c305a609b2017c8db06c2238c00088fb0016044446f86c310ae1e342628c31056a06cc16d842917d2078c05d828104ba2cf2015c00111f600ac2a088ea805723f4471800111f623dc31186a309ba043c470802b005e009401488df01a60dac048402f91ee00ac153800111f600b446f836b079a2caa016c41319a22b2454f82ab057900ae11882431592237a014c1b303de1cd4205829308410096000820b01b600a404781a1005a0094014820b00b600ac287842b02910096012804b0052023c0d080db041600040ab802d00b6270c6b08c090036004400c86a10a8a18c435b884b007e) (ReplayFast.packedGroup 6 0x74c264403d8032004c06d800b040e00443d886cd0096156406a820109f60a5408a8b368077004c00c80c5071600341d783b10542079200cc01301b6002c10380110f62063c263804b001a16442df85590aa60f2c2dc807f038a076c1d880db0002027401d80190b0d00ee06d8001013a1a0c289801984f61b644d0899512ee26744af8099044e1e02009c0db0016081c00887b10d9a0f140c784c700960034000809d0d421a4434686210c2e1844307861b002601fc00c804910ba1adc425885714b21e3401d81c5075e1b644d08943120e29ac4af403b8c360004080803d001e0ebc0c9893f0406250c1fb89408033003406d800b040e00440c784c70d22000404e87b10d1a186c009807f0c1e184431086cd007600f41d7803f015e217400c403f839e0fe40b78152807b07441c3403b81b6002c10380110f621b34006818f098e1a44000809d0d1a186c009807f0c22188402585910b7e05342a981c50b72076c1db80198db212544ce895f044e0dc411440138ab202f2008c0db0002002c04e804b0076003435084770396131c008808f015625dc009807f00321a4434686170cea184430d8907132a08042a085bf02ca167c05681db0766257c1138a4917fa1b5200cc0db0016012c01d84770396004404780ab002601fc36683eb001e25dc012848b001a000401e890705ca00fc30d8329064e161c06d809d0c62222c4c886a1132a10f42a0846516ba257c12a822706e229245a4865b003100fe1008165051500f62638e4d06c6021c22c84aa80271b341f5800f001625dc01283c5098e012c00680db000202742a280ef132a026421e803f0c2e1a4401e856f0732004a01fc2e5169100f621e800b0132003c07780db000202742a2815711162644012800d0d42031410b80a7039e0a2c39282a712be141c5a4884b049608dc52c879b04821bc2009c00b133a036c000809d0a8a131c00680130b7e07142cf86db12be089c1b8883c8027036c35081df07161b6c4af8135044e0dc455e401180160eec00580db0002027405581430016012c06d80ab128611dc2638001013a00ec0068013120e185c14d801101322652009c00b0096036c055894303961b341e2803b0002027431880590486004c2718b2b007e0a3a006c001002e0032009c0db007602ac0088942801b036c000800b013a072c009800d00370b7c36c803c801b119c00580db08ee072c33386cd0002004c1dd801b0092131c3208593166e09943468489013e029c00640498aa605bc29082eb035a059c081401b8016036c23b86670002004c1dd84c70c82164c0e586cd004a0fac00d868d0912027c053800d0e92154c032400d801600342ac82170961006e16282c3054a0e4411781088027000400580db08ee199c26386410b260a9c0e586cd013a065c23386a109ba02ac01d89950026250c01283eb0036140c0248e4d08b212ac043841902c90126000856b00c9006e33380db03961b3424a8cd107d6009444589910002027426386a1133a0124032805f0b7e162c28a856f0d1a12240a88333076e257c1b8801a80bf036c0e586cd07d6163c1ae81cf00bd0196263866701b6072c175859503a6017e2b7839d042d01264ce80490ab6124c17585211aea0562009c0db000202742a0843d0d42004401f800f01f6004c36685770771004e07d8541087a0f14009897704720dac03f86df00cd00fe2af82de8023036c350803f0492004403f403b81562682005c0010016188401d8c4100be0d8434884c71385017e000803b00162474025805d95fe286a01dc04b0076002c02e8cf51231017601d800b0c6218bc486403b80160174333803b185901761b0800b0c421a4402584c7181200ee3178ad2804710140154021887a0bbc32e8107005603e402b86f88037175c5b88b55109621341258835022628fc57184d3088e039a009c0fb148628cc5b8400b8002002c62089c30aca02547148017056a0f141ef800f14362634030824906d6004c10982eb13b614942ac8a0301f6017a009c0010aca005c50d809507be01844c6836b056a0924714800f078a122c45689c501b601fc07683850f061e2c3c4879b169e29a452280150026280c00d80f30e52041c0108401080610144b980a319c201c200dc0011301004e04a898d1c52003c1ef83c50aca0ad40008017098e122c20989db00261494175800d0206107c29086910d1a119c307401380c201fc076836b002607a432740138002005c50d806104920dac07683850f12291400a87830f36036c45689c50056101400940158bb2196c2f440138056100c060886f0dc500462a2821f01ea138a005c00b00ca036c35080010022122c2b284c7012a38a400b82b5078a0f7c007801300fe005415f81930f061e245188821153629f442682530d6e149429c854d05d616544eb82cb083a107c2cf80230d1a19d430d833303f21b542eb83af110610140e1401581b601fc000801707be0f1415a86a112aa250407186b710962a6c00d83f10836107400a868c80570ef46dc82d500dd006e06d86a10d6e215c3b7870b047e006c01d83af04f60ac419b868d0666035a00dccef1a7e0cdc6de40138002159400b82b5098e122c15380db0d42084c17585bf0a4a156c2ac85b9038a076c1d88203002625544a2887f1282252402e893f04aa10f426883710802)) (q (ReplayFast.packedGroup 6 0x1aa42eb823f18e6351400a865d020e1e7c54f88250eae3a8c10e842e802f001406d8009010e01aa002c00b1bce0004011806100320f6401c82490062017402680db001201ac501800b0056175c4c6836b004e189c00b801f00ce017c23389cb106628342d2845d047a08d426b802f0cb600f400282d704fe384c03d403d80920292017c039049226140178045103d00be07280f706d6036c1ec80390492261440a881f0f3608cc3be808d149630d416a8093080a018a00fc0db003e00e2013c06101b60024035802301fe26341b580390056175c501800b00320f6402e804d01161004013805901da00bc0f688490f061e2c3cd849b000604fc03c83bf05b206a40c58583018e0202013c0db01161004004806b00c20dac01c802b0bae002c00c83d9049200c402e804d00be189402b808301be03dc013865d0cb6041c3cf872b0eae17ac21b84fd0aae283422e8e1503c1009e06d80390bae01cc72088150e561e6c1df8107033e10ec03e4023800200e400580610032036c004806b005600f44ed401981b6002403580950032000407f40198016006403380db001201ac04a802700ba0134030803900560aac31380590a7e359c22184490072175c030898d00462d1c1b58e7d0f06196c119817b093500660008027072a036c004806b054e00ac1428018804f0184000808b01b60024035809b06c200e4124805d009a002c04a802b00a601b42eb805914060214027853f0f061e2c3c48a69148a0d0c653879b14b201841b48039049200c406d898d0046100401383bf0442044c0c883ff0625011e2c080fb0c4e1dac2348e1b0f061e2c3c4804714b229a453e8a4508a601a2020c041051a014a043c091010e0e3a03fc061000201b402f80670022013c0428a030152049a027c06101160214586403d8492160403f869d0111003621e85810bae1d2c6bd8815103e207439584d309aa1e6c3be8a69145e03e403e800d07820ef4046819d030e058c11b82f7009e00f203ec07d0982125a046c2f9033a0f02044c53b1601019e0008972807f06bc03288d6801f010400740398002286c01bc03f01b5003e166800f01320aec0684035850209b401a80888057001c06d4023931a0f34030401b871a2a7c17880390139006650d891d131a25cc00d8060800f002c01180070dae004e03083df00d9001e0258023000200fc50d89db000e188400c891d011a00043e6806d131a10041b0836b0366092404a83c5115a2714018800b00ce270c015868b0916126433a84ff01be0e143c187890f362a6c09f8db900f2064436a82d905aa06240c583e70b520a1c0a74007807e008c036898d06d6012c0008a1b0366092404a83c513b60dec26e800b011e25cc04682a7000e09c446b80a3070a1e0c3cd80370026141414f8bb90c9500de00084dd006e14140b586e4814700fc00080230096286c4ed808f12e601b404a81b30016023400388d701be004c01bc04b0002019c4e186c90b92132c27f8365041e1a4401b868d019618440b883b28027012c0098d8e811f01b44c6836b0366092404a83c5000222b44e2800b0e4e015e20087830f161e243cd8a45027e36e40c8801505aa06240c3818b050e17bc32e82ed03e6028c02b80b880230da41b0800b0002280c29d843d186201fc04a801100a60212008cc3104921964008808386d2137c1c2407f849203ec51783d91635016e03083df181d014e04b84288047002c000805300b6023c1ef80010096002c24586670f1e02a403f80a7007e286c4c6802b123a008c63f80588047000450d800b153e020c3ee87e70fc61e6c3a88a45004500ae30b8b608047037c01283d10002286c45689c507be0dec005815705563a8c6078973043a006468a83710802008c0f8802a814f029c00540538016014c053c6d700bd014e053800b00020b9c000804b0016014c36b8a1a80a7002c000805300b71b5c4e1405380b6002c333807f171e1f9c3c6805280ff025403f86cc815315dc2c080950d99029e00586d700c1028e0518161031a3442052c03107f502860ca8218813b06540904089832a0222007c1fb001d0266104800e812f0814007409587ca003a048c3dd001d021e086800e80ff166c007402b87a200aa034c24300d101ee34a814a80f30f4403c40778a762fb201dc001007501d66d2826080e31ac4549406f8002310a036c001080d019e0008c4080cb06bc16e401999ea006202fc00113b5017600088ac80b3000446b404d80022712024c0f701ca0ab2011c1a500b206a200bc36b0062000420383c50016271445688d701da07b402487830f161e243cd8291000629f452280171436189c2eb8d151cfa1974129824d009a15ec06d802302c1016603d83e6809f02cc261404981da06aa01fc6d7001500f6031816114960b641bc871680370f3400d403b8b02003c1f28dad188500ce46b853f009d006e53588610a350066000805c8027004c10785c8802701b42e44011819e1e2c3c48a69148a01dc2f6400d85ae0b64156400b81b60004005809d001a081c00884dd0f62063c36684c700260064062803b007a01fc01f8049003603140ef86cd078a000404e800f042e029c0e6803309fe0374227843300b2082c13286d912862654483833f03a9016659b82a50516094414b822e806713d425582990066021a024c59509f6) (q (ReplayFast.packedGroup 4 0x5dc0018005036603fa001c00b01b61b5c000800b09ba002406d831d00d6001401c89c5001a055c29f800f0b0203bc00380250d52189c03080551b4a01d46b38e5f0892208c39b8033131a00b41e781b90f163afc0018d1d0085003e002831d00d606cc00a400d8016137400480db063a01ac002803911ae00fc030800d005225cc0238006801b001401f80610062002c26e800900aa235c06d831d00d606cc01c8097001e0cfc4b981d7056a001c21285770bae189c1f88bdf09ca1e4472f8ae30ea9002604d8001000a0c7403581b300120074146803918620ad4012807f046209ac25389c28013026c000805f0116001418e806b03660a3403280610072004415a822b00820b6c028820f03c600d2002c00b01b61b5c00680db001201ac002837b07be004c00a8017054e006a00bc00900d60f7c00a8001013600741b0821b08420744208809f0141005603780011d1d003600b800102ae017402680db001201ac002837b00720f7c02d802b01fe08fc15585d70d52189c01d898d00ce0f441b88401002a14ec1608077102a207441187bf0f3601c4006813f00f219dc010401582ae0dec02d828501b610041b883d10d5200e42eb8015102a29643cd8821022620d41d483bf189613440c3845f10be04f200ac0db0072055c1bd805b0c4e) (ReplayFast.packedGroup 0 0x12c00080db006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h64 h92 h100 h120 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z791,Z4135,Z791,Z791⟩,Z1566,Z2598⟩,⟨⟨Z288,Z3904,Z288,Z288⟩,Z922,(R u37 Z1885 37),(R u120 Z2889 120)⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,Z1119,(R Z2169 u122 122),Z3334⟩,⟨⟨(R Z597 u92 92),(R Z4055 u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1311 u28 28) u58 58),Z2342,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4161 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1654 u92 92) u128 128),Z2647⟩,⟨⟨(R u71 Z322 71),Z3925,(R u71 Z322 71),(R u71 Z322 71)⟩,Z961,(R u101 Z1937 101),(R u57 Z3000 57)⟩,⟨⟨Z488,Z3999,Z488,Z488⟩,(R u7 Z1149 7),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨⟨Z662,Z4073,Z662,Z662⟩,(R Z1363 u28 28),Z2383,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z878,Z1728,Z2682⟩,⟨⟨(R u71 Z366 71),Z3945,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1002,Z2022,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z522,(R Z4018 u93 93),Z522,Z522⟩,Z1194,Z2237,Z3443⟩,⟨⟨(R u7 Z707 7),Z4093,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1472 u61 61),(R u64 Z2445 64),Z3656⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,Z904,Z1788,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,(R Z1049 u5 5),Z2122,(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩,⟨⟨(R Z570 u28 28),Z4037,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u120 Z1226 120),Z2262,Z3505⟩,⟨⟨Z759,Z4115,Z759,Z759⟩,Z1540,Z2511,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3754,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z798,Z4141,Z798,Z798⟩,Z1572,Z2616⟩,⟨⟨(R Z295 u69 69),(R Z3908 u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,Z932,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z476,Z3985,Z476,Z476⟩,Z1125,Z2183,Z3338⟩,⟨⟨Z605,(R Z4059 u93 93),Z605,Z605⟩,Z1331,(R Z2353 u62 62),Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),(R (R Z1658 u92 92) u128 128),Z2655⟩,⟨⟨(R u71 Z331 71),Z3929,(R u71 Z331 71),(R u71 Z331 71)⟩,Z971,(R u101 Z1941 101),(R u57 Z3010 57)⟩,⟨⟨Z493,Z4004,Z493,Z493⟩,(R u71 Z1163 71),Z2225,Z3408⟩,⟨⟨Z678,(R Z4079 u100 100),Z678,Z678⟩,Z1367,Z2392,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z882,Z1732,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z370 71),Z3949,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1018 u92 92),Z2052,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z529,(R Z4022 u100 100),Z529,Z529⟩,Z1210,Z2241,Z3452⟩,⟨⟨(R u7 Z722 7),(R Z4101 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1502,Z2470,Z3663⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,Z908,Z1822,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z450,Z3967,Z450,Z450⟩,Z1076,(R Z2138 u58 58),Z3319⟩,⟨⟨Z574,Z4041,Z574,Z574⟩,(R u57 Z1239 57),(R Z2271 u100 100),Z3510⟩,⟨⟨Z769,Z4119,Z769,Z769⟩,(R u126 Z1544 126),(R Z2563 u58 58),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,Z4147,Z802,Z802⟩,(R (R Z1605 u93 93) u127 127),Z2627⟩,⟨⟨(R u7 Z305 7),(R Z3915 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z943,(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z480,Z3989,Z480,Z480⟩,Z1129,Z2195,Z3352⟩,⟨⟨(R Z625 u5 5),Z4065,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u126 Z2369 126),Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,Z864,(R u37 (R u1 Z1678 1) 37),Z2662⟩,⟨⟨(R u7 Z339 7),(R Z3937 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z992 u28 28),(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57)⟩,⟨⟨Z499,Z4008,Z499,Z499⟩,(R u71 Z1172 71),Z2229,Z3427⟩,⟨⟨Z695,Z4084,Z695,Z695⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2404,Z3620⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z892,Z1757,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z392 1),Z3953,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1022 u92 92),(R u57 Z2067 57),(R u64 Z3220 64)⟩,⟨⟨Z541,Z4026,Z541,Z541⟩,(R u120 Z1217 120),Z2248,Z3458⟩,⟨⟨(R u71 Z739 71),(R Z4105 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1508,(R Z2485 u128 128),Z3674⟩⟩,⟨⟨⟨Z181,Z3895,Z181,Z181⟩,Z912,Z1842,Z2798⟩,⟨⟨Z454,Z3971,Z454,Z454⟩,Z1086,(R Z2143 u58 58),Z3323⟩,⟨⟨Z581,Z4045,Z581,Z581⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3519⟩,⟨⟨Z773,Z4123,Z773,Z773⟩,Z1553,Z2580,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z806,Z4153,Z806,Z806⟩,(R Z1627 u28 28),(R Z2643 u113 113)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3920,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z948,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z484,Z3993,Z484,Z484⟩,(R u7 Z1139 7),Z2214,Z3382⟩,⟨⟨Z654,Z4069,Z654,Z654⟩,Z1355,(R u126 Z2374 126),Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,Z873,Z1723,Z2675⟩,⟨⟨Z360,Z3941,Z360,Z360⟩,(R Z996 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,Z1183,Z2233,Z3434⟩,⟨⟨Z702,Z4089,Z702,Z702⟩,Z1455,(R (R Z2434 u109 109) u127 127),Z3647⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,Z899,(R Z1762 u100 100),Z2753⟩,⟨⟨(R u65 Z415 65),(R Z3959 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1032,(R u57 Z2080 57),(R u64 Z3271 64)⟩,⟨⟨Z548,Z4031,Z548,Z548⟩,Z1222,Z2255,Z3486⟩,⟨⟨(R u71 Z748 71),(R Z4109 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1517,(R u57 Z2493 57),Z3699⟩⟩,⟨⟨⟨Z261,Z3899,Z261,Z261⟩,Z916,(R u37 Z1875 37),Z2824⟩,⟨⟨Z458,Z3975,Z458,Z458⟩,Z1101,(R Z2165 u105 105),Z3330⟩,⟨⟨(R Z593 u92 92),(R Z4051 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1254 57),Z2330,Z3530⟩,⟨⟨Z777,(R Z4131 u127 127),Z777,Z777⟩,Z1562,(R (R Z2591 u113 113) u122 122),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z4137,Z794,Z794⟩,Z1568,Z2601⟩,⟨⟨Z289,Z3905,Z289,Z289⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R u120 Z2892 120)⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,Z1120,Z2170,Z3335⟩,⟨⟨(R Z598 u92 92),(R Z4056 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R Z4166 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z1655 u92 92) u128 128),Z2649⟩,⟨⟨(R u71 Z327 71),Z3926,(R u71 Z327 71),(R u71 Z327 71)⟩,Z964,(R u101 Z1938 101),(R u57 Z3001 57)⟩,⟨⟨Z489,Z4000,Z489,Z489⟩,Z1151,(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨⟨Z673,Z4074,Z673,Z673⟩,(R Z1364 u28 28),Z2385,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z879,Z1729,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z367 71),Z3946,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1003,Z2029,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z523,Z4019,Z523,Z523⟩,Z1196,Z2238,Z3445⟩,⟨⟨(R u7 Z710 7),Z4094,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1473 u61 61),(R u64 Z2451 64),Z3658⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,Z905,Z1791,(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z444,(R Z3964 u93 93),Z444,Z444⟩,Z1050,Z2126,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨(R Z571 u28 28),(R Z4038 u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u120 Z1227 120),Z2265,Z3506⟩,⟨⟨Z761,Z4116,Z761,Z761⟩,(R u126 Z1541 126),Z2541,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z4142,Z799,Z799⟩,Z1584,Z2618⟩,⟨⟨(R Z296 u69 69),Z3909,(R Z296 u69 69),(R Z296 u69 69)⟩,Z935,Z1905,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1126,Z2191,Z3339⟩,⟨⟨Z609,(R Z4060 u93 93),Z609,Z609⟩,(R (R Z1335 u89 89) u92 92),Z2366,Z3569⟩⟩,⟨⟨⟨Z61,Z3792,Z61,Z61⟩,(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),Z2656⟩,⟨⟨(R u71 Z332 71),Z3930,(R u71 Z332 71),(R u71 Z332 71)⟩,Z973,Z1957,(R u57 Z3011 57)⟩,⟨⟨Z494,(R Z4005 u100 100),Z494,Z494⟩,(R u71 Z1165 71),Z2226,Z3422⟩,⟨⟨Z689,(R Z4080 u100 100),Z689,Z689⟩,Z1384,Z2394,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z883,Z1734,(R Z2697 u100 100)⟩,⟨⟨Z386,Z3950,Z386,Z386⟩,Z1019,(R u120 Z2053 120),(R u126 Z3204 126)⟩,⟨⟨Z535,Z4023,Z535,Z535⟩,(R u120 Z1212 120),Z2242,Z3454⟩,⟨⟨(R u7 Z723 7),(R Z4102 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1503,Z2479,Z3665⟩⟩,⟨⟨⟨Z164,Z3887,Z164,Z164⟩,Z909,Z1839,(R u120 Z2795 120)⟩,⟨⟨Z451,(R Z3968 u100 100),Z451,Z451⟩,Z1079,(R Z2140 u58 58),Z3320⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,(R u57 Z1242 57),(R Z2273 u100 100),Z3512⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,(R u126 Z1545 126),(R Z2565 u58 58),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z803,Z4148,Z803,Z803⟩,Z1606,Z2630⟩,⟨⟨(R u7 Z306 7),(R Z3916 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,Z944,(R u37 Z1912 37),(R u57 Z2920 57)⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,(R u7 Z1132 7),Z2201,Z3353⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4066,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R (R Z1339 u89 89) u122 122),Z2370,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,Z865,(R u101 (R u65 Z1692 65) 101),Z2663⟩,⟨⟨(R u7 Z340 7),(R Z3938 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z993,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z500,Z4009,Z500,Z500⟩,(R u71 Z1174 71),Z2230,Z3430⟩,⟨⟨Z697,Z4085,Z697,Z697⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2406,Z3635⟩⟩,⟨⟨⟨Z152,Z3862,Z152,Z152⟩,Z894,Z1758,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z3954,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1023,(R u57 Z2070 57),(R u64 Z3221 64)⟩,⟨⟨Z544,Z4027,Z544,Z544⟩,Z1219,Z2250,Z3477⟩,⟨⟨(R u71 Z740 71),(R Z4106 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1511,(R Z2486 u128 128),Z3689⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z913,Z1843,(R u126 Z2799 126)⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,Z1097,Z2156,Z3324⟩,⟨⟨Z583,Z4047,Z583,Z583⟩,(R u57 Z1250 57),(R u37 Z2294 37),Z3522⟩,⟨⟨Z774,Z4126,Z774,Z774⟩,Z1554,Z2583,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,Z4155,Z808,Z808⟩,Z1634,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z319 71),Z3921,(R u71 Z319 71),(R u71 Z319 71)⟩,Z950,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z485,Z3994,Z485,Z485⟩,(R u7 Z1141 7),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨⟨Z656,Z4070,Z656,Z656⟩,Z1358,(R u126 Z2375 126),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,Z875,Z1724,Z2677⟩,⟨⟨(R u71 Z362 71),Z3942,(R u71 Z362 71),(R u71 Z362 71)⟩,Z997,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z514,Z4014,Z514,Z514⟩,Z1184,Z2234,Z3436⟩,⟨⟨Z703,Z4090,Z703,Z703⟩,Z1461,Z2435,Z3651⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,Z901,Z1765,Z2760⟩,⟨⟨(R u65 Z418 65),Z3960,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1041,Z2086,(R u64 Z3274 64)⟩,⟨⟨Z557,(R Z4033 u127 127),Z557,Z557⟩,(R u120 Z1223 120),Z2256,Z3500⟩,⟨⟨(R u71 Z749 71),(R Z4111 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1537,(R u57 Z2497 57),Z3701⟩⟩,⟨⟨⟨Z264,Z3900,Z264,Z264⟩,Z917,(R u37 Z1876 37),(R Z2829 u56 56)⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,Z1102,(R (R Z2166 u105 105) u122 122),Z3331⟩,⟨⟨Z594,(R Z4052 u93 93),Z594,Z594⟩,Z1288,Z2333,Z3531⟩,⟨⟨Z787,Z4132,Z787,Z787⟩,Z1563,(R (R Z2592 u113 113) u122 122),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,(R Z4139 u127 127),Z796,Z796⟩,Z1569,Z2607⟩,⟨⟨Z293,Z3906,Z293,Z293⟩,Z926,(R u101 Z1889 101),(R u120 Z2898 120)⟩,⟨⟨Z472,(R Z3983 u93 93),Z472,Z472⟩,Z1123,Z2174,Z3336⟩,⟨⟨Z599,(R Z4057 u93 93),Z599,Z599⟩,(R Z1313 u58 58),Z2347,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z830 1),(R Z1656 u128 128),Z2650⟩,⟨⟨(R u71 Z328 71),Z3927,(R u71 Z328 71),(R u71 Z328 71)⟩,Z966,(R u101 Z1939 101),(R u57 Z3002 57)⟩,⟨⟨Z491,(R Z4001 u93 93),Z491,Z491⟩,(R u71 Z1158 71),Z2223,Z3397⟩,⟨⟨Z675,Z4076,Z675,Z675⟩,(R Z1365 u28 28),Z2388,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z880,Z1730,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z368 71),Z3947,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1009,(R Z2035 u56 56),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z525,Z4020,Z525,Z525⟩,Z1199,Z2239,Z3446⟩,⟨⟨(R u7 Z713 7),Z4097,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1500,(R u64 Z2455 64),Z3660⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,Z906,(R Z1813 u100 100),(R u120 Z2791 120)⟩,⟨⟨Z446,Z3965,Z446,Z446⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2132,Z3317⟩,⟨⟨(R Z572 u28 28),Z4039,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u120 Z1228 120),Z2268,Z3508⟩,⟨⟨Z764,Z4117,Z764,Z764⟩,(R u126 Z1542 126),Z2544,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z4144,Z800,Z800⟩,Z1585,Z2619⟩,⟨⟨(R Z298 u69 69),Z3910,(R Z298 u69 69),(R Z298 u69 69)⟩,Z938,(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z478,(R Z3987 u100 100),Z478,Z478⟩,Z1127,Z2193,Z3341⟩,⟨⟨(R Z620 u5 5),(R Z4062 u93 93),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u126 Z2367 126),Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),Z2657⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3933,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z976,Z1958,(R u57 Z3012 57)⟩,⟨⟨Z496,Z4006,Z496,Z496⟩,(R u71 Z1169 71),Z2227,Z3424⟩,⟨⟨Z690,Z4082,Z690,Z690⟩,(R (R Z1388 u89 89) u92 92),Z2395,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z884,Z1755,(R u37 Z2703 37)⟩,⟨⟨Z387,Z3951,Z387,Z387⟩,(R Z1020 u92 92),(R u120 Z2057 120),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z538,Z4024,Z538,Z538⟩,Z1213,Z2243,Z3455⟩,⟨⟨(R u71 Z733 71),(R Z4103 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1505,(R Z2482 u128 128),Z3666⟩⟩,⟨⟨⟨Z178,Z3888,Z178,Z178⟩,Z910,Z1840,(R u126 Z2796 126)⟩,⟨⟨Z452,Z3969,Z452,Z452⟩,Z1080,(R Z2141 u58 58),Z3321⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,(R u57 Z1244 57),(R Z2274 u100 100),Z3514⟩,⟨⟨Z771,Z4121,Z771,Z771⟩,(R u126 Z1546 126),(R Z2566 u58 58),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,Z4150,Z804,Z804⟩,(R u64 Z1615 64),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z315 7),Z3918,(R u7 Z315 7),(R u7 Z315 7)⟩,Z945,(R u37 Z1913 37),(R u57 Z2921 57)⟩,⟨⟨Z482,Z3991,Z482,Z482⟩,(R u7 Z1135 7),Z2203,Z3357⟩,⟨⟨Z652,(R Z4067 u100 100),Z652,Z652⟩,Z1341,(R u126 Z2371 126),Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z868,(R u101 (R u65 Z1698 65) 101),Z2667⟩,⟨⟨(R u7 Z341 7),Z3939,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z994 u28 28),(R u37 (R u7 Z1974 7) 37),Z3052⟩,⟨⟨Z503,Z4010,Z503,Z503⟩,(R u71 Z1175 71),Z2231,Z3432⟩,⟨⟨Z700,Z4086,Z700,Z700⟩,(R (R Z1392 u92 92) u123 123),Z2415,Z3644⟩⟩,⟨⟨⟨Z153,Z3863,Z153,Z153⟩,Z895,(R Z1760 u100 100),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z402 1),Z3955,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1025,(R u57 Z2074 57),(R Z3237 u61 61)⟩,⟨⟨Z545,Z4028,Z545,Z545⟩,Z1220,Z2252,Z3479⟩,⟨⟨(R u71 Z745 71),(R Z4107 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1512,(R Z2487 u128 128),Z3690⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3897,(R Z189 u100 100),(R Z189 u100 100)⟩,Z914,Z1844,Z2806⟩,⟨⟨Z456,Z3973,Z456,Z456⟩,Z1098,Z2158,Z3327⟩,⟨⟨Z585,(R Z4049 u127 127),Z585,Z585⟩,(R u57 Z1251 57),(R Z2299 u61 61),Z3527⟩,⟨⟨Z775,Z4127,Z775,Z775⟩,Z1557,(R (R Z2588 u113 113) u122 122),Z3725⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,(R Z4157 u127 127),Z811,Z811⟩,Z1635,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z320 71),Z3922,(R u71 Z320 71),(R u71 Z320 71)⟩,Z952,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z486,Z3996,Z486,Z486⟩,(R u7 Z1146 7),(R Z2218 u105 105),Z3385⟩,⟨⟨Z657,Z4071,Z657,Z657⟩,Z1361,(R Z2377 u109 109),Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,Z1726,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z363 71),Z3943,(R u71 Z363 71),(R u71 Z363 71)⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z515,(R Z4016 u127 127),Z515,Z515⟩,Z1187,Z2235,Z3437⟩,⟨⟨Z704,Z4091,Z704,Z704⟩,(R Z1469 u61 61),Z2437,Z3652⟩⟩,⟨⟨⟨Z157,Z3875,Z157,Z157⟩,Z902,Z1773,Z2772⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3961,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1044 u5 5),Z2117,(R u64 Z3283 64)⟩,⟨⟨Z568,(R Z4034 u93 93),Z568,Z568⟩,(R u120 Z1224 120),Z2259,Z3501⟩,⟨⟨(R u71 Z751 71),(R (R Z4113 u100 100) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1538,(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨Z267,Z3902,Z267,Z267⟩,Z919,(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨⟨Z460,(R Z3979 u127 127),Z460,Z460⟩,Z1113,(R (R Z2167 u105 105) u122 122),Z3332⟩,⟨⟨(R Z595 u92 92),(R (R Z4053 u93 93) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1309 u28 28),Z2336,Z3534⟩,⟨⟨Z788,Z4133,Z788,Z788⟩,Z1564,(R Z2593 u122 122),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,Z4140,Z797,Z797⟩,Z1571,Z2615⟩,⟨⟨(R Z294 u69 69),(R Z3907 u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,Z928,(R u101 Z1890 101),(R u120 Z2904 120)⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,Z1124,Z2177,Z3337⟩,⟨⟨Z602,(R Z4058 u93 93),Z602,Z602⟩,(R (R Z1314 u28 28) u58 58),(R Z2350 u62 62),Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,Z833,(R (R Z1657 u92 92) u128 128),Z2651⟩,⟨⟨(R u71 Z330 71),Z3928,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,(R u101 Z1940 101),(R u57 Z3003 57)⟩,⟨⟨Z492,Z4002,Z492,Z492⟩,(R u71 Z1161 71),Z2224,Z3403⟩,⟨⟨Z677,(R Z4078 u127 127),Z677,Z677⟩,(R Z1366 u28 28),Z2389,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z881,Z1731,Z2688⟩,⟨⟨(R u71 Z369 71),(R Z3948 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1017 u92 92),(R u120 Z2051 120),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,(R Z1205 u56 56),Z2240,Z3449⟩,⟨⟨(R u7 Z716 7),Z4098,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1501,Z2468,Z3661⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,Z907,(R Z1814 u100 100),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z447,Z3966,Z447,Z447⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2135,Z3318⟩,⟨⟨Z573,Z4040,Z573,Z573⟩,Z1229,(R Z2270 u100 100),Z3509⟩,⟨⟨Z765,Z4118,Z765,Z765⟩,Z1543,(R Z2562 u58 58),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,(R Z4146 u127 127),Z801,Z801⟩,(R (R Z1603 u93 93) u127 127),Z2626⟩,⟨⟨(R u7 Z304 7),Z3914,(R u7 Z304 7),(R u7 Z304 7)⟩,Z940,(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z479,Z3988,Z479,Z479⟩,Z1128,Z2194,Z3351⟩,⟨⟨(R Z621 u5 5),(R (R Z4064 u93 93) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2368,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1677 1) 37),Z2661⟩,⟨⟨Z334,Z3934,Z334,Z334⟩,(R Z991 u28 28),(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z497,Z4007,Z497,Z497⟩,(R u71 Z1171 71),Z2228,Z3425⟩,⟨⟨Z691,Z4083,Z691,Z691⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2401,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z891,Z1756,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z389 1),Z3952,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1021 u92 92),(R Z2059 u100 100),(R u64 Z3219 64)⟩,⟨⟨Z540,Z4025,Z540,Z540⟩,(R u120 Z1215 120),Z2245,Z3456⟩,⟨⟨(R u71 Z736 71),(R Z4104 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1506,(R Z2484 u128 128),Z3670⟩⟩,⟨⟨⟨Z179,Z3890,Z179,Z179⟩,Z911,Z1841,(R u126 Z2797 126)⟩,⟨⟨Z453,Z3970,Z453,Z453⟩,Z1083,(R Z2142 u58 58),Z3322⟩,⟨⟨Z579,Z4044,Z579,Z579⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3515⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,(R Z1547 u93 93),(R Z2567 u58 58),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z805,(R Z4152 u127 127),Z805,Z805⟩,(R u64 Z1626 64),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z316 7),Z3919,(R u7 Z316 7),(R u7 Z316 7)⟩,Z947,Z1931,(R u57 Z2922 57)⟩,⟨⟨Z483,Z3992,Z483,Z483⟩,(R u7 Z1137 7),Z2205,Z3372⟩,⟨⟨Z653,Z4068,Z653,Z653⟩,Z1353,(R u126 Z2372 126),Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,Z871,Z1712,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z343 7),Z3940,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z995 u28 28),(R u101 (R u71 Z1988 71) 101),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z509,Z4011,Z509,Z509⟩,Z1182,Z2232,Z3433⟩,⟨⟨Z701,Z4088,Z701,Z701⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2432 u109 109) u127 127),Z3645⟩⟩,⟨⟨⟨Z154,Z3864,Z154,Z154⟩,Z897,(R Z1761 u100 100),(R Z2722 u61 61)⟩,⟨⟨Z410,Z3957,Z410,Z410⟩,Z1028,(R u57 Z2076 57),(R u64 Z3270 64)⟩,⟨⟨Z546,Z4029,Z546,Z546⟩,(R u120 Z1221 120),Z2253,Z3483⟩,⟨⟨(R u71 Z746 71),(R Z4108 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1514,(R u57 Z2490 57),Z3696⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3898,(R Z190 u100 100),(R Z190 u100 100)⟩,Z915,(R u37 Z1873 37),Z2817⟩,⟨⟨Z457,Z3974,Z457,Z457⟩,Z1100,(R (R Z2164 u105 105) u122 122),Z3328⟩,⟨⟨Z587,(R Z4050 u93 93),Z587,Z587⟩,(R u57 Z1253 57),Z2329,Z3528⟩,⟨⟨Z776,(R Z4130 u127 127),Z776,Z776⟩,Z1560,(R (R Z2589 u113 113) u122 122),Z3727⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R u1 Z814 1),Z4159,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1646,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z321 71),Z3924,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z487,(R Z3998 u127 127),Z487,Z487⟩,(R u7 Z1148 7),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨⟨Z659,Z4072,Z659,Z659⟩,(R Z1362 u28 28),Z2382,Z3593⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,Z877,Z1727,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z365 71),(R Z3944 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1000,Z2011,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,Z1193,Z2236,Z3439⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,(R Z1470 u61 61),(R u64 Z2438 64),Z3653⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,Z903,Z1787,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R Z1046 u5 5),Z2119,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨(R Z569 u28 28),Z4035,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1225,Z2261,Z3503⟩,⟨⟨Z758,Z4114,Z758,Z758⟩,(R u126 Z1539 126),(R u57 Z2503 57),Z3708⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3903,(R Z269 u5 5),(R Z269 u5 5)⟩,Z921,(R u37 Z1880 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z467,Z3980,Z467,Z467⟩,Z1116,(R (R Z2168 u105 105) u122 122),Z3333⟩,⟨⟨(R Z596 u92 92),(R Z4054 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3536⟩,⟨⟨Z790,Z4134,Z790,Z790⟩,Z1565,Z2594,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
