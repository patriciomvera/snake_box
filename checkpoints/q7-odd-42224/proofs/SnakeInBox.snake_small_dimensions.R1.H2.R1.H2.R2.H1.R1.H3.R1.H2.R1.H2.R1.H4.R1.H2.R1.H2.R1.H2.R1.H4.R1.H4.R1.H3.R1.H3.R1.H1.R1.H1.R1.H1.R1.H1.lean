import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2366294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436415016) (lf 57349) (lf 57349)) (lf 99517413499043) (lf 141300197695649) (lf 140203773452463)) (node (node (lf 647185) (lf 109964048269376) (lf 647185) (lf 647185)) (lf 130303739125901) (lf 15906513101) (lf 140203773386943)) (node (node (lf 100615985504407) (lf 17047486560) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 53332555767837) (lf 3309887)) (node (lf 2214846491) (lf 68723570860085) (lf 1099008066820014244) (lf 1695879))) (node (node (node (lf 4630585349) (lf 15302230116) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 46734143692805) (lf 1153054011731607728)) (node (node (lf 5436219409) (lf 15033983072) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 132505178579145) (lf 1157564759124345056)) (node (lf 101715094462613) (lf 9002857885867424759972) (lf 1826911) (lf 3342667)) (node (lf 1318945) (lf 106115557138589) (lf 925737) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 15436513332) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 5436416069) (lf 138554908639412)) (node (node (lf 10403111059) (lf 17047289928) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 186922681532436) (lf 3547567)) (node (lf 102814874558611) (lf 106115288719541) (lf 1585320401457250336) (lf 3162479)) (node (lf 123708011454623) (lf 106115691405487) (lf 68727060930661) (lf 17046896664))) (node (node (node (lf 110511187435657) (lf 16107618416) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 12175328519692063703106) (lf 141304224768221)) (node (node (lf 86321931657363) (lf 15033172052) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 123159866572952) (lf 3326235)) (node (lf 121506572230797) (lf 1414164371881812010) (lf 15504023779) (lf 11274616839)) (node (lf 11208532131) (lf 9371810785588751483038) (lf 139104127590573) (lf 138548935098396)))) (node (node (node (node (lf 9518817198302440767492) (lf 12081004596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 9445602264933595545760) (lf 1974385)) (node (node (lf 647215) (lf 123158187999296) (lf 647215) (lf 647215)) (lf 130304007577741) (lf 15906611405) (lf 1153061708313116862)) (node (node (lf 118209782210711) (lf 17047519332) (lf 118209782210711) (lf 118209782210711)) (lf 169328817643540) (lf 139103322218715) (lf 3440961)) (node (lf 6375858207) (lf 68723839311901) (lf 130857387704518) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 2080940) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 112713432342661) (lf 2007251)) (node (node (lf 10805715081) (lf 16107044931) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 132505178579089) (lf 1157563658807279808)) (node (lf 119309428072601) (lf 9002857885867424645268) (lf 140202833862871) (lf 3424597)) (node (lf 35736342732825) (lf 139101174472861) (lf 7315742763) (lf 102264782405656))) (node (node (node (lf 22541666164741) (lf 12483739706) (lf 22541666164741) (lf 22541666164741)) (lf 101716168319113) (lf 119310502125765) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 1753295) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 122610110881943) (lf 3211535)) (node (lf 981871590655615122) (lf 106115288719513) (lf 141302345490653) (lf 3187075)) (node (lf 106113677893777) (lf 106115691372703) (lf 139104396091627) (lf 12215091228))) (node (node (node (lf 7379382255801213173892) (lf 13087752250) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 1925325) (lf 9445872513900345131196)) (node (node (lf 99516339658901) (lf 16912449620) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 14832853147) (lf 3522845)) (node (lf 121506840682637) (lf 138001528610971) (lf 15504007331) (lf 12080021511)) (node (lf 11476983971) (lf 35738356162593) (lf 9298240007368016167084) (lf 12215189544)))) (node (node (node (node (lf 1597573) (lf 1409091) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 1597507) (lf 141303419363565)) (node (node (lf 1433745) (lf 138551351017536) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 778319) (lf 141304359002305)) (node (node (lf 7896026205551489900678) (lf 138554572243056) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101716973740197) (lf 123709890863261) (lf 3178821)) (node (lf 14966595743) (lf 106115557187741) (lf 1071983720075411622) (lf 1884167))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 918844288368394372) (lf 2056371)) (node (node (lf 14027071633) (lf 13422420040) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 132506252353681) (lf 3227907)) (node (lf 7969822186296669536392) (lf 105015642841239) (lf 140202699612319) (lf 3277151)) (node (lf 53328528744465) (lf 139100905906333) (lf 15906726059) (lf 13892780056))) (node (node (node (lf 79791760605864921497911300) (lf 13423263816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 828755251310133384) (lf 936859236700815496) (lf 16846250171)) (node (node (lf 46732801122323) (lf 1884239) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 972895731106496662) (lf 3162391)) (node (lf 85835946946058649289785356) (lf 101716973658265) (lf 141302345474257) (lf 3416479)) (node (lf 123705863905425) (lf 105015911309487) (lf 139104127639725) (lf 109961632350236))) (node (node (node (lf 95117487743109) (lf 14362820666) (lf 95117487743109) (lf 95117487743109)) (lf 97318390292645) (lf 1925339) (lf 9445872510601273245884)) (node (node (lf 810731505810817156) (lf 1884374) (lf 810731505810817156) (lf 810731505810817156)) (lf 12282405043) (lf 14698569883) (lf 3375413)) (node (lf 121508719730829) (lf 9224227824150619963546) (lf 7315693637) (lf 12483354682)) (node (lf 8338730055520019054755) (lf 1441187619047604256) (lf 1648379043718479918) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 1695916) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 1728707) (lf 1153054011731837136)) (node (node (lf 927837191354318982) (lf 1597519) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 1827023) (lf 141304224686305)) (node (lf 1261025489527685140) (lf 103915996881045) (lf 1008927827197264028) (lf 3162443)) (node (lf 12819095703) (lf 103916399599773) (lf 827465) (lf 16912539772))) (node (node (node (lf 1105927) (lf 12080283700) (lf 1105927) (lf 1105927)) (lf 2751782921) (lf 7896134315035445444742) (lf 1126034062429536434)) (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14698569875) (lf 3350935)) (node (lf 50031738724379) (lf 855785096552530070) (lf 9371950412022486253726) (lf 3514795)) (node (lf 106113677910173) (lf 35738356244527) (lf 9224444023324234498218) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 1753270) (lf 92919001325701) (lf 92919001325701)) (lf 58827831861283) (lf 647245) (lf 208915598770236)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607917) (lf 123709622509721) (lf 3408153)) (node (lf 88521223397517) (lf 864792845495894168) (lf 9445746397716005191840) (lf 3383707)) (node (lf 8265006124671624741008) (lf 140200551866527) (lf 139104396091597) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 131953878499386) (lf 95118293049477) (lf 95118293049477)) (lf 103915460059301) (lf 7315497029) (lf 141304358756543)) (node (node (lf 1252017190627065862) (lf 125359358771296) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12550856883) (lf 68725987057755) (lf 3522869)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 1099008066820260004) (lf 1597575)) (node (lf 55528894308389) (lf 141300197744801) (lf 132507192058031) (lf 11274977320))))) (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 141300197630113) (lf 8855513644349823500462)) (node (node (lf 253959) (lf 13893107776) (lf 253959) (lf 253959)) (lf 103915728511141) (lf 14027432077) (lf 1153061709118554334)) (node (node (lf 118208171548823) (lf 15436906596) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3326271)) (node (lf 2080595991) (lf 68723570860061) (lf 131407143526599) (lf 688135))) (node (node (node (lf 2483200005) (lf 1884332) (lf 2483200005) (lf 2483200005)) (lf 127004935774371) (lf 55531042021381) (lf 1153054011597390000)) (node (node (lf 9731940489) (lf 15302418532) (lf 9731940489) (lf 9731940489)) (lf 4228243499) (lf 114912724066449) (lf 1157564759124345024)) (node (lf 101715631349911) (lf 9002857885867424759956) (lf 1576312102422429726) (lf 3178833)) (node (lf 35736342749209) (lf 139101174472885) (lf 598057) (lf 11543969816))) (node (node (node (lf 1368199) (lf 131953475846196) (lf 1368199) (lf 1368199)) (lf 101716705222823) (lf 4899512329) (lf 17114833147)) (node (node (lf 14161207443) (lf 688207) (lf 14161207443) (lf 14161207443)) (lf 11216124826914795094032) (lf 1531274456545656852) (lf 3178761)) (node (lf 120407060603027) (lf 101717107974313) (lf 1585320401323032608) (lf 3285391)) (node (lf 88521223381137) (lf 106115691405471) (lf 68726792429645) (lf 92369446043676))) (node (node (node (lf 110512261177481) (lf 16912924796) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 1695949) (lf 141304224653501)) (node (node (lf 99516071190675) (lf 15301640276) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 14967087323) (lf 3391773)) (node (lf 121508719730843) (lf 1414164371881811994) (lf 15772459235) (lf 11275395112)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 130307497500845) (lf 17046929436)))) (node (node (node (node (lf 1106053) (lf 1491116) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 9445602264933595480224) (lf 7584194641)) (node (node (lf 9961593105864873607174) (lf 125357211287616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304812884133) (lf 14832738445) (lf 1148555359906676926)) (node (node (lf 6715326495144419672198) (lf 16108011632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 169328347742228) (lf 123709890977949) (lf 3506497)) (node (lf 10805829787) (lf 68723570810909) (lf 130857387704486) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 12215287860) (lf 13221568645) (lf 13221568645)) (lf 100617059360931) (lf 125907571875973) (lf 2007219)) (node (node (lf 11879456905) (lf 16107724912) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 132506252353737) (lf 3162371)) (node (lf 6789122479188201341064) (lf 105015777091751) (lf 123710025162911) (lf 3490133)) (node (lf 53328528777241) (lf 103915996946589) (lf 1630363545496281130) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 12886392896) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 110514274869385) (lf 17114816747)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 118211661586583) (lf 3260687)) (node (lf 981886983952629915) (lf 101717107875993) (lf 123710025212065) (lf 3219847)) (node (lf 123705863938193) (lf 140200686117047) (lf 132507057873069) (lf 102265050841116))) (node (node (node (lf 7379454313395251101828) (lf 109963645616186) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 1794255) (lf 9445872513900345000124)) (node (node (lf 99516071190661) (lf 2080852) (lf 99516071190661) (lf 99516071190661)) (lf 8855301943827497320592) (lf 14967070931) (lf 3506467)) (node (lf 121508719763613) (lf 7010609527555859234970) (lf 15772442787) (lf 12080701492)) (node (lf 12013854883) (lf 1441187619047702576) (lf 8855504637150434525356) (lf 102265856147496)))) (node (node (node (node (lf 1204359) (lf 1597612) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 565315) (lf 132507192107185)) (node (node (lf 1302663) (lf 17047224384) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 909391) (lf 141304358904033)) (node (node (lf 1253401) (lf 17047617648) (lf 1253401) (lf 1253401)) (lf 101716973740181) (lf 139103322218653) (lf 3195205)) (node (lf 10671579287) (lf 103916399665325) (lf 925797) (lf 1884295))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 1026930679425286276) (lf 1859795)) (node (node (lf 14027202705) (lf 13422461000) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 8265082710607389065360) (lf 3252619)) (node (lf 7969822190145161576584) (lf 105015642742935) (lf 140202699579551) (lf 3408225)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 16040943843) (lf 10201235480))) (node (node (node (lf 84122371432581) (lf 1491023) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802173576) (lf 972888033719779464) (lf 16846119099)) (node (node (lf 29139004497941) (lf 1884367) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 999917878962077846) (lf 3277079)) (node (lf 85837127663781805736280084) (lf 106115288604825) (lf 141302345441441) (lf 3441021)) (node (lf 123708011454617) (lf 105015911309471) (lf 139104396091621) (lf 10469629980))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 103915728511147) (lf 1053962173398220994) (lf 141304358985967)) (node (node (lf 810733704834072708) (lf 16107880560) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550840499) (lf 9224371956933029675162) (lf 3391797)) (node (lf 6936696433977169445004) (lf 9224218816401005428890) (lf 6778560549) (lf 12886007872)) (node (lf 1351717) (lf 1441187618913386528) (lf 132507192090855) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 1409108) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 1859779) (lf 1153054011731837104)) (node (node (lf 1187857) (lf 688195) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 1958095) (lf 141304224686273)) (node (lf 1261021641035644936) (lf 134702859460757) (lf 1135030266232520860) (lf 3195211)) (node (lf 14966579351) (lf 139100906021037) (lf 827433) (lf 2080775))) (node (node (node (lf 73735) (lf 14362771508) (lf 73735) (lf 73735)) (lf 3288670245) (lf 8486430125394151096454) (lf 16980549861)) (node (node (lf 1234000593027235859) (lf 15436677192) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416622121) (lf 981902380672499858) (lf 3416479)) (node (lf 10404368998033204142098) (lf 828762948696850582) (lf 1843297) (lf 3228009)) (node (lf 123705863954589) (lf 35738356244511) (lf 1941613) (lf 15436283928))) (node (node (node (lf 110511187370117) (lf 15033876576) (lf 110511187370117) (lf 110511187370117)) (lf 96218878664867) (lf 745549) (lf 208915598639164)) (node (node (lf 46732801155093) (lf 2080847) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 119311441666201) (lf 3424537)) (node (lf 121506840682651) (lf 864792845361676440) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 8265006124671490523280) (lf 140200551833775) (lf 139104396091565) (lf 125354795368476))) (node (node (node (lf 112710479093893) (lf 138550948364346) (lf 112710479093893) (lf 112710479093893)) (lf 95119232770189) (lf 7315628109) (lf 140204578824415)) (node (node (lf 87421443301523) (lf 15436873824) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 68725718605909) (lf 3359035)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 1062975421309026468) (lf 13422362631)) (node (lf 95119098552483) (lf 141300197728433) (lf 140203907735727) (lf 14362673192))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 125906229436579) (lf 7121298999747529801888) (lf 9372026984762365821102)) (node (node (lf 385055) (lf 12885590080) (lf 385055) (lf 385055)) (lf 97318390243469) (lf 14832738501) (lf 1153061709118554302)) (node (node (lf 118209782161559) (lf 131956697071716) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 68725718556749) (lf 3350935)) (node (lf 4228112407) (lf 35738221977629) (lf 131407143526567) (lf 1106004))) (node (node (node (lf 4630814725) (lf 16107536496) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 97926681079912863791333380) (lf 2056437)) (node (node (lf 10805715085) (lf 1884227) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 132506252353741) (lf 1157564759124213952)) (node (lf 119307817394327) (lf 9002839869819446395028) (lf 123710025195735) (lf 3211601)) (node (lf 53328528793625) (lf 106115557073053) (lf 1621357445216010280) (lf 98966247473176))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 97318121824393) (lf 5436416009) (lf 16980599019)) (node (node (lf 12013756563) (lf 1695828) (lf 12013756563) (lf 12013756563)) (lf 97318524526761) (lf 119311441748167) (lf 3326217)) (node (lf 120409073885339) (lf 101717107974297) (lf 123710025212121) (lf 3252619)) (node (lf 106113677893785) (lf 140200686117051) (lf 13429734148749317144652) (lf 11544002588))) (node (node (node (lf 110512261243017) (lf 2080950) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 1679555) (lf 141304224522429)) (node (node (lf 99516339626131) (lf 1884244) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 14832853203) (lf 3440925)) (node (lf 88521223348365) (lf 1414163272302936090) (lf 15369789603) (lf 1409031)) (node (lf 12013838499) (lf 9371806279240076607646) (lf 139104127393965) (lf 11544100904)))) (node (node (node (node (lf 1204357) (lf 12483657786) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 9445602264933327044768) (lf 7584194609)) (node (node (lf 1187975) (lf 15436611648) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 8707854109071898083468) (lf 141304359002353)) (node (node (lf 7895918115861830975622) (lf 16913318012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136010772) (lf 139103053766813) (lf 3522881)) (node (lf 10805829783) (lf 106115557187765) (lf 127008761233574) (lf 15301640199))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 125907840311429) (lf 2056419)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 123709085524113) (lf 3187075)) (node (lf 7969714099905612644488) (lf 101717107859607) (lf 140202833862815) (lf 3539285)) (node (lf 53330676293661) (lf 139100905971885) (lf 16040960235) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 1491011) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173604) (lf 119310502125705) (lf 17114816731)) (node (node (lf 29138736029715) (lf 15301640271) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 999917878962176198) (lf 3326223)) (node (lf 981886983952621714) (lf 106115288703145) (lf 141302345474265) (lf 3375485)) (node (lf 123708011454621) (lf 140200686117039) (lf 139104127639781) (lf 105563585773596))) (node (node (node (lf 7379454317793297612932) (lf 13893058618) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053937981860438178) (lf 1794243) (lf 9445872513899808129212)) (node (node (lf 99516339626117) (lf 15034138720) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497287824) (lf 16846151899) (lf 3178801)) (node (lf 121506572181645) (lf 9224227824150620029098) (lf 8634112179769926238370) (lf 1490951)) (node (lf 15235080355) (lf 1441187619047702560) (lf 9298240007368015970476) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 13423181896) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 1614019) (lf 141303419363505)) (node (node (lf 1433759) (lf 13422362691) (lf 1433759) (lf 1433759)) (lf 8707655931444491223180) (lf 1712335) (lf 141304358904001)) (node (node (lf 13745439023113) (lf 17047715964) (lf 13745439023113) (lf 13745439023113)) (lf 101716973625493) (lf 139103053652125) (lf 3227973)) (node (lf 12819095707) (lf 103916399665309) (lf 7584129097) (lf 16107044871))) (node (node (node (lf 13221798021) (lf 12080242740) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 1026932878448541828) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 14362935368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 14698602707) (lf 3285391)) (node (lf 7969822190145161560200) (lf 7010591510958326464662) (lf 8265145767599913156766) (lf 3440993)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 16040943787) (lf 14362542104))) (node (node (node (lf 92918464454789) (lf 1695926) (lf 92918464454789) (lf 92918464454789)) (lf 828759099802157192) (lf 972891882211819656) (lf 2072701)) (node (node (lf 46731190542357) (lf 16107044943) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 999917328870719638) (lf 3293463)) (node (lf 85837127663781805736230924) (lf 864792845495992472) (lf 9445746397716005191888) (lf 3506557)) (node (lf 123708011454609) (lf 140200551866551) (lf 132507057823949) (lf 10469670940))) (node (node (node (lf 112710479126669) (lf 125356808634426) (lf 112710479126669) (lf 112710479126669)) (lf 97318390292621) (lf 5436448837) (lf 141304358887647)) (node (node (lf 1237015) (lf 16913186940) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 1810525) (lf 3424565)) (node (lf 8117288054694580748428) (lf 9224227823600260169882) (lf 130307497681061) (lf 1597447)) (node (lf 29139809902627) (lf 106115691389089) (lf 140203907735787) (lf 11274936360)))) (node (node (node (node (lf 873787397950718084) (lf 1753260) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 1613893) (lf 1085498367919390896)) (node (node (lf 1140957193) (lf 1597524) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 101553901283135817486237712) (lf 141304224555201)) (node (lf 1261025489527685128) (lf 134702322458773) (lf 1135028616763637916) (lf 3244363)) (node (lf 14966841503) (lf 139100906021021) (lf 6778593321) (lf 2080903))) (node (node (node (lf 188423) (lf 123157382692916) (lf 188423) (lf 188423)) (lf 2751766537) (lf 8486466157489704943750) (lf 16980549813)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 186923151433796) (lf 3449251)) (node (lf 102815008792731) (lf 855785096552431766) (lf 1585320401457348688) (lf 3359083)) (node (lf 106113677910169) (lf 1432179320012783646) (lf 68727060930667) (lf 131951596797976))) (node (node (node (lf 110512261111941) (lf 15302312036) (lf 110512261111941) (lf 110512261111941)) (lf 102816082665643) (lf 745551) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 2080975) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 123709622395033) (lf 3490073)) (node (lf 86322065875085) (lf 1531963) (lf 9445746397715736690848) (lf 10469212167)) (node (lf 2885984291) (lf 140200551833759) (lf 132507057627309) (lf 15436316700))) (node (node (node (lf 112711552966797) (lf 17047175226) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125925) (lf 14027432133) (lf 140204578824383)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 53332555767885) (lf 3244351)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 1099004218327990436) (lf 13422878792)) (node (lf 99517145063587) (lf 106115288670369) (lf 140203773485287) (lf 123156577386536))))) (node (node (node (node (node (lf 286727) (lf 17047027752) (lf 286727) (lf 286727)) (lf 99517413531813) (lf 9445602264933595545776) (lf 9372022478413690945710)) (node (node (lf 647199) (lf 14362869824) (lf 647199) (lf 647199)) (lf 130304812916909) (lf 15906480325) (lf 1153061709118423230)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 169328817643556) (lf 68725718556701) (lf 3408193)) (node (lf 6375596055) (lf 68723839311925) (lf 131407143297191) (lf 1753223))) (node (node (node (lf 10000343173) (lf 16912842876) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 125907840344261) (lf 2007267)) (node (node (lf 14026940557) (lf 1884355) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 123709085556881) (lf 1157564758318907584)) (node (lf 119309428007061) (lf 9002857884217955877012) (lf 140202833862875) (lf 3391829)) (node (lf 53330676293663) (lf 139101174472877) (lf 1925227) (lf 12215058456))) (node (node (node (lf 1122313) (lf 17047126068) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 114912455614661) (lf 16980599003)) (node (node (lf 14161240211) (lf 1753167) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 122610110881991) (lf 3162383)) (node (lf 837756402579759250) (lf 106115288719529) (lf 123710025212113) (lf 3449251)) (node (lf 123705863938201) (lf 106115691372719) (lf 132507057873125) (lf 98966515908636))) (node (node (node (lf 6198790635083801870468) (lf 105565599039546) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082649251) (lf 1794253) (lf 9445872513900345131228)) (node (node (lf 86321931657349) (lf 16107044948) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320616) (lf 16846135515) (lf 3490077)) (node (lf 121506840682645) (lf 105015911211163) (lf 15772475619) (lf 1409159)) (node (lf 15235063971) (lf 1581121) (lf 9298240007368016167116) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 12886310976) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 9445602263833815416992) (lf 7583965233)) (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (lf 130304812884109) (lf 663631) (lf 141304359002337)) (node (node (lf 7896026202252887867526) (lf 2080998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387141674136010772) (lf 139103322218701) (lf 3547567)) (node (lf 12819112095) (lf 106115557187757) (lf 130857387475110) (lf 15301927012))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 1026932878649893058) (lf 2056403)) (node (node (lf 11879587985) (lf 2080963) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 132505178546321) (lf 3195139)) (node (lf 7969822190145161576596) (lf 105015642841255) (lf 140202699612375) (lf 3162463)) (node (lf 35736342700049) (lf 139100905971869) (lf 15906726115) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 1597622) (lf 40134926082057) (lf 40134926082057)) (lf 792726454291169416) (lf 972891882211819716) (lf 17114816699)) (node (node (lf 46730922074131) (lf 15302516836) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 999917878962176150) (lf 3391763)) (node (lf 1286173) (lf 106115288703129) (lf 123709890961569) (lf 3391869)) (node (lf 106113677861009) (lf 140200686117023) (lf 130307900350637) (lf 13087506460))) (node (node (node (lf 86321394720901) (lf 12482936890) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 1925315) (lf 9335178535360133824700)) (node (node (lf 702645114753925252) (lf 15302574180) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855301943827363070096) (lf 14967070875) (lf 3260721)) (node (lf 121508719730837) (lf 9224227824150620029082) (lf 1876069) (lf 1491079)) (node (lf 15235113123) (lf 11806208975238779502624) (lf 9298240007367613317292) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 1409103) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 1630403) (lf 141303419347153)) (node (node (lf 1695903) (lf 13423370312) (lf 1695903) (lf 1695903)) (lf 8707709976289488486540) (lf 1695943) (lf 141304358772929)) (node (lf 18143619768329) (lf 134702591025301) (lf 1135030266232520908) (lf 3342661)) (node (lf 14966579355) (lf 139100906021045) (lf 7584129065) (lf 16107233392))) (node (node (node (lf 7231862348606289805445) (lf 13893009460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 127008023060679) (lf 1728691)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 14430134419) (lf 3318163)) (node (lf 1269787) (lf 855785096552530086) (lf 9371954918371161129118) (lf 3490145)) (node (lf 88521357631641) (lf 1564735) (lf 16846250155) (lf 123155503644696))) (node (node (node (lf 110510650499205) (lf 1491028) (lf 110510650499205) (lf 110510650499205)) (lf 1400875) (lf 972891882211803272) (lf 208915598770268)) (node (node (lf 29138736029701) (lf 16107823216) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 123709622509769) (lf 3375385)) (node (lf 88521223397525) (lf 833265998702641304) (lf 8302034753247350751392) (lf 3539325)) (node (lf 8265006124671624773784) (lf 140200551866543) (lf 132507057823917) (lf 14362574876))) (node (node (node (lf 112711552868493) (lf 15436562490) (lf 112711552868493) (lf 112711552868493)) (lf 130304007577771) (lf 6241755205) (lf 141304358887615)) (node (node (lf 17044108140563) (lf 2080982) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 53332555817045) (lf 3506485)) (node (lf 8117414157133615939732) (lf 1548349) (lf 1099008066820260036) (lf 1105987)) (node (lf 29139809902597) (lf 141300197744817) (lf 140203907735783) (lf 13892911144)))) (node (node (node (node (lf 2483101701) (lf 15033794656) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 55531042054213) (lf 9445818464107209818288)) (node (node (lf 3288473609) (lf 1753283) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 123709085556937) (lf 141303419248833)) (node (lf 1261025489527668744) (lf 6936804533563976614036) (lf 1135030266232406172) (lf 3260747)) (node (lf 8191210140627843104918) (lf 106115557138605) (lf 925769) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 125356405981236) (lf 1122439) (lf 1122439)) (lf 3288670217) (lf 1646665) (lf 16443547829)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 186923151433748) (lf 3514795)) (node (lf 120407194837147) (lf 855784546461073558) (lf 1585320401457348640) (lf 3244397)) (node (lf 123705863954585) (lf 106115691405495) (lf 68726792478821) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 1884342) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 876623) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 1753172) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 123159866687688) (lf 3522841)) (node (lf 121506572230805) (lf 33539064422427) (lf 9445746396616225063072) (lf 10470088732)) (node (lf 1306066984232058915) (lf 7084410014100092207262) (lf 139104127590605) (lf 131951865233436))) (node (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 130304812884139) (lf 14832771277) (lf 140204578693311)) (node (node (lf 118207768879251) (lf 138553498501216) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 68725987057749) (lf 3277119)) (node (lf 1302559) (lf 33539064504349) (lf 9003074083391570215076) (lf 1105999)) (node (lf 125905424130211) (lf 141300197695665) (lf 131407411994799) (lf 125355600674856))))))
set_option maxRecDepth 524288 in
private def p2366294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76e32188af11ba27b453e81db0c8622bc46e88f713da18b43128a3f100e166c5404a3f8c5a243c51f8864951318b43128578950704dc0d0817883b7190c4878643108e076c54146bf83e60c2a0edc643118221940ed86bf11252a1e03e817c8d7f190c47b88af11ba27b4324887d0f3a18c431686250b32168c48488070bbe15e42bb822903fe08440f9841d003a28bc08386f706761afc1a5872b0f82247606d84c083b7190c46088af0c8a237448e86250752076c542c59f1225076e34d81da9507190c42387e30c86243c47b80dd0c9221f41bf88af11ba27b4316862506121bdc35f872b097e1304280841d12022a0c2ef85769507242451285931182244c25084d7086e113a540c90914ff109c2bb4a7d8bca20a253dc429005a123238fc221066d1ad623086b50e3d29e603e829a94ef0ab40f4826e94eb064c0a64a738e721b72538c42b0af924ce49986da94df0e6c132829894db084412885790afa121c015843092a306fc4a84a6b820a0cec0978133004e2572534c1050675299e2b089868653024416b83e508190c7e18f862b065129961b6836b0ca6064c0a44a6383b619a424289ec92d306cc4b4865894c30be41df836e94bf12242d8847294bb073c16e83530819296e1c682f30641296604583bd0d961d0c37f4a578422094252ac0af0131294e10b8203003929461d1866a949f17dc49285890d0614a421c4a4d8a56292e08184ce949317dc3108a35079e14b43444a478b921862522c525148712d42664a418202026251dc1a107d90b3616680988fa31f4451d87de8fa3164c2d0859f0fb61f0c3ee87d10ac21f5c3e48a3f886e28f6114858c947728ec3e887e30fba1f5c3e485f7086e16242c7856104521f6c2cd87c29477168c2cc87c30fb61f742b087e30f9228e62fb82290b1528de3168684936b190c4da4a3585c60b3c04c4a33895e026238cc0af05560262356c6ad0e321182518c105136128be1bc8306945b0dbc277868a94571d1c3a94a298c2219dc30249eb8b5a181415b82b106d9076e336866b0b9217644f541d783ae023c0ed4a27882a106c2bf4a258b322422511c62b0c4a01cc50c4a21838a071c4444a1f8ea619c63a387288cdb19b4312867093f713744fd4a1d8d321b5250dc52b013128665078099142f04f41e9836e941f09745074a0184ba28024d5c34d135525ae348896a942b10dc26a4a138aca15e2508c39306dd283e1e8836c941b14b434346e78d7e1b9a505c28102f11aee1f987070d761c9c2604a0987ae0f6404c4a078c92193c3504a058d1e280e294868692bb0bec4ae49f5827a05744fa8098940304f404c49ff8c5e133a4fec26106e527ee0e3812c93f3051423949f78c92193c48a49f5858a0a424d1c3c1134527ce0c589d386de0dcc0c789d293e30b1404c49ef87aa0ce24f6c64513d7191c23949e9875219aa4f3c4ab09ba157a4f2c3791019278e1e683cf0131278627f854293bf0efc19c49dd844a02624edc95509811efe1c387be93b30e1c41349d7841609524eac30105fe00724e9c2af013127462b08576939f0eb41008326939b08544e5c5e10af1272640084370ff526ce31e820113651b8e3a886e2938f174c2bc49c585aa176c31149c3840e0b5412a49c187ba0ce24dfc487090a199a4dec7bb086e1ed24ddc22904a126e631e89b3875a0c82379c9b30de526de3218666936b17dc34249b38d761c1c1f943758c9e0dd24d8c43709a126be110801c935b161c34549ab85a2081c12a49a984420bec19d49a787961a124d2c415082e114a4d1c3c301312686112899f878e0cf24cec01d04420bec19a499b8e721d524ccc2a9132f063c04c49958596089412946e98d821ba24c9c2cb0131264612a825303c2087a48bc351122d263e0fe8320931b0bd419046d58bb619a235bc6b70da9262e22a845308fa10d24c4c5d705b212ac34f8622930f10dc2c6498585ee038c191496592ca1c9a4c1c2d1040e0d34125498193020b4416a888e9303203c16f882492ff18ec2f0866892fb24a4383497b884e15fa4bcc2071041227644e801c92ef1e14462809892eb21a43b8801c92e718f4474497186a2083c12846d18e921b424b7c19702911c6e04584610d921d2c38d496d866e0cec0cc810c92d7190c334496992760fca4b3c53f0e161cde39c87368e9f14fc3a789658ea21cca4b1c501035a14fa4b0c5610b15257e0c980c10215257617e801c92b71444285847292b31b0437c49578de61d4436c46bd8cb61d4c35e86f50e520c1c2b984bc92ab250c37b49538a0e196a4a8c1d101311b0e04580510d8e1d24361494f827a0dba366c07305351ae604586b90d99253603980b4929707040ea80989293175c10a8578928f175c2bc4945925a1d4a4a1c6bf0e55250614d829703c609ba49fc1b307da24f632d893b8e0e24e63a8874e926f12c42ad4935869a101a2b6c1e70ad924ce3a387088d67002404586af0e961b22358c0090d661ac2386c6c10e1924c63a88726925f11c428e492d8d7a1bd2495c4b105c21882494c7510de51bb604582c30d8e1d24376492787320d9c14b49258c96193423941bb839606ec04c4923874a073420549218b3622ec11487f2923f08a4129446f88de007248ec50d0a2a11ca48dc9030b26242a48cc85d0b26218248bc3210646038c07581fd0039) (q (ReplayFast.packedGroup 6 0xb5c0308073016a11fc28b84e509c6216442f84db1641043e58d810f101628ac01f86550652253408785ff101628ac32a851b074a0b6418281c900c60d5c598840e9457043c32a83290a3628ac57e8b1a96631a544324b2b8b760a6a58dc85910ca217c34a8437146f17dc51b8ad28cbf146c1d283290cbe056c0dc809904ba0dc61b8863106d52c3e14d85bb0cad2bf63b7894c94570b640e48302929b278c43245ff9016043c515803f00c2253432a81d30226146c16c83a50bfd28ae405810f0ede195428d81d305b20c0c1d28113129a17fe20586950bfd197e57c851b0a96197c4c4c4890a2d253608986550652278c2ff479f94562ae232fc32915f2146c2a58517091605cc303ca01052d152e274843d02e601e44ea443d89ce13a41b7432988c611ac28b4303895e2532087c69f0956152c5988afd021e0c0c16c869f09ea19541828357065210f430381cd0f3e197c572479f86ee0e2c1c084070ebe268c3e5460785b21a7c206840f0aba06741d2838f09c60f9428e82b70a9f177430f443d89ea153c2078377074a2b9406e87e28653023c0ea8329071e103a181c655022617fa147c0b5091601cc28e410f860a195434f8afd05b212ac4c486230c4219042e5828f021e00fc032830301ba036c3d6895b0f3d0c0e255869f0c4213d41818b0f1636139c27484e30aba252c15b82b115ca0ddc1c5838106e22caa181c4f50a9e2b941bb838b0702102c4d18b2a821f195434f84ab05b20c1457e86230c42262432085cb051e10f4006800b001e00441048b1b049e095427284e709d2138c15a83530c0e252c04c85850aba18e426b8303021e268c0cf443d8956188c2448655060a190459984d709ba10d42288417087a256c32fc0dd01b61e7a21ac415086910f631185bb0c4213d420b8045163610f427284e70b06161c31c824f13aa07cc572865f07022caa599cb0f086a115a147c489011a024404781d500c6181c05a8073051e0a34038851d0816093c23684e509ce0f942c289d50c712cc6414854b8a96202a597c38f165b0f142054b2b90d2256c3e54b298bee18822a5c69f15fa213c3b7854b1602216257ec2d915f92c9e2fa85cb0c3d2c0626b8b008a97152c0ea894b13c617ec3444b2586a6103a591c9e301320b1c20549ff8a52135c4ff8686964310dc2664af78ca211ca535c07902c227541b9457b841615842bd4a1b867218ac4ae8af7005615f24eec339066e04044ee45ff921e2374457879d0f8223dc43281d309b62a9c21b81050bfe0d2453584d300c208bc50d4b1f81fa04aa58ec225066d2c6e3108623091216b423941d3838a074c28d43c387220f0a581c59f11752a9e26d84371636145c27284e3099917fe26e8437148a2c6c22a8aa708e6151c25685ff1606134a58dc48508fe113a58cc3c9078e0262580c6970a52157423f84ad124a2c0258bc043008a163a58ac5f70d2e15842c58ad30086105c24b8a49094a293a589c7f112b61f0a588c8bb0b462002587c415082e113a586c7631617168c3be499385ba264a4d7c34b00be01644ae8b0906720cdc07e89ae96130f6c1ee8098960f12b42ae4b0586961dcc43f8887111a08a45354b0382060262580c9e30d0d2bfe02f80b4925f11a44974afd893612543104afb85f20e441b745818b02189c2bd4af988ca11b428b4af7867a010c4ae80e715eb00a40954af388e2145a578c22715df18042c54ae395c60c1a28fc5fb0c35146e28f84670a35295e02e8a5695db08a45334aeb8082011426a4ae98ac22b4a573c77101312b961848ae38dea28ac32d4ae18b6a09b256fc63b042215e256ec1fb04c20a4256dc26103e12b661708ad780c6094a51ec62714792b5603981c302f91aae3a486ab00111c563a287148cbf0e2c06e865f128a0c32569c5f70b112b462b4863893430d1c4d04acf89a2134c25a8536959b0c24565c955097d2b26281865a958f0d3418f4ac5870e224a390c0d312ad118639084609587036c4ab4ac185e60e4c1934abf823a24cc1f94957823e255c1844abd86f20c224cbc33b06720acc4cb4abb8ca2298255cc3810cb52a662dd8a98956f0eac4144ab587420c7a559c0db023d1b7611289a101ea046436e87390dee1afc1264ab181ce2abe070801c955b0e541904aab80ca114a554c4ff097d2a9e21b8a450b12159c2394a9b8c7e2a6a552c38106112a8e27f89008cbb197450fca1f097d25b6110896c87870f0c09e836a95430b5c1638098953f0e7c190499b93361b7236dc7470db52a7651288c0952b190c36fc1db11d51b0636086de8d931b240454a89817e05324f6c5931211076e32181db100e2a5446088af11ba27b431686250b3624242ef8a7e94f71274330c08b0e461d2436341db8c8622bc46e89ed03b629ec330890894f7177c1078a88938b179453c46618c86164c48986611051245e11483368cc3190c54a88c1115e23744f684a10bb2076c3ce86490c8a18c431283ad040e271416a8917064e198453c82930c3a29ec15880ef002e09ba54dc20f069a0c8254ac643115e23744f68a951212177c0ed862d0c4a168c403820f0af12a6614d8828952f08541934a958c8615bc5124a93840e20a2548c10706751c7638e8460951f06a41f64a8d875a20a2545c10509a12a060d9811894eb030453a4a7d820a0ce251fc04f023d) (ReplayFast.packedGroup 6 0x2c622dbc349081e153409a812f007e04144648b18861b0efc1e5887c82e3059c441887f12b605c428885b7061a223a0b8c17115c60b6c57cc2d315db223c2d087ec95c71dcc441810f15632c244494a6b960a1364443430d91261a4c186417182e216dc447479f85f21ca61cc828e8b6f043c2c3c5931116167c2d0888d110e220457687ec89bf0be4147c65104bf09941b64171851e059c441887f12b6043c27a85cb04be0ddc1cc817110ce2ae43ab870f0df20c1c0f982950b6a16dc44983c38d261a1212fc88310fe256c2e5877309ea29ac12f88670f3e1bd2186c9250bea1a1212fc88310fe256c2e5877314d6219c1c08aa5060e036c0f987ab05360a4c0e3807302c2097c2da80990202067c2a485470c3d0a3e0b3888310fe256c08784f5076e0c34447828f06ee0e640b8886715721d343ab87590e1e1bec37c8361060e095c0f983c305290a3e186888f076e220c43f895b051e0f0e2e783298b26222a186c88310fe256c3b9816911250a3e3b9888310fe13d4535886707022ae43a687570eb21c3c37d86f906c20c1c12b81f3052505a6349830d1611059e0878729051e059c16881690b421d8a0b4c2d7058e0b4432a832915f213d404c8b1902d206e430483a50caa2cc420486a115c6040419e83390c6218dc17d895d046601e4073812b025e05cc02d819709be1a2c2c384d482d30b1c16b86550652026458c83a515f20be45918a19078610f4316862514be09c428b84850afe27b20b3c28f0e52043c27a81670082010c0b48b310f3a0f2c19e41698086010417c83bf067d059e14786090e520e9432a832915f2043c27a816715622cc4202840703a605a40e481b90d4202645718225066e18c44ae820905360a4452f82b109c61a2a598c34706922b8e50d80db15ca0e042d087ea943716843d0428f8e5219541948af9021e13d41478b3d166e0b6416882c705ae21e4401809916320e040dc8b3115ca2b8c1a48101019607e4485812b120a158450d4b3d808601143cb879d0f262cee2fb858e966f043c394828f074a2ac432a832915f213d459b81d3039206e459a809916621a542fd8685124a2ce623f84890c3d2cde205840506922cd434a8b3190f22cc43de4b3590fa2cce3e08b3187022cb606d8ae495630e9432a832915f213d41e58b19039201cc43e838115ca2b8c06581f302e60a6c14884e914bd0a3e1d284f50caa0be41df843d0a2e1224147804100861e5c19a82d9069229e43ad81f30cbf036c565428f8caa0e941df82f9087a145c2458489090a0ca427a816705b20b4416382d71006026450c81b9027a0f0c316862502e609c4065857f159607e448241678caa0e941df82f9087a145c24484f5060a29e40f98167080a0d1c14780cb15950a3e0b383a50a2e122c244829714f2078c23f8af90cbe2ac4147821c95972b2c18547298e522cb443384f50702195457280db0b3e221c44687ab154e2202596c655021e1dcc5918892964f098400e4b2387320be41948af90c9e0f541b6836f143210f41308a5f02b6057c0b081410a2e0074242847f051e09c4557c0ab006d0a3e147829a8e53224c44787730caa043c27a8aaf10ce1af655c87530e8e1ca41c08ae303e61af425e888b16371074580c5d70b012abe1948af905f20e6432783d514320db41b7843d05b601cc1308a5f02b6050428b829b003a11fc147c029051d043e087880a949f0b8c258861e859f0e441678b2c945707ac31c474387160e043e5457382920dba186c4b1164d043e3a184f5060a043c425876f10aa1e9c06d8ae506ee0e2c1c087c910922bf4557410f8e86043c27a884b10a228ac424838115721d5c3a9870f0e8e1be43948a4f0f92037418684c303e615cc20e859f16022172527c855109e14444ad885110aa1dbc42788650b3e217c34b88610ace293a515c65503a613d451589e10f9128ae1c788550ede213c557838f14552abe42a884f12b61dbc53585cb0b9e2462515c2c705ae268c515460b878a1a5c1c7860b164529ae4ad82650ca20a5c1cc8a6a8e871d0c40542cf8c9e0f141c882cf0d2a28d409e837106de0bfc570868482cf07240b3865e8e87217c42d810f10a2219442584f50caa2abc55484bd01b6107420f87a710ba1d0c424838115c607cc2cf8b018b02175c4304aaf8e561ce43aa85a30cae167c3f485bb10c22604493c6950bee186a3a1c76f0a360ca457c81d30e86168c3f4474386a60e941688405081e0f144d186a100e6017c57f8add0c2e09544938209155e05ca377c7430ddd2ac60b9829b0282294a087c84b021e13d455889e1039a1f2257ec2d7058e0e940e68099134604f41b8826504ea256c0b98019002203c2558c85910ca213c3b78855160127861c5872781ba2b92305c6970c9e28322a5c499092a1572272cab90eae1c3c37c87d101ba2a92235c43709a5118e231846b0a39043e425810f09ca202c32a8af90a3613d41d2886510c21dbc42d87a701b62b9425f83810e4e1cac42487510e720f1439987550dee195c18585a11232182c2dd81f30fd216044f082d1090a068414d851702da152a272c80b1096043c27282d10bfd28ae04c813d06e2098413a8ab102e51396425865503a6043c272851b074a10141a985fe8d971d0c36545ff90c216843f444e589ca1dbc32a83291299139632a851b03a6))) (q (ReplayFast.packedGroup 6 0x2a450c416781f61eac37c87cd02d2212c3b9888302ce219c2a2888903962ac20b4c0fb0f56036c4258773110621fc08783050df21f340b4827b10ce0e0455286f50dee1d1c39c8887111a1d4c3958659123a16ec20e8571111616042bd85610aee294c1ad862b06d7041c19c427b85f20e643cf83350b0e01f413d8473028a0daa19ac3fb07fe0cd237cc0db04af0e2c2838ae482d30edc07d87ab01b6212c3b9888310fe043c18286f910ce0e042a28aa511121bc437a86f70eb21d1c39c88930df61d4c395816916120d8432c891d111e01cc12b85bb0ae2168414a888b04161fb237cc3d107a60e6404c816180e605842c3c17d02f200c40a080f082d305a458440fb81f6219c2c384e58a8a28843e6850709c9161e07d88670a8a222442585870dbb224c443888d020a136429484cf09a618dc31786bd935a0cfa2c3c0fb10ce1514444884b0b0e223c2d08a6b0fd9161e07d88670a8a22244258773110621fc0878ab102d3024404784b107c205a434989370a4e1a042a784728a8b212c27f86bd0b0e223a07dc0fb1096182c17c877311060e640e18303943205c6327889281f7182c1cc830310961dcc441887f021e19540b8888902ce1e7c07d83ff02f205f409e81450a3611cc32784810d4615120b3c167109505c61cc8303111e212c3b9888310fe043c27f86dd01f60ffc0bc814502e20ca236ec39907a20f4c04c807315aa058406581f315950c0e4258773110621fc08783030c171f34201c38b0a0e1c9a181c39906060f441e9809900e6100c0bc85dd0b9627e2303c5290956135c2aa457f816612322a4c14507321dcc441887f04ee05c444581f90fda0b4c4fa43ff873201f41ff433587320cd40be8179052205140a085b101e211cc013848101690fee1cc829314f20a6c130826500f2007423989d50282194c1b74275873201f413a807907f515162af855b09b214e228ec2db05920262181c30301f5146e1cc80e101ce00744ea846384c20db207dc39901f6100c231807d00f209ec1fd44638732181c0bc4403873201cc56a829701c2039c59343ff80f20a041fdc9d506e20db40a28af6866b0e640bc8a0105210c0e1cc85dd0b9611cc0a28a0b06e103ee1cc829b00e603ea122c65106d903ee1cc829b052629e403c825d04c209944ea8099003a11cc09e80e101f612e406441d380c20c0a0cfc41d097905c62f185cf08e505be256855682c7299c4404161873205e41b38290821f043c0b0880f02c605c43e2416382c60cd40b1819f07f613d41fe816f0f46036c5728381101a0be421e88190ece074c3f282df05ba0b2c5038099027a2bea0b7c8130ece20641fe819f02c6100c1ff82450fca05bc231424585ba0b2c122809901c2039c080899c833f058c27a83fd10321d9c0cf87a301b62b941bb8381101a0be421e851b0fca0cd40e9451b868e10140d081c903721b7404c419f82c6067c19ac6971051067e0b18655069220643b38813066a1f940b786a1135e247c411416f8d2a20a20b1c4f507fa20640b187a301b605bc0cf8ae50a360e043f2834705ba0b2c20481b90619146e0cf84f507fa058c3d180db02de20643b3881315ca0e0440682f9087a074c4ad8abb027a146a0e9c4f50f46197c0fc882103e6195428b8485091216020cfc4f507fa058c3d180db02de20644098655080e102c1a381cd02b61f94572865f070207cc0fc880d10420be45308371087a18b43128a5f0a2e12142bf416f89ea0ddc572416387fa19540e98349081a10240b1816f10261d9c40c865503a609143f28349066a067c28dca3508c71684412419f820204bc2a2819e866b19542d1881510462a9c40e424586920b741658099020204ac02c824512ba0cd21fec3cb1051058608784f502c2152437c851d0caa146c16382d70f62118c1ae860b03820ff418648c982120ce2305c6550a36118c28e82d709ea1ec417c88690c162322492c6310d0d1d0e17c833889cf139c27186868917122424582968a3b13d428e86f98e86139439387ca8a3b1be432a84630a3613d41c782f9087a1474244848b052e0974434894b08161a5c464c9e10fc521a60208043067d1dc631883368df313d41e583bf0df11c3e2cf88c08df3139443e45b7943e196a2a4c1610f9a05c627a89e082cf0f544494161821e059c0b883a502c20b6416882c705ae1ec42db85490936126446e86970d11152628884f50a921be434b8b328df31be43cb877101311be655c87570e1e1be455280db14351dc64558925122515260e6834908121a5c2a685490f3a232404c45b782c20b5c3d885b7093621b446e86970c9e1a122dbc16105ae1ec41d288690ef216dc3b8486982c20b1c16b87b1144e0d241ff8511060a026457e886910fa24964928a0c944f0e940e68161058e0b5c3d8830508121a5c2a68549061a024c4648afd10f90c36186809905f201040218334919304040cf815f025d1ec61e5879d11ba2c62186c86d15cd05861d281cd09ea0c3449184050d2e0d1c1a488dd1666142c27a87b101b62b2c0f988c910fa137c0b0877912b505860b081f3029e137c511837112b62c4c14081f9144e228a464c29b052222bc52f47b18f521eb42dbc4df12b50c361db83a5039a13d4186838115721d343ab87590e1e1bec37c8363154a04dc06580db02e601cc2db87b10eb6) (q (ReplayFast.packedGroup 6 0x2d2163c38f058e0b5c3e747f18ffe170440147cf9346026409e83708f5b0bfc1b94785918a098413280110f0300643af421d852e0a442e585d70036004410e41278d2a049a04bc3991291024e0498096803b1e5c00e477d8f16204a3bcc7990fe11dde3ad87ac8eeb1dbc3e747738ee61dd23acc76b0eb11d7e3c2889c8ea31e1c3a8474b8f261d2a3a4c75f0e911d163c787448e831e743a0473d8ec61cf239dc7670e751cbe3be872e8deb18f437a44738f0211ca389c77f0e251c1601c8704882f011420b44118eee104221cc497087110ee24b843a88e71de4239401b803611ca008c01108e5006600c8472803b22ac00e4813914200723f8c8ad00391eb63d6801c8f9f213c00e477590fe00723acc83100391d4644f801c8e97229c00e47498f9e00723a2c8a300391d06457801c8e7b1fc400e473b90260072397c89700391c4e44c801c8e0b1dd400e446d88da007220bc41700391046208801c8833106400e446588ca007220ac4150039106e20d801c8e071c1438146e18e0a1b82362c7050d891bae3a2873a80131d2c00446cf8e961c4a045c74901151b1e3a487408b571d2439740bb8ea202ea167c7590e7a16aa0efc6eb03bd02ee36780ba81171b1c0454127824e0b3a4afc34b13b925760088a6c92b71a5c524494985f228624a0c41514c524861cc8a228e8f126c4f547398ca628b204bc09713e51cae4d2898a8d8700ec361412785b2049a393c3bf15f51c663fb8b128df7174453746f985f2283a37ac2f5139d1b761a389948be301944b84493892617c2365c59912411276247849c884b104c21245238922148a028c03b00a103e601e80f88d5f18fc4a441d387aa074a30bc49b0e31182e17a89b288631054218406b807e01aa033c03f00cd01a601f806889671254259410d80820432085c0410215044602081108467010c11946038936180a118c043046108d602182348a6f126429b44bb883212ea217c415085d10ce20a84328c0b126c302456d883615b229ac4990a6910e620b84388877105c21d406d807e01b22ffc2b115c1161e020895e8aff12b404c454987961a54206454590a213262cf886081f7100c07d87d0850b10dc2c4427b886e2aaa0b0c6cb0115049e34a8b2e81f703ec0b081270936126424b88dd07961a2c469862d0b11074e327868a824f058407d83a5060a043c09381d3050a10141a3827b08161a5c26488070a3716844894285874a0f1c1e48b1900e605e40be80bf01e20534007803108e20a12264c3a50d3e102c1e48b1900e624dc0bc817d09de2a2213dc1d302c2049c07d83a504f60f2c20584050d2a0d1c28d83810992036c56684ff0ffa14e62d088fc89931edc26487bc8a3721cc43c84c989fe2cc213dcaa31669074e0b0812701f60e940878305077e09ec17c8019002203c40be80731432193c457416190aa049c07d83a5021e074c0b087a71092036c1c08aa510ca1bc434b875908161bec1db89e306c601cc09b817880131abc004416183a6049c07d83a5021e0c140b084c90815074e09380fb021e074c3d3885b1092139606d833589fe0e04566428584de0a4213bc0550495074e1828161060a213c3d3885b066a036c1424161874a05844d1412781f60e940938855069210141e588dc824f03ec1d2810f0caa049c1a4840f080a0f2c1df83c707922c640398ad502f20384073814d08ce11c42368941003a28a40e9869f0bce294c2b2829103d2162c48741d381f6049c1d28349080a2c6403983c7077e043c0bc83c915aa03840a684711282032c1e5840f0caa1a8430b81d315fe09dc1c08aa315c9132634b886487cb166c2d08904824f03ec1d28127080a0d4c20588650d2a17fa181c5210d150a160f98166824f03ec0878127129909de3f582758b4621aa093c275074a0244047807315aa0f940bc80cb01c20534277827710b61a5c20781270ab10a0e3ac86fa84ef13fc5728381109109d61e2886482d3164c3ff416789fe2b2a07dc60b02ce03ec425877311060c140b4827510ce151444481bb05920b145764275836e02bc17c84c9031a265c19f824306b506de057899882d303ec0b380af10961dcc44184e5036e219c04c82f907a20a9c19b8123067d059e305816910ce0e040b380fb10961dcc43f810f0a8a222436e87ab01b60c2437a86f70e8e1ce43a9872b0cb213042dd841d0ae2222c2c082850506294c0bc80bf02f905c634989e682d321fc42581670f3e220c08783990ee603ec13a8179028a11cc09e851d028205f417c8655060a05a4078803302e2222426480b3091a09dc1b6864f0d460c0a264c2f901320b1415383ff86b60cda181c2d301660d6c2ad855f0a72132419c4171821e0e6443f88830ee6059c07d827502fa0c140bc814102d203c401985870f56212c3cf814508e60be427f81710cbe28642a4857e82d3220c3b980fb021e0e6443f816704ea05f40b8851a82cf03ec42587731106224c1ee8b090a3a2be207dc16901f61eac425877311061be43e681670606219c2a288890376224c443888d0a5208bc300868b07f718b42c5430381f61eac37c87cd02d2212c3b9888305f20e641fd84ff1112072c18143fb909603ec3d586f90f9a059c3cf839905f205a43b9888310fe197c0f983fb07fe0a4413088930c9e0dbc0a2814102ae11cc00e8487006e) (ReplayFast.packedGroup 6 0x15842bc413f902e1d94408871a8007000c3f587f90f4220145518afd0fce04fc40181b10fee1d8c544837912521c1c40381db0ff61fa440085f70d0a23641db87250ff904fe00187eb0f421fe44028aa315fa164c3ff88010c760a2c3f687a10ff2201c0ed813f0cd61bdc1d489430f8628343fd87e90ffa2bfe1e58a028517158431d87eb0fce2a2437b8943123a076c20e866b0cce15f414587e495fb2b84401863d100e076c33385d90b9229bc40085f70d0614bc3fd4ae18b261ffc400856115c21f9257cc4d70ab12a8e4028aa30fda1a444034ae18c762732551c80515461a344034aa3900a200c2c987ff100218ec2b08aa30fce2a2437b8943123a107457085769547201440185930ffe076c551863b0cde2b862f087e4955712d431c41b18fda27e43f2413f8fee1fe43d08763100e076c52887e713c20ddc1bf866d0fca1f0c2f285d1027e06c2528c63d14a12a8e1d687e48007000c2cd85a30b42241c45f890d1222158448a8ad3086e23d2514c6cd1631283e1e58341081127ce294855a91b314a449b8b090d111e6e31f89068f031f841d588268c8f236400d801100321de2001c0030f02166c2d185a111c622cc47288e70c761c2c2e985610c8a191c53f86aa8f031684473868d11d51c960d983ec8d5723143c0400380061aaa385c63b0ba6199a37ac4a50ab51b5e4f986cf8bb6179435646c78ba6177c356c8d70036004400c801c8d5716842cd85a30d56189c31d8905121222e44818ad3086e23ba355c59b03b616ae33384f789ee02162ed80848a8312ac2ad44f7904a174c4104493941e1c1a211c5e5101510861d888088363103c20583cb06ad000e00181b086bf0bc41a08320859f0394076897484b3012c0d7811e836321f434685a110f1000e00181b084730dec0d683ec83bf080453c801a83631f0434680498b421ef2001ca290092000a0d2c03d00760472024c0d5019618f40ed8049036219bc0d8863d03be1a443f18829034a05f20efc7cd0176203c146817c83630e8c1d787cc834b18f437a828d00f21d0417b8326830f0bc41a083228093076c06a80cb0b42166c1f3863d009202ec31e80490cde061c555868d1049061e10a828d02fa1f6a05dc327063e0bc41ac40039452000c0c381db0c7a06c436c89310b36168450687d1075e02ea001c003030f168407bc08312261a6448040838d1e1a3447e4049875a0ebc3e2400383b618f4001872d0e1a1b042cd85a1159606cc08f823f01ee0fca001c421157a13dc2608a0d08ee000c57081a50842076c31e83bb0b42020c0248423023e29cc38583ed01ef0ddc05dc66f15561a3441280858bc22412041c1a507761684042808303b618f42d187d10b360ebc212866f0e221b3c2dd86c70d5a1c94249849d01ee1b5c36c8a730db60b3c385873504b20fb42a086ab06be061c05d40f7834a020c540811f154603dc11e82390a821aac39b825903bd108646d868d0b422352001c477098213dc57081b30b4216ac00180490842047c53986db0e161cd457c45ab8f361a343ca40038366000c53986db0e161cd42d18af8800706cc51f811f0b3608fc001842507721c4436783f10b561c943858523093a1cdc2a04af995f2022c0b087230e621274291854095f7106420d863895f30aec1dc83f095ef123c248854088ef12fc23b84c095c723e410a881e957b104c2604a299452036c5714a2995c22b8c55e8a290dee012c0d78a73023d2b8e423868d0b42210a514c379157a2b3437b89290b36168c2d08a7312861c1c260847715c62b9c514800315db068c1dd83ec9453232c34c88d4800728a404581610e221b4c2128003009203e408d4ae785760ee41f54ae386f206cc561823f144d2b862d08acb9562224c346888e95631a4434d8912955720a44848aa78bc218ec3374aa38346061c08c4a8981b62af2537c7f714dd29c6109831e94df004400d80190e7929b61d389e685130ea43e1413f85122a840be8179017e04fc00880f094d702fc07844f789ee12fa531c4d70999025604a808f05d9297e15b860494a725f4183478180221e02524c3af0cd5279e207840907922a82441c88313cd28b64be83ea945300f401d811a944f2af41bc86f2944725f41f649eb92aa283241bc83713d5288607a811a943706cc0d487d89433215400d801100321dd2507c931141b035428084be94170acc1194a07843229c2500c5890b1a0ad43024995802226524fcc3a713eb176c33641b1809606c408f49f3903220942ec89a5802226924f5c01b003200443ac49e780360064008877293c3036c18449d589a6134433a89d493bb0bd4100832093ab18cc2c449cf81da05f24d9c2f701ca0c8a4d7c4d3099e011425a84b7003610624d6c17d02f203940a649a58032006c39d499d886e16244ccc6330999265600d801912e91e0600d878092e325c43e2498b8afa15e4243843092e30dec40649498bfa1622457c8f90b361ff2456c39900e60a42455c3990d99229e2fe85670b71104620887130d651d0e1df838f0692101455081010e85228e130824500350a3e180828f0031228632984f286eb0be41ea8374913f15642ab84ab0d45227618082ff08d9226603084af01690a06140827d006d225e0a286530e4d21fe487822d0e810f4e09e83d306e1213e17c83d51063193c1b6481380aa)))) (q (q (ReplayFast.packedGroup 6 0x7c08f86d9125224c418580251239007e00f802113cd290651f877908c70bfc2314a3f860205041b74a1f83d209b2166c2e10599283e10382f307260c824f9c03101dd277e17c89de93cf276c18549bd8c6e29322bfc5590abe14b42bf49b186922c6419b8339045e29024adc2f1068a0cea4a2c2fb05fa10522a7c2db0952153a39ac6db0e6924fe2e081f90cb223664a28306919b0ad411846e1842a2c022d4c5650d5d04ee1b083630b5204ec37084608ecf03540d48a3e8e2b1f1c1d288088d4b1f144d9873a8d471f740768b588a831f24261c0ed0ee912e608384b7136112661d580e5064d123e27f84c30cad0b9634b89f2854713fc49f40678b36168c2d0806710ea21ac43b887910fa1584569843710e1067e25c82f70c71019e2d085a30b36000c033819f11c622cc47288e70ac20a8c475419f833e16843de85a30f5e1eec2cd87b90ac226f456987c0833f16842d1859b091e1a940cf82e50d462c8c38a86950956150457c849911e21e1c4ad42e58b3616842d1848f0d4a0b940cf4715962a2c42352c4e5107e20cc4208561108e2bb441d42e585ca1a8e3c7890085cb2cbc591873f05ca175c3b385610bee2b4c58b8619092e12ac46c88b4891f210c48288bd1216036c1c08561154a2b9448986f7125a13fc4a1875311fa24744798659083a135c21b85290b76133423cc6290aed019e2d0859b00ce11e2151cad3086e237a033c5a10b360a8c0338003091e0e84330c7d10cbb03542838a1f167d123e001859b0b461684033848f0cc21a8c38a865d0cc21954352878f921e21943ce88dd118223dc2b084ab09ae299c21b822d0b121154522844f0be600ac20a842700311c562d085a30b362d6c38a82e58e7e2c8c172876796222be447842e58ac217dc1728ad3162e2cc42ea85c7092e236445a85410a4e006400884168e2b08543578b010ac215942b18b1111f61e4c469842b084e150420a852700311a8e2cd85a30b421984247819f9546067a330c90512161584412863f042a2c142be80d50a0e2cfc20e84c38ea619c4261448f86ee13fc32d87530ce228343e883a1091e222c440888d111e2d3c449448f89fe196c3aa8737091e1d4c33887570d821c34573866080cf16842cd806708f3238c47388e50ac21abc40d40678006019c2d085a30b3611e435187151052283c410873f90b2217c57188508e2b0b64205840f0682217410a86af0bae0a4c2b28563055e09ba351c59b0b4211e434a88290d2a2d3434a890888f311e441288d70f2e279c4304479904a241448585610c7e0854366857d0b76107423c88fd0d2e244a23cc4ff06cb195c3a986710979019e2d0859b00ce0a8e3dc87bb0f7a158435787a280cf000c2cd85a30b422d2c4668067104a1a8c32d874d0eae1d4c3aa82830e1a1b043388737097e032c06a87d102ee04dc1b28363054611e444988db0cc2197223cc59b0b422d2c41284790cb61d3414187530ce212fc06580d50fa205dc09b836306ca0a8c3aa87370eae1b0438685a10b46123c5ab889e8d47168441284ff0d450b962b085f70b16186430d84b1054e0b92351c5a308f2197648088c111ee12ac26b855e8b8b22dc21b88ec88f31d9c40c881f10462074599880a833f233c3c78903115e24244778b3310b9019e00188cd0b36168c2d08b4b0d4619742dd847916b62a8c31f80670cb61d4c48786710ac2067c2bb40678006166c2d085a300ce1a8a23cc4ff0cb61d343a982830ce2283455484bd0fa2032c06c847902ee109409b871506ca1cfc2d485c496b71a8c5978aa28cbb166c2d185a1169619643a6828300ce197406580d50fa205dc09b836506c60a8c41486590ea61d5439b86710eae1b0438685a10b46227c597848f16af1984440888d169f2b8c4434aed886e2b4a330cb1315da06cc5a781a50cc1227e2cd882080cf195428384ff0fa22a8c59786a5121e230447b84ab09ae10dc44f8a45089e115429589ad0856028c0334b2f8d262c8e47688b711f62b8e21b8ae88d4719543cb88d70d521a8c48288bd12162cf44798861045e14a426b84370aae134c2568b2e919b166c2d185a11696233459f865b0cb213fc2dd86cd15c62c8c5ab89089647085459186af160215842b2803316b31f74072874a96af22e448188af16ab12ac5a9c5f70c312b8e5718aa3169b2d244874ae38d262b8c55146cd920a242c31f86cc919b166c2d185a116961d5c3a987550e1a19c439b8b4d1116233448288cf0f1e1e34481890911de21745898ae715da17dc0458723169e22bc5a8c69311b12d3e0d984ff0a8612f423a849c969b18fc10a8b230196130420e8b010afa15844854b4b86fa222c446888f101e2d2631f85d70d9b08540d842d785ae1b325a3c87514ce21aa5a2c359063d06061dd818107d9279e1a089e6968703b4072875e96831c5c2124b3f8706254a0c0c18106c52cf645e88f314ce242a59bc5f50c961a0a59ac0e501da1c4a599c5f711b12be62948af8966315a4116858a953f18fc10a8a9e945328a42024b2f82120262004c1f500112c9e1be8381105d2c8e31f821501752c4e15e81af07e52c163ef83ab10492bf63ec83ab103d2b8e31f8ae30176284c3924aa3920a23e43498908902f10144648aa090230e841cf87c48e4b1f6407280ed0ef9123e24784910a790a2e17b87748363) (q (ReplayFast.packedGroup 6 0x195c3a9867115512fa65f482d902da0a5c14d81e30eea0384072885710561e9c0f984f50cbd2fa616c816d07ce03b4018882b10ae0a6c2ed810f10c529e63298a51828a0dba122c5b1048925063f488c58b36217238dc69b0c7a2944369c66916fe1ac628685c38b92286227cc1610da603e215dc5dd14f105fe47581f9070e0edc44d88c511861e0c0fb870716e22c4c15c82bb057e239c40d8941125a1d4c2df86590cb616ec2e1850309f21f5438d817f077621bc42b82f90c9e0e64434836f012e28fc1b68145115609843c286b10ebd25060fc83068d6312a403841f7870e25020fac1f703ea1ac2118c58f0b1218b42b489a7170e08c25f3c34906712dee29484d90ab12b6e17f856903f62b6a597c5dd0b96191a450c145114111e6319847894af176c414486d86a6017c0954271812209c22f7c01514ad17a6327864b0c9a21b22bfc4970936163a177c5e908d217ba173c2e701220bba138c04504e1152e2a5857e83bf0eac0ef44118e0a1042165c3470595064e1a381928bdb0d1c2f6426f801e09ba52bc017165d29061cc8a408e7f1cfc43248a385fe228a4cbcbc1132d257652b895c9463136c518496d802a25b2034c34700d106461ee81908c2717745bd427785a609da11ac61304691ace34a86b2938f18ec4e3449985ee126253fc56114fd27e62ea8a7e85af0e9416b487f90fe2192049c08f012526f62e98b80902313644de471590221c52367c5d10d9d1b1e2e686c6914f192c45349a58d3627e24a4c5671291265640c89a490db21b44ca4b978ca22e5a21dc04508752f961cc817d02ee01e40a08740925f2374008892e969709741b64b2d81d608341924a2984ca0dca497c8dd003600643a0427989fe0e1c59642718c0610ec256855d0aaa072c497407180e2003401a802904f209c413e836f016a12340ad8148930f0e9451447cf84522b0a36ec3bf05f20cda13bc20904ed0b2e11484370f9e163416e82cb0db91f3e11489870c6a08a43e745ed8bda2d2c58c46dd8c6a2f8a034c6dd044a0b2c0348029049910e6022843880d3024403486dc97c72c64464809897c32e8c034825097bf0be411283d1066d2f7602a82548bdb101c20482cb16f108d614385ad0bd9009e007802716c200cc12a857d054e158411a496d802e25b25edc41d0af92f6625b810709a92f5e1cc814102f52f5619d8199066d2f4e30d8621090202c42594bd18fb603b45da4bcf8c9e0f543424bcd881e101c1e68b78979712ec31c4bc985fa04325e3c7c9074a202a5e2c50b09e52f0e0fe820d08312f06020804306752efe17b80e506492ef61268ba305d52eee11283db066d2ec6126802904a525b617d896c975f0b4c02a8b4d8412095238fc2fb0e3d2aee114833a818303045d747cf969a0cdc12980631631064e17c83bf07220ce419b822504422ec416882dd01321f3c0c98abb04d90fa60d6850107d12ee60fe820d0e81263e17a898e976f17fc3454bb58e8a03943ed4bb38c920bcc1cb836e97630e445bc8404969b00fc02182528d670f342fd868487d32d3429f436187560c7a14fc1ab0e9d0776031825482eb06d41f4836103ba0a7c359407b81ce01ec0ba4baf832604325d6c5270c9a1a1a5d5c2fb045a0cea5d4c12f004e04ca5d3c4ff0cb52e9617d841681af0de406b4ba3849a02ac1284ba18a061d3a5cfc38b070a2242548c2fd15212e762b0821103fe105c2c64a1185e628424a0c929060d1c2e4a0870b06ee2e6e27a8acc94ab0afc1f54a498c7a29220c5c18b14a92e6621b858e972f19243298646972b0abc15981f097271934555498d8c7e08144c64b9188e6006400d8419082e1d4429484d5099a13640854b8f864e0c941cf8358971b0b64205851f16f116fe2df865897170d4c16e82cb16320264080833c9713140c1c580d315c92e1e30083cd0d0926ee1a589ba970b1c1c49483088587164c1614b83867618dc26749b58d1a26d25c0c5610c7615da5bfc5150bb219ba5bcc1c916f117ce2f9856705092d1e2f985670b1521ae43b8871109221f45a388790bee2df42b088750b32166c43587eb086e08a42c74b7d850a162c43582290b461faa5a3c5a1168e08a43f54b7b85aa29e25a3c59f0b262d1a5bcc1b901312dde2b08a67119a0a125bac63b128128ce594811714652c960e28b248c2f0f2c20484070322185a511c5290d261a0a08bc5f70d0606743424115822a045c511830896e70b5430d4b7183660fca5b7c93115512db60f9857c96d714a426684d30c5e12dc08581990d0d275621b89d496d306cc38ec4ff0a7d11ee32d865908f613e438e4b67857a06d41f9492581ea0cea0c8c18d0322249258dc1f31635276e2b081b10aee07cc20e89db061d2d962de86588e9f1d3c32d4b6387da24cc08e4b61804e00c4128426f841201e414d82910b6209ba5afc677056e0f825a6cb4d0e652d7606d8acc9517041454584d30c6e19e419c4b5b8c662a2a5acc39f06bd2496492833896af0bec116833e959f134c2688acf0c6e06744644b4f840e26e24b2c501141a259429f4b4d926212fa5a5c1c905ba103a599c3a315352cbe17a834312d925062e98669128218b42bb4ac38ac21632526ca950e15287e1078ac693cf0e1c1be882c81e704cc09881c301e525f60d98ac281af0fb44be89e0804b0ab450f401f81ae) (ReplayFast.packedGroup 6 0x20fc2cd87e686d305f423180e90c4a0da21e9c399002a003c2008261051a2bcc12d885f07a627c414b894c87a3239c42187bd04f223f214bc51d0bba0a5a1b4c35906410c3e2cb885c84b70e6400a800f080209841468af300361eb409e89f104b60a5c28e894d04b609841cc8015001e100400d87ad027a048444e425b802a003c200801b0b960e6414682610f5a04f44f88af317da0054007840100360e6414682610f5a04f44f8830f04b62002187c2c7002a003c200801b0b960e6414682610f5a04f44f88b8c858f165c16342ed852207c415382ec858f04841cc8015001e1004130828d15e6217210ec39904c200540078401051a2bcc16383e5038a2b6c1828beb051a098400a800f08020e640ca821d0ca20ae428e801b027a17741b88299076e06dc0f9817302f2032c187810f11090c3e1c38a2d061d0b1e56d825b8fd2048656d8399002a003c2008261051a2bcc1e98121172a0e641308015001e10041468af3109e24241cc826107a60054090851d109e056e2cb891282430bfc1308569045a07c41008399109e071456d8015001e10041468297043a0484091843916621d1c30282b716ae0cdc082835a824715a4116858c82430e6400a800f0802098417f8569045a07c41008adb051a087414b884f038a2fac32a8af30c82048421b85910e8e181431782b714620ffa090c12102b60bfc1308569045a07c4100839907a60a3400a800f0802005c25d863902460f441b4809902f6070c0784123845a005c5ab8337024604320adc261002a003c20083990916056c418412184c20a341cc8297002a003c20081210916006c2d68b3082430e6400a800f0802098417f8569045a07c41008adb051a087414b884f002e05e40be80f102420da43a38b30824308b45ab8121066d07161468261002a003c2008399002e0b1c1488201038a096c1df8743114603c4245817c84b70bfc130828d073200545f582c7052208040e2825b07ce211c00a8a4e97e31fe42cd88e297df03ec41e41c587320054007840104c20b1c56d828d0522080410e81f315e60bfc12d8beb039a07145f78bf111f2165c3fe4bf1852207cc14b85bb0f82211c47580db09fe195c3ab895906152fbe473884311fa1ef406d8166913b09841468399052e005400784010036228c453889c8c0b1944327860497d70054007840117d62fbc4fe8b2f12212fbe5f58399002a0984146829717de244428e83d310c52fbe1308015051a0e6414c81fb0402003c2008af30c9206545f6c3e510052fae1cc8015001e1004130828d15e62fac427859310b92fae2d08beb03f6201a5f5c399002a003c2008261051a0a644fe891497d30e1c425428d802a003c200839900fa0a344514adb84462b6a5cac7ff0a3a2b762c9880293e3005456e82d313e12e3e42081f912052e364a68af38406269414c419585fe09841cc836d06e606541468015001e100428e8af3043926962e789a4851b098400a800f08020e6417f807d00e6006c4d18a090ad61eb43288195012e0f8c5ca82b7051a16e2579c261002a003c200839905fe07ec56e88ad00fa006c2b587ad172a065404c49fd8bca174400d421d852e177410e49a58bc6006a44ec2a91139253640089030b2e242a44ec2c707c520c63d6801a8d6319a4244866a876718ec33586670bc20eca144c7fd100a1404144446988d22bca200c399028a194c44e89fc87eb036c25f425f85e6097a1abc0cf097d0b8e2e8880a84b70f1441841b98a26076c3354159863e0c8417a8540824f215409381c90ede25340ac416580fa0a5a0acc3f51016269443181270ede2154171840102ca056412d81b9105607cc183892d0ea619642dd8b8d10c9096e4d2886310920e0441581b9869a08544a041659016059409382e30802071442a876f037228d45bc83570c26096c14982b10c35096e2e58a1910ca19343594165824e21543b78b7902ca189412d4165824e1dbc42a8b79037228d4171834d101605940e28b8f0c62096e359886482cb0594358825b05210b8e3b7885505c5056609388550ede06e451a8b7902b2202a59cc6210902186a1a7c43b09a9056612e8371028a056459c8296824f1dbc42a834f024e219259cc5dd0b9628621a7c3f510162694431834f10560b641f3876f149f03ec42b434f8ede21541a782e385c621921a7c34d0fd20d3c1fa8066848f051450c865117dd07fe2b281ff048e07c238dc2690f591ac60a786b10eea150407383568d63038407283568c8b172433643f58d6221941fa869f039a102c5f5876f10aa17d44f1871b149d0fd6322865517d21dbc42a88650d2a0b8c3588bed07ea278c59c85f710bd2ce632a8b390a2e13a40b9807310152fb634a840b16f217ec34484e31672145a171c695179a0b8c0dc8a34964b01e414d428b85ea0a2a171c40f08120b8c4f1471b8b96202a358c2d910151a6e49c86568c8b218c34d85150d62143450c871b1056191431d885d164a07cc0fc87e910160b7c14985b50c352c9643186450e3620ac34d88570c76217427a8bed10160b64592859b0fd12fbe51f836d04d21dd25f6c65f0f4d2fae28585111431191634d850d0a2a1ac4322866897d32fa4405471b8a1a145438d86458c8a28623d6c6510f591ac624486b097d32fa424485cb1432142c42d88570bb6218c2dd80cb09ea))) (q (q (ReplayFast.packedGroup 6 0x1dcc0a2842d1105045608a859b11150456446811506ee278437b8943123a10744de817f8b42223a08ac5a115962dd444740cd980606cc06687f50ff220043f480db04f2007c40281150ffe05fc3f5837901ae289c1dd897d0542027c2cc86c282ff0f544da8adc822b09e440281b3003e036c3f487610fea15bc0bf89e1159a25f45c286f709fa0fcc5398943013e27cc48e811508862d020bfc64306ee0e141bc87c30fca1fac55383d50a2a14343cf8a6e819b0a5c066817f1845033614b8c030e8e033461488e509ee309e2d188b28e8f300c1c38b81184e23d421b8ae907eb168448842979806044c182835b052e302c1fa8c2917e10fd61bc8c030b36217443a83d5136a0f9214bc65507ea168461488e511ce13dc459868d009e0a5c3a34c298366036c4be8b850d7308fc1f944f791be2b8c47343f58c8606cc1bb838506f21ae427b8c2909ea30ac32f83f50e5a1b0411e8ab29857215c3ea881b10de14542868785109d30a655385a310291ae631d864310be1f744118877154e025417c83d50a2a14345e08a4e89ef18ec2b786430d7213d4614865f03e6168427b81b09853237c3ea84370a2a14344a486aa8d7318ec2b7866f0b4213da08ac11507e60a840c286b8984f0e1c60f4c2595a60f92611c59b120d30862d188b69837193c60d423b84760c1a60fc5a3117d30761c3837916da21ec4fb8c1b85f218e260cc4f501962b9260bc5990ffd30561bc87ea9827168c45d4c118b46166c45c4c0f8b46168445e4c0d8b4622d2605c59b12053026199858e980f166c4774c03900e300c602cbff087e166c2d089090f1e244a601c89312022ffc47b890f10ca23ac13c891503b6166c4848c018a362aae2f9879d0c7626f42b089f9085624bc4a28aaa97ff168c4604bfd8b362422268c041008a13425fdcb090d0e1a142998bf98bf602620bfc38704f206cc0bf4bf7887613325fac80517ea22fa30bc617134d2fd62ce890697d722445f5888497e724545f588ea97d301045f44beb81b613fc5664be980860cf2467c8e1119e238424d88f897c7240428987e2836b22cc45881b5117907de1db868682ff1fe4471817f03f20fb40fb870697c314342e88a6e979b082c4114a8185a6025a4b4c561041615f2461c4270b01226e2fb858a836b278449687090dee29cc06d81b312fa2a0400f83ed036a0fcc3c1c18505421b0a138c0450a52280c341827116110336304853b01991d1e474881b0faa190c379c3b112fd16f621b8948819b033440282790ff10336089830503661bcc1e88279057e230c3c1889b12d22dc43a385bd0e0e24a449c80cd06111bce48888e9057e1bca4a3c20b0ac2251a0adc3a702b5096e0a08afa8243096c090409584b60252165c25b0595264e12d899293fb096c4fe49a584b626925cfc25b1799065612d8194930f096c4c34b9584b62faa0c5c25b03152e2e12d8b8a9723096c5c8419384b6064a5c6c25b17c517b612d85ec8e17096c3854a3384b628ca567c25b159d2de612d8b7896eb096c5ba49b184b626c2166c25b0599077e12d81de902f096c40b4b5184b62d42536c25b14d9004612d80108033096c00c428f84b60a3a550c25b154126be12d89ae8037096c00d4b1984b62c620dbc25b036d2c2612d8b089413096c50449e384b6278a4afc25b12bd0c3612d830c8a3b096c28e499784b6265a51ac25b1469248612d892092a3096c4a8494b84b6252a4e9c25b13a5025e12d80969347096c4d1409984b602620ddc25b0375056e334897f0bb6056c4844b81921a0e1c44641f589fe07d2216c5e308592db65f48862966714342e8892e85ff193c17f8ad0964b05cc0be84e902990c3e3f4830f10c12bce4ec880e8947015c21484a308ad10b62168580958b2e7c3f083870f992a5e562891494a7096c21e8019002211cc57d4a4f84b6137c147801115f525564aa89e0947b2e7412649f381b62a024f8c437147925564aa849a929b096c4c983f702120cf246ec561173a25745f046f38de62782276c4ed0c71235e1c0893e91a7142c25a88a0919f25544f048a383f2036c2ce830b117e22dc37b89431551227645a859d11dd2156481859d117520c6482859d117920662158b808fef12ac227432d94ce0cb423547ad89ee209c2eb89108e8f294c1f94743870e24fa390c8ef0bc22072302c41d16d9126e20f891c85830bc459941b5836a0b041f9428d85a203ea12dc28d04b511ee076807902f50d9631f8a96851b168414641f5883e17041b240cd88f603340fa44958342000a14bc1ab0e410a3624d8495052e235c30e881905aa0a343fb42c781fa0cea146c28d058d15fe17883450645125e289839d0cd9122e1cb8322880318fc10a8ac087c706842ad43d384122c921b4c207158d0bb631e83a306be27cc0c3429784b60a5c163c59b119d0a5e46b85d71031096e12d857f11a5096e12d87f6851b125c46e8ae911a5096e469822910a908761a18320838b18cc26a41218a2a143400d4095812a00541cc8261051a096c17f864f06da0f6414b83d315b6003c2008af317da05a41cc8015001e1004130828d15e60f4c56d825b05fe193c1b683d9052e0b1c5f6409587a6087409081c515b615a412d8399002a003c2008261051a2bcc17f83ff04020a4414c81f10912177415382ed012a0f8c057836887ff) (ReplayFast.packedGroup 6 0xe4606680d702b6044c1c883cb078a0f342acc76f0a57252c0334391818a033406b815b1032036c12b86970226280c34388590fae14b40e6806707220be4205886915422072027c04f144213520adc0c501ae03341f3852b11d6036c08782570fc607340ad452b8d3e146a0adc8f702b6135c5ff415b91ee243c432879d0abe15642958bff14ce12b41178098818b035c06680c502b61a5c44b8863121a23d41e58529140618bc27b8bf4912f1a5c3218c070a52280c1e583cf079a21743b7859d1296026442884ad05cb135c2ae4247886e2daa0adc0cd01ae2ff4062c15b0d2e228c06d80c50c4a190c327864b0c9a218c48688f50f3221ec32383cb0a521a24300894b04620b9427a8511159a0dfc3f04231890211f44e840c58d2e225c34b863b048e08c4461852914061a0c1e583cf078a217c2b085fd1432142425a8b9309e603140a348c38d2e216447883cb134e2eb42fe8274846318ec28782309147206432188e8912f218c57f88f490331a5c272c8df14060c2e1e5885684eb004400c801b0ea1091e28989e882b7245434e8a950c76056c41440f1952a243c2b088f710ca135c5558a67086e12e4500887f0b9a206206bcacb01b6035c078823d04ae1f6211ecb890fa103c607888af1596035c0788247047a3042123c0db060a2e3c3ee89eb061508f64f780f196222b2c06d80cd01e223ec476885b11fe0f2c34886430c76269c34385fd0a5e086c35885df06ee2e6c4db421b8032004400d877c835714041bf8acc832b168448540f181ae2b2c06d87d10356283439689590d822acc11e830a81af2b2c066821b0caa225c06b8247114603c447c864f0329091e06b80cd1596086c44b859b12d6302a06bc0cd1596086c44b80d701e2193c610819589ca09d2078c8970b4622ec428889d181d035e0668acb0436225c078819511f623b406b8538832b193c31284e50bd221dc40685e314fd03c60668acb0436225c1f3810f02260c1407888fb11da216c2b0828514ce18040218b7900ce1c9c40f813d15422fba078c0cd1596086c44b83e7021e036c089830502ce13fc55484e503e62b34396867106ee1b043a986570b761684435823d0b020f1451f8ab30856109c0d080f102ee091c411890b032a1d2a123c3c5147e06c44ab862b01ae299c123822d0039225e32a80db10ca24045f9816709fe2aa441483810b3607cc338887d12121d4c1df88970f3e195c2d1892f0b76230c460421b8436302c608821b13df2c44066859b12d727bc477421b96220334089821b0c4a190c327864b0c9a218c48688f50c8e307c3cc8ae484372c44066821b121a1a441d4897f1045086e58880cd060a158410d8863113a0fd210dc691075218ec4bf896b0cd61ac42e6850d08e60064008801b043610542be4b11922a2ff45658bff121e076c47b8c0110c92b2e066811311d62b2c31886250c86193c325864d11c2237c472885711d21aac5c483cb0faa21a42d18bf111662b965338a7f045e26245bc8066946f28dc4864add8b462142565c8eb019a239442b889d14c716844734a4794ce010c21b8561096a12dc20c86ab085629fc240857d0052114251bc8fb17121f724f7c0d707c9255e42c88f3113b1a542fb89a690ab006400d874780221d2a118c5df136d05fe2fe89a681af1a5421b85f70461033660180cd02fe1fb440087fb0a521fe406b838713c21bdc49689430ea6247432c841d0ae216ec3ff89d108f2189424a87f30e17167c40185ab8bee288a24ac7fb1392298a06bc17f0ff2036c0668c030ff61fa43f68113100a190c3478a03076e0f543f58379159a035c27a84948477167c3f9417f819a300c11d817f066510fe17c89ee82ff221421f8891021e221c294884b111a10dc26b84cd09a618bc020817f0aaa1a1c2568b0882ff1a4c0bf443f910e14a444686430d1e1a0c2fb817e8667168c440423b819a300c11d80db0b420ccc1c38ae50b362e144f084f50dee24b42d189430ea6247432c841d0b761d1c0d085ab087e303c5888b0d10a217dc5a845ab8b562be438547478d72255a385c8f116aa23ca2d5c53b0d262a8c479890b08f214a427bc4d716410cce066823b0b42300c2168333087e14a427b8bf51062190c34185f710a913de21680db09ee307c27ec6430c761c2a27bc56f087e10b406d88611222190c31d8a0307aa21e41bc8acd09ea16aa21fc4f711390cce60180cd0476168421680db09fa14a426b8333087e218c4868911086e11ac2fb8c09146d10fe06684d7180614a411d80db0c861a0c1f284ab0bee155427a8513159a0e143ee4333885a0ccc4868ae312210cce26b85290c8618ec501870b087e242c4308b3d066611aa27ec42d11ea216447888f30c8617dc2558b31148e1a0c5a985270bb2006400887508477033460185a109fa08ec3a38c0d182214a434988e510ae2ba42fb804514461a24325864d1612206c2a786aa8e8f168c45e423b870e239c34984ab11be14a426b85550aba13d40d0865b0eae1c344ac823b07e513f62d080cd180610b4474864311be14a434188e50bee239a27bc43911e22ba4479442d8d1e1a4c48840cd9806033414bc7fd0b3623e408ac5a30b422c8c47e40cd9806033444287ed1096036c08a889117d6059c1bb8ac5070207cc0fc8867101e222c327809505f20f5451f836f0f3e)) (q (ReplayFast.packedGroup 6 0x17426a408d82b60d540b183db07ba190c027822904f208dc182888511be25dc04681b50bee2d1c598858b0ac2087a1aac2791096007c42b416382b626d413c804f04520d5400f8887111e164c2cf81631115007e4f086f71286247449687090e6e29cc0278237036625f44f983f3003e2bdc1f68443013e1e0a1aac04f0452056c4da8279046e22140dac8e711be164c2cf88e314ce06d213ec18914b109e60ad804f06ee0ca413e88e5111a217c5c08279070a0de43ee882310ee2e541ea82f909be28fc434836f0e96025c0a2820905a627140084329860a18b4312862f0c86193c60e861084fb056c027830504fa2db4114830f06aa0ca41ea85f90c23224459388668bf309e42afc37910f50d56009800b002a1e6413c877286530c3c06d8b6d158a0ddc0278305065222440b384ff15522c9c0f9867110ce203c3a980970cae0b4c0398b2a865309e41bc89d910f6025c52082d304120154127430f910a0e1c474427d86ee056c0278113060a19540e68329061e0d54425876f070a0de43e4880b10922b6c504827d10a22ebc3ba830102820dcc1328559154e166442e427d8ede282403982d315b610dc0318949175e09542ac827d0ee90c3e194815b07aa0c3c009800b002a1dcc1bc8974861f056c19483d50b2e036c0278229022619540e68377060a17e42af85f70d1a13f45a3830e8bf3056c584804f045227c421b8a67173225242c685f70cee1a0431986350ad21ac433484d50bd60b4c02e4597910a0de4437432986ee056c02789b50652212c1c283790f92202c4248adb147e1dd403c82090df6156455389188ab3143428a8a188653056c4da8113009e19540e682290ab2157c21b858d0c6a21a40278229086e163431a833f021215a40ad8b990c0225244f88a6706ee0ca404c805d05a609b442789e50b1f219c1bf87cc8abf044c027815b0caa07342af888f0b3e22022afc37904ae013c114815b0ac218ec561886b05ae132c60d4329809e08a40ad8a6713e210dc5cc89490b1a180431a8569067e041c084841b01320154037805d05a602bc059826d08a2213c0198b2480bb0174194888e839b0734443455986ee22141c283790faa206c43782f9109e2b6c51f836f10d21d7c0a2809704121e1429bc2d30bca22aa13ec4b706022f5c0a08373017a09f450a86790cd9064e1a3819300861b72295c37707022124405864f078a2b6c51f877489cb18d4114858d1762031224ac5610b1617dc1f0c59f111d0e462c988f8861f2cc410fc68d17f61a0c170852f0c42186c59c80ad0bb6004410f824e861717dc58b885911ea08a4321868d136a163c08b83db08720b3451942898d1a19aa0e6c85911e223d411481cc84af095c14442d787aa0be419f4289920a166445e42578b3e164c45c423b8452031456141cd8c860e141bc87d710e20f5417c81cd073a0dba0e6c0c1067d056e027879d10ca243c11488f702b60d1c1658a9111822a1416f8a3d1449056e480815b153a243c02788931202056c48488eb04f224540ed85931226036c47b886504521e7421b8b9913e216342fc86330c6a15a40e6823b142a0cfc290819d07d20f8429b87e3073a1434335423b809e0424166805c839b243c02788931202056c48488eb04f224540ed85931226219411488f7086e16342b486350c6627c45cc80db0f3a1854308805d142a0cfc290819d07d22d7c29b87e3073a1434337405d81b6013c07a810713e62bec36c805d12521afc127415b912623dc027890f10ca08a43ce856114ce23044758279122a2a5431d859f1226174c4de89c715be25145ce80cd896e18e2062c2fd1749013e066804f100e20043fd87e90796031434b852914061a2431785f7092a035e11d8802818b013c3fc804f0ffa03145c487c3100e03343f483cb01b6059c27f8aa903e62b34338837707021d4c3f587e50cae193c17c8727027a1be42dd886905ae0262062c04f100e03343f483cb100220144da880302d2013c06688070fd22004402869102fe1fec1e586430d0e14bc537863b0d621fe41bb828916b9013e06683e701ae03140ad81cd009e043c18583e7021e1a5c46f852914061a2432788e311ca21bc2fb8381127e239a027c0cd01ae073434b815b009e0f2c1e688590ede14a44a589e3126e0c3a027c0cd01ae073434b815b018a044c603852914061a24318864f0722013c06d88e510de235c272404f8226033406b80c502b6073434b8c070a521a2450186310c9e0e44317859709ca239412b804e89cb035c06681cd0d2e056c6038a030c6214a434486010bee0c3c418886912962be21c8c90310ba1804434852a82ff192c0bf41cd97fa056e06280d7019a0f9c0ad86970722192c32681cd0cfe0f2c1e783cd0ede286404c894b094e215c087855a839b056c06280d7019a0f9c27281cd021e239434b85290d1217dc53141cd819a035c0ad869709ca14a434483910c9a192c327862f0c4a18c406281130abe036c12b804f0c0215644348896809f14a434b87dd10ee07345528af90dee10ec45d8a73009d225e34b85290d1218042954819803200722afc6970a521a2447288570d56180443482311296156a272c0c5019a0f9c272810f11bd1396062815b0722193c06680d70226237c06d82570fae07340334391819a035c0ad8697018a0f9c1c8810f09c9) (ReplayFast.packedGroup 6 0x27b20c9cbbb171a180c4a582dd0a9104ee26b824681b708a41e58347016e0cf419b852d179102de11483cb068e1dc4343405d803e017405b88f1121e223409d890311ca036c4f08acd0dee24b427a89430e121d4c24d891d1176064c48685710cb1064e321868f14062be41db8a3a827702dc02e804f0276243447289e10dee24b44a18753123a196420e85bb179a160209dc0b710be007c48788f10a520174321868f0c76046c50188e507b6036c56684fd09ea180c2e68666816f017400f80b710ca216442b89e10dee250c48e841d0276217424d885109ae10dc5228949089e127c50c413b816e215c02e89e10dee250c48e841d125a1d4c027813b10c619642dd857b101504ee05b885700ba013c4f086f71286247420e863b12d2202a08dc6430d1e1a0a078c5f7039902de02e801f009e08a40788193016e221444389e10a521bdc0da89431102126c24a888a816f013c114801f047a14a40da826f0bee09e412b804f0452158418788e711aa22a445e80db13c22b3420186f10dee24b428284fb050629cc4a18753123a196420e84430b762acc08d85770b02068c07a862b173a0b5c19f80b710f20edc09d430f8b3e013c45989e10dee24b44a18753123a196420e85bb0af6205213cc8bf0b3e2442137c01f047a14a40da8961039a095a11ec04f11ea237c4f086f7125a250c3a9891d0cb210742dd857111de15ec40e421f8b262cec47941cd87f6288a0c9c0f1009e017448a88eb13c21bdc49689430ea6247432c841d0b7615c4484857b105103c6027822900ba007c07886430d1e064c29486830bee06d40e6804f003e08a429481b50c861a3c34185f7043e18ec12b421f93c21bdc4a1891d083a013c00f82290a5206d4321868f0d0617dc12b82290ac215f41088b9d047603320e6c8e70b3e22ca0dac4d7086e26642c641938caa0174027830b11be23cc06d859311de1c8431d89da81e31b7c47b804f0452017400f81b511d6036c4f08acd01e21bdc27a8943123a064c20e8667039a230424d89090ac229342e68a5f0b1506d647b8893009e08a402e801f060a06d447580db13c22b3407886f709ea250c48e841d0326199c0e688c1093624242b085df0b9a15f44978b9d0a4a12d427981430765073626b84371732113c52285ad093e24ba0dac8f7009e08a400f82f9067e03d447580db13c22b3437b84f514e6250c08c81a90fc60e74078866b032718ec4f8890909362302078c53b01ee164c2cf890901e2230202ec05d10be017448788f1003e0ca44468b8106f21a3c43b83d51405017602e8b6d00ba21941bb801f009e044c321868f0326212c294838506f21a0c42b87c9101621242fe85130372125c31485e51142286202ec01f009e044c02e8a970652064c0e283d505f221a40da41c5860a0714593838710cd07162af8890836b2b14579830f0a520c1434585fd0c0206ec0da8b27070e03ec5408866836b2bcc562837711220de443d82f91482025c1b7807900aa0b4c0a280b5094e191a0c9c887070e073202ec377003e013c08983050caa0174194868f039a14a4501868307aa17f42fb859702ce06e43148aeb07b60f54347815b1611059e2c7838506f21f2a0adc513037206ec336863b0ab6129c05980a70bd605f40bc826f14d5017632a83770a761e74449838506f21f8c5f1882910fa27dc56d809703960b4c0398179028a05043a0820910261bec253892e803f013c0ad801f00ba239442f88fb01b60f2c1a3871f01a6059c56684ff0a0224343ee83a902c5059e1e583470e3e034c1bb8163121a28dc1c0819310ed058e34886430c2d034e009800b0e95017600f815b009e044c06988ed10b608a41e58347067a0cdc548805d008218ac16588b711ba233a069c01f02b6059c069885701b62b3427a84ff0a02218c3e486910c860ea4093866b0c762462069c167003e056c027811304520f2c1a3833d066e0104315863105fa2274069816301b62b3427f81b511e9058e46f88e702c6164c46e88e281a7013c114815b003e0f2c1a383370c620cf402080f502ce1a445c386870c2e066c1d48993013210340d080a9049607cc18387d10dee034c539811882cf007c0ad804f06ee017442b80db038a218c11e816709fe2aa429581f30ce2202c03c875305a22c3a0e2c04f02b6007c02e885706ee1a4432181c5078a2124405837f12fe1f240938918838b190c3488b870ede216434385210a66264c04c840b039206844b287c880bb0ddc089822907960d1c36e833d066e0104315863105fa227430b869100ba06d616588dd04ad017647a838110e1007e0ad804f003e23ec476885b045201740da85f71732162c45b8561119d06d647e85930b3e23e453388b680bb216c444837706520e141c383790fb223fc40f887307aa0be451f8adb06de137c434877d028a025c10485370021007e13c805d11ca007c446405d86aa09e40ad804f046e08a402e8beb003e237c0b188b30b32238c2b0858b0bee06d20b1ca671732238c2fb808d8b26239a02ec04f06aa08a413c815b02c602344f0801f0dee221c4a1821f110210dc5cc805d0b1a1a0402081c4843f247420e849b111626f41f0405d86aa058c0ad8b09011a09e44f086f71286247420e801f110e190c027822913e210dc5338b9900c6163422885f70d0218cc31a85690166))))) (q (q (q (ReplayFast.packedGroup 6 0x128c267844b8c5e16ac607442b8c020f6c34541c796da04142a4417191ea301c46f84030fae071c069854b03e620746068859085605c4285851104e905c60e381710b1d10ae2fe89490b9e2cc42c0842b0896105c07e80e113f5152e1c3885901a60c1c49687530cb613d42c58c0d0ac2152a2c5c0d30bee163a2a5cb170b1608bc2a586930b1d091e096818101a6190c34782470a521a0c2fe86010bf20104082895116f614242878a188bf314a434784cf09a612d4022895116f6143c00889ae848f04b460380d30d1e091c2c7c5a111e5152619483870bf104b62a4812d0302163c4624611827a02622cbc0e70b2d163e60880d3086e2d6c6124549980e04b62a4857b025a034c0c0884b09460cca096c12d0b46168439f886083d708dc0698add0c76158421b8b7714ce25240f581e1172606c42ef801a87530ddc194838506f22db43e4880b1092178455383a90ab104b62a4857b0302034c2c784a31842034c2518611020a064c31484d1099e1484299856101a6168c60788bf0bee13fc2c58acd0e9e08bc06588150342026428e85d7025a02b430e41938ac2168c0c944a3820a10dc51884b914ce11ac4a484b5008608bc11685330832026425180108c23034c2d086110c2b08dc6078b0d04f31a3413c4611946212e453384b5008608b43638419085611e22c7c1810a9215ec08280d306520e1c2c785f9838a2b14579879907aa290404b80e700a6165e0e1812c8b1f0de41c2838706ee15bc069863b0b421eb4334866f0d1a1f7c41288790a1a14541ea82f9172a1e7c2398a4e8af7034c42c88ed0af6163c47a84ff174e1d5c3a9881d12b219c418384bd03e610742d08b0111e5163e06985a111e61a34123457b910e0ddc1948387070a0de447a87d7103a21c455383d505f2137c21e851504e915260c088df10ae15243148a31184d152642b80d3184e10dc5188a67129208b452340b38ba602ca0c0c01f030212b62cd87b88303158400f87b501a616843de85f7050a03ea004c37903022b9c00486c881f7168c3d740d3803e21943e0879d11ee041406980fb100e0d2c114853715220cec0db82fb0e8201641258209105103ee432801f0f821e7447b810501a606ac2fc80fa83570d240de822f133d03ee5fe801f0f82034c07d88650f3a254411788f714ce2ffa07dc57b1202152428d40d3803e1f0447b8865020a1e742c7834901f6201c11485250a6e2a4419d8b1905f6017c43680d30e8103ee00f87c111ee17e4432801f0f82163c1a488f7020a1e7409980fb100e14dc02f8b1881f72ff4432801f0f8223dc2c7810506922ea409781ab0c2208dc099879d095a01ac055801f0f8221941a488eb07ce1e74414859701f62452308c3490792204446445978d3a29b20d5c0cb003e1f0447b8865020a0d244ef887d12022b3c062833b10fe038447581ab0fc5163e47b801f0f8221942c78597100d17e626d8bfe8b1f04143ce834b0452036c2c745978b2e2ff22bdc01f0f8223dc43281050f3a2ff4403834b0452036c2bd45978b2e244c00f87c111ee2194082879d0abe201c2a489010b461e3a2afc34b0452036c2af454991ee21942a485d30c7617e40d882031051152654b891511d6152427f87570ea6256433888290c0b0c1c58d84bc8bf315843ce85d3137a18ec54a81b1006a1d044a280cc8b2f23dc00f87c10b2e136c3874597803e1f0447b8865020a1684403834b04522ea42c7ca9106760bec3a0455f8abe2b0a2bdcacf0abf031419d4549952e2e9c48a4537869608a419e452b82022702292c2291715114e21b842708a5013e326804e899314cc04c44ad8ac2299c1428061056a026224fc64d0a5e1a2a24dc64f147d125e1c088d9157112562428516889f12f425f841d01962bd42be41bd839e06f404c4447820a277a205c683098e16221fdc64d0a5e1a0a059c561137a0a1430c861b137e02cc25943e18c76082c4e5413580321dda081c12f026a040c02f80988767004400c801b0e890ea613288a6871700445c8437f8f862f843f243558c6218bc19c867f099d0c3e114834b039a026431a8aee8613071c25680610aae30644fd4271820a136429484d30876133c317827117f612ac0e8855c85bb254458342798c8617dc2e98bfb04df1864059861a848f2ba42e989bd0872111c5a9423d81322c2446441cd97822c244af41a7842201bc01b402388762a2a004c309060e008c068800882eb069c0ba4193916e22cc45f84ff0cb61d5c3a989590ce20c1c30284bc82b7143449740db80b20d2c114833d067613945b081b70255034e018824a816f19ac35886690fc62ccc414405d8f7e1eaa027c52f0d0d007e027801f00ba073434b80b711e2217c29483cb068e1a1c344871f0c62192c0698192816f017400f81cd0d2e013c08980db0a5202dc09d885102b6215c4f086f71286126c42e8b150991056e34b8529016e056c43183810716212440587c9078a0b44491415b8d2e14a405b885706ee1dbc18286430236280c5c385fd0bee0f144f1884902b60dfc3e440db8d2e036c42c41cd91d6013c02e8865068e243c11486dd10fa007c08988f70f3a0b2c0e68247047a24244aa88c0848f1e741bb837f0bda1f8a11ec34704522a4416588dd173a01a45d1862b171907364328347121e08a447b8a910f3a1a7c4a68913147a) (q (ReplayFast.packedGroup 6 0x2448786430d1a13f406e87dd0de6208a024c0090b422002004c01f01a60024024805b10b21e9c3f4876f00f60174430407b89b214a42fb86930b5603c449586890c5e0acc525809880bb016c02e80d280b70124069805b045201ec29480df020a0d2c26c8b8281bf034c024805b00f608a4078801f0f7a007c02d8229009201ec0698529036a167c3d7405b80920024069801f0f421fec082852909b211ac26787f30c5e1c2a024c00901a6007c182805b10b21e9c3f4876f01f601241a980ff01be218434a85f705be249c59c8bd30c420fec50c840d096602b432585670b960f3412a8991081600c408140ff8092002402d87e910b2034c06f88610d2a17dc16f892716720fec2e38a1881bf034c02d805d803e1e9c00487e910b203ec2cf88508093016c42d80d310b2007c3d380090fd203ec428804910c61dbc429884d0eda212c5b680df10ba158402e83b70b3e21842fb89610446215c5d384ff080603443ab87530b6e1f2442489590ce2032c5048307097a017c0f9841d034e15f43ba862b0c5203fc0a080c881bf016c0698859003e1e9c00487e901f61664428405d80b601245b6885b01a6216400f87a700121fa407d885110c615842cf88610bee215c5d384ff0eae1d4c3aa89590ce21cdc18384bd03e61074220857d0a7a1894181405b80b608a403d80d300ba04141a5816280bb016c114807b01a6007c02e801f01a6299c4b087af0bee167c3de405b80f6012400480d3003e1e8440287fd020a016c3f683cb0692111c5f38b5717d21fac31a862b0c6218dc17e81ab07022274518873d10061fcc3fc84ff03ea196c3ff87530ce2113a02dc0090ec21fbc3fa80d300b60edc1ea87eb0ff203461c38ba709fe1d343ab8acd092e0a0c38680df01a20fac0ba83ec80b7002400f87a100b61fcc60b800901a6007c3d0838700b61fcc2cf8803020a158457487f9174e13fc3ab87530eaa25643388737060e12f40f9841d088215f429e862b0c4a148435e407b8012034c00f87b50ff60d2c114807b07962fa419b852509c901ee00487fb0452007c3da80d3110e01ec1db83d510e2043c21c8ac3043e23ba03dc01f00f61ed2029ca5d09921a1a024c04901a6216400487e9003e1e9c07d88510b32014c42e40fb89b610dc032827b1292115423e8a190a5e290a029c56107c2202a024c0d30c86002402480fb0d220f2c44e834900a62e1c5f483a7037a103429282e901561fec401810517ce2d5c099812b0c6a18ac17e873d09b600cc01887f30afa16543ff40fb8092034c07d8105025a0d2c1148163867618d431b8a31026a226c12b41358c5618d4114895d047504b606980fb0092002409687ff026a200c2fb85990fe6272426d8b5b050904d60048169025b002406981270fe6167c58682791005016e0828b570a6e002406984db146212e423586370ff21cf4290853310d20cfc02d822f0132165c3e180dd07d1049e26d84a281f7012432a800901a61fec18588f300f60f6c07d859311dd043e1bc8229069601944dd825303e60ae45168a2e81f708a41a5856115860f845de8045173a03f42af407b80121fec114834b01a614dc5f4871f01fa04043a8830f04ee2072024c01f00121e8411487b501a6012402ec7b90b32164c3d787bd0bee2e62024c56107c21e8a004c04900120174431885708061f245e381270b42218202ec1810012034c1e5807b020a2f9c3188637113a017203dc0d300120f2c0c0834917d201241f388f501f618c4327864b0c9a2f9c4d8833704ea03f453a81cf045a119446f810f080601ec3eb40fb8012034c2d08956816718ec059404f806615f2024c049009e03ec46280d30c860024348880b074e25fa07dc0d30012190c1e58105113a2f9c31b805d9462303a027c009003e013c1d387a280a70f2c1a48be902c5013e02480d300121a44321801f0f4e0f2c0bf804f00a61ac431d84ac80a7004400d81348093034c00486910c86007c42c87b507960d245f48617074e2072004c01f025a05c400484d909ae03ea004c00902e204b400f87ab09b60cca004c171025a07ac0b8812d003e00243d384db15b900260b8812d00a6136c610812d00920174029817109b6309c2b081930c4a05c4096823701a6168c6078b0d15a61dec44a88b1117e17dc2638ba703a61a2c3a6875716fa2c24141870d12b2026c00440538ac205c409680d3003e13842d0805280bb01740b8812d03d707ac26d8c1083d7007c256405d82e207ac0698171025a017426d861480bb034c0b8801f0ac2168430a8053850a17dc3de404981a60ddc1948387009201740e28af3158a2db43cc83d505f2213c26f836f1482025c09e814500a601e4073801115aa11fc2428071006d01760b8812d0092136c6088171025a012426d80d30c2a0ea2024c37901a6007c3d3805d0f520f544da804882e304b400f87b502e213746064171980e15ec46f412d81a606040968171110e212c294810508d60cca0b8c12d0302034c12381710a52071c23c844b10c621740fc8743060e218449685f70d2616ac3a983fb0c96196c50c84f5094a1552225c0d302e214a408284cf08d6112a23cc0d30302091c0968171046e1524405847915b91336325864d003511e621b8b7708f229144d244798a5210dc52284cd129211e42138a188a93034c0b88529020a) (ReplayFast.packedGroup 6 0xec40b6446d868a11b2274c35109d104ce0058132830300540c040358c7600d20e6c34b03990dfe244837e8b170e642c5430987620c2223cc34508f11bc617c8a168237053c08d423b873208ea36fc35116590a2632182888d930e2456446c78d262d5223dc3ab08f5081631f820480f70f9c03d4369873e0da235fc5db165d0a2e178828a8d7b20fc42086b38ac20f821cec05f04950e6e1cd839d0f890cee31d833a8d3b010408480988d2306a406a81188cf3286403c853c8c670e4c1038343141e0c7c31f871f17a113761a884dc8c2b144454345958b2a2092305c63f017503fe17880ff018228422bdc3b30ba2208218ac80b0ede0eac17980950af6181418a8653028a142c0bb81cb13a518163e48395101602542bd8213062a1dd42c58bd700fa08ea0b9c36702e517e607687508aab06a406a85550991177e14288be87531f8407283a88b2b0bcc1ca80950b29174e3f283611581171e0a0858b02ed064e06581928b2f2e5c52886468b2b0e045608213003a004c0a0858b17ae05dc2c7c07d00e6274c329823a8b17142c288823b8476194400c457b8f9212642a08ac08ae703942a0455f8fba08541d5831f131a1a8a2aac99b0231152e49d84c88a93004429ec51102f914ce16681dd044a09320eec2cd03ba026227ec50f0ccd13e64c2848a89e307f43bc44e98fb6208426ec207060d13261c48952898f13ec32d44b389be1c62256c4710ca215ca251c8050e7a19240f1836c892f1f0c1068748838f083c0e3448b8916125610381fd041a1cea245c7e50426080439e446d88f22fa41788321063e189407480eb06720cdc1b7836d020207a4236814888f30bc407e83388533053c5ca8724840b081450941ab872e06aa0b6c16d0a1a04844fe826305310ea61d487e088d7218c1a1880488a30d2440641a785e6069a227c2f3064e0d841a1880b0f92025424c8540889710a408e4447842a0c82214c03d09f110863ed8821012a2ed2205c3650c6a1aba10bc09508021abc07680e5083504ce10b813287d3175c31143a981da1de219dc51506750e9e1788343131e1c941914387841a07f400e438181ca03b400e43618f861f9404a80e501da1cf21aac2f106860c8a152c2a50c390d261788343169d0cee2ef866e866b025c16d88aa866712a430e43298cd61ac421e8518861f08a45de430b8ac615e2184c5150bca19ba183c0e906c10c0e07180eb0e810c06214803685d305c418f42df85ee038c19242dd930a1df2162c207063d0ade050854284f718f43e4827b075e26cc159c1fd041a1dd213dc63d0f920ebc4d9815884f306b41c483ec84ef0ec44fa421f8c16087c4dc427181d629c2123c3af084108ee18081411452006210fc2130e9507ee109832683f3081410c874a83eb18f42b089cc80b70bcc02d41eb80f205f40b9803709d212520e7c82706fa20320e3c219040a1cf20e2c5cd132906f627884ba836b1f0c1d587e483570e4c413411b86f6046a0d3c63d072e0c820c9c105026304c409780a9132d06060fd824b02ff0b140bac2d3013105c60fe820d0ef905ae075832482d3017c0e1812a82c7282c4ad41338bae04b628e829a82530cfc0f4836c8237059c416410f90120e143e240ff867e0db4156823281f70eb440f40f3835a0e245d0402980520c92011c1250045037e06f866a81cf01e43af40e18fce168c41940df8cde176c35340dd882e1352069c9d9101103463f38387100903164f2880880f7279c0e2884480bb30543f34035937a174c21880350361016e31e848a8053023c0c7812b005201aa029c70d07d5008e09481c3132d007e014803508a1002600f800911e2243c3dd885f020a008c47d852909b2134c022843b009209c434b8009004623ec487801f0f7623c426c885f020a14a426980450876012413886931216243426788e50c5e18a431b8633111a2e0420187dd06122c244af868b067e200415a87430c0608cc48185ad03c215e2024c529020a1364267862f09a60114347811b14060adc16e8b0880470024478885f003e1eec082890f00460f2c1a4844717ce2fa443b863105fa0bec3a588e5009226840298059037a1a44095890d01960cd2024c00910be007c3dd88f1020a008c48783cb17ce0d2417d8631067a200411986b30329008e00488f1003e1eec02d89030046136c2cc88ba8047002402e890b00b6240c478801f0f76217c02488e5111a243c082834b087e21dc1bc83050046032c56685010b321f7445d80e101ce019439580f3018a073202ec00900b6164c481405b801223c400f87bb10be0124472888d121e04141a5843f10ee0de446888a50f22016c485805d019603743ee807b121a13fc0688ba7092e0edc3a981f3067219c431a862b17b612f203dc34b020a190c31d85d30d1a19a4526816b025600fc02f8bfa80470d2c0828355026200fc02f806500462fea02ec00900b6242c478801f0f76217c02488e5111a243c082834b087e21dc1bc8acd09fe243434684fc80b70024478801f0f76016c26d8b0280b70024478801f0f76217c024890f020a0d2c21f88771606223403281310266032c0d08a270572275c41140498012200460580091002007c3dd88f10092136c60940498012223447280491216007c3dd890f11e2016c48681c709fe2e9c3ab875310462564338860480b7))) (q (q (ReplayFast.packedGroup 6 0x41bb836f06da01341f38113101601bc0f181e903de04a419b80c106861f94055860b113d02ae18b8c1b0996048c411406f85e60dbc09e88690156026451f836d0a7619541f385ff0e7609b434280ed00de0914234817d0d52062c058861c815728fc179836d04ce0ab439d833704220d0c03ec8210b361f92026c00107120ddc17983b7009a189432786510ca601f43ce890110521f8c49781bb012a09741b8815702820c9c1098464809b00041c4837705e60edc1b680ab0f3a240441487e308c6099412e8a79147e1d0449781bb009902ae1db800107121f441798377071228fc055881f10b6118c392877d06ca084c18f8343115d02ae1bb8a3f05e629e41b6838907ce044c01c846304ca097404d82f310d206ec055409b8ede06ec10c403990160bcc1bb8a7906da0dbc1f38039103a085c29482b103a500e640f881d0a521a2c15885ff002a06ea000c2f3076e00040d081a903661cac03e836d01360edc00081a1035206cc03e81af03460d7401c8a59053a07aa13ec1d30e7225ba12cc0ed062e2bea10cc85b0a8219e43ba41eb834206a40d983e702261f44055c2f300fa1cac1b6836f0caa29e451f813d042e118c132821910d2025c03982590e4a1df40be8213131207ac05588aa84b301f4179872b14f228fc1b7813d08c60db4132821910d2025c039825904f90a5e0768bd10c7e2bea13ec75104ea03b429e425980fa1cac17985291406074c34986030e4e09642d0871906c2163a12ccbed070215bc3b8421990b60e2c2a08614842f04f4179881f0c22207440586090a5221a43458099004a16d42ff8337132a003c1a18511094e01d4173806d8aae02d426b806c80730bcc395836d00721d943ae876d0f12118c132809714f228fc382807301da1522108c63f01da086419341df921e1c9c6028806830b23ec3938296822b0454457409f84ae18fc4c5407d8e56193c3288653120220a43f1892f012a144403e821102f202fc07687408137240441487e308c6099453c8a3f125e1d04026c51100fa273a025c64f14f228fc342836d097617fc0f78638807b17fc34240258b6a009201dc7570eaa1b0439b81a504fa1c72000c35d000200ec150854b07e500ee2aa81850a0e00ec49e83f28077141c06a83bd0dfe174c36c81a5023e027c0b04001876e000415083f30e0e24e408987d1174e196432d85bb09ea00ec06580ed0d7610742b884210c7e274410286a280771cac1f386b70f21001e291845b09390006025872b076e00040c281190db21b6c498893916de1c241f987d10cb21304306841d0ae218443b8809507021b845e8400180960d7400085a1000a296401c87650eba1e542cd82170f19001612c893316250006025835d076e0ef437e86ff0e061bac01d803d02c2000400280070eca1d7407280ed012a104201ec361007a0fcc35d87070e12104c27d85b712721b6c2828659023e11842b8804d16ca169201ec72b05e60ae404f811f0db224c449c85d3157a131c28287d10d6a196453c80e50b4e16fc3c785bb03be18cc2a0403b8dde1cac04d8161007a00ec3b28761157e0b0c15e409b87ce044c04d86b70f51174e49c865a8967122c2e9404b81961cac1db83e70226012c0c281890d6e12cc1f9870712722e9c32d84f50f2112ce06586b70e560f9c08987ab0cb61d3c3ab86c1023a08fc3f287e90ffa12cc38047ab81961cac1f3811309ea13fc3c8c7010b42166c3b846b78e560bcc35b878f0b26081c193831f0c4a0d0c1b6846310ca1f244308265093629e430980110ee91dc6179861106ca23bc4848aa311f2193c50147018e560bcc3e187a90ffa072c2c746b78e560af43b846119052207c412881d0c9e1a4c50142bd85e60d94319885c8097032c39582f306ba0edc0258a590eca1db43c883650e4e1e342cd87608097033c065835d076e0f9c089809b0c221ea402582bd157e0ef407c86b70e011ea639587c3100e1f943b1864f0936025c2458b448c23026c065872b05e60edc3c7820715820c7c312834306de18441b6478f90161c9c41147718f8a20843b8880a807f00fc021824e8c2309743e4876f0c21163e3e187e90fca29e43cf817d00fa29ba299c3430a65102e3288a2884770bcc00980e517ae163c1d8417f97ae01f411d412d801601e4109812c803b025409e8141003a002c0bf83d2859f073c1bb85a908160ea41be82cf0f951e0e5228a188cdb0d443c14645908210dc41d439b8736191433685db0dae29e43e2478380ca270a3bdc2f1068a29f2324c649072e19ba3b8c2f90c7e083c1a18aac89f713ec2db417380e605cc456474989fe1d3a3a1c09516861002311c5dd0c451cfe0758219064913c610684f08e570e4c1ca87c48307060c05c84288e4f0d0c48b472186862aea237c3430e1e0c84191898f17d2041c0188afa867b19241cb82f306da2ecc31e8343067a0c84191898f17d200c405f846e8e1f0d0c19c433d86920d0c012833c837b135c21d40c7818e06f2385c01100362bea37dc327009f013c4c546f78c7618f441f416782ce1f1a35ec8090b261af227cc34505e218f41d684f91371014e15f805280e3119c0384315862a1f2208dc3e7023501c604780708053066401445c797d2205a094c2fb0251036e00580da842302545f240278422009a033c23700cd0ec61cc85c682db) (ReplayFast.packedGroup 6 0xd863cf882486af14040a9432d8dca1b8c36d87070d72047a184c3091049048600083b7065a048443d89b510ed04861db800102422114166c9b51081048617c800100760edc09083b705f221a4000834f100a11ac5ef870f0e3e232418681070ef20b342788bdc869f168c2cd88bf121a2b8c48342db90c20edc00082db06590486346863d072e1a1c342866b0d620482196c03b11ea20ec438868d0c7a0e5c17982890d6219a421e85c904e90b6e1db800103f600ec4248001076e218c415868d0c7a0e5c343868505121ac429785f50ab21462090c52f0bea294c0908518857b1a1c34286b10a5e17d410d41fb807610b450188f5107623cc438863d072e1ac433482890b9204fe28482748077190c327887a800300ec00080d98012211a01dc0090caa000401d864f00f604fc41a883d105a0ee41dd81b309fe196c3aa87370a861d4c33883570eae1b040fd80a10b6e12f421480d908820e54361811c819f161460d403b801200ea04bc4a905b6188a01dc001027e033c089803b056e0f4201dc001027e20f427f81b3076e00ec1be874f0a4221042fb868a8077000409f883d0ed220d43b580cf0caa0edc416803b05f20ddc1c480d3109e0dbc3e384df012e02540a28141106e0b6c3ac84a90bba01c4455413f8012000406783b7027e193c4168661057a0c5e15b8842857b19343258837062e20ea09fc001027e210c06782b78b42164c2cf88410fce20fc41986450f9d099e26b832c827f00041db8693140620ea067c001010300244154001876e00040408631027e236c43e837d07720eec0678864827f02043128631076e1934325813f056e164c13385a10b3e200453787ff0fe629fc2f187e484cf18241a1833901ea155413342b7827e0204325864d0c4a18b42c98a1910ba202c10a85e30af104fe00083b7069e04fc43c837d07720eec15b8860827f0d3c1db8361027e0ee41dd82bc86c30204316800110920df442d81b309fe2e9c42f87530eaa17dc3388737097a150c2208859050a21421a7c0810c4a18c43168001076e0d841a78411070e23ca208c64b0c9a00442668818870f21e43308387100621a4089851100ce06ec1de8c0f050a242a1dec60112150e1e43483430e3e1c3c07a81070aaa11941c387df01da0c921a7c081076e192c3268001042e09d41a782170cc20596252834f06fa0dc4349863110d2192c0898511060214b433d8165067e03d43fd806703420e5432c85bb0c310e563ab870d0d820fcc11f811c82cb144453b81650fca019c0dd82a716710dc6318872711e1085e349864b0c9a14a434485f7042e041c1b88011099a1d2a1b8c6930a521a242fb821701ea155418b87d082131a4c29486890bf617dc10b869d020e0424325864d06861c7c1668747046e0c5c232849717b90d3e43885e90d2614a418b8689069e1f2a1b0c86101020edc42c864b0c9a28643498529062e1a243e4834f8bee155407a8216862f1a4c2948689060217dc020821686031294288830082cb177428e816486031a242ad85fb037505961d58164858706ec2888936842f14a431789ff069d020600083b70102236c43e837d07720eec43282f1019f077c480890f036613fc0fd8ba70e4e16dc3ab8807019e1c343608b67047e112a040c655076e0f9c04082f1027e0df41dc83bb042e0af435486870a4206140d98748857b0df430482b785e206145d381b309fe07ec3ab87530eaa1d3c36086710e6e12440d284bd0a8611d422080a114f50866345890b043217f428585110d590ab6072829684330bc448587270856200c0dd8066842f085c10c82f111e223cc393829d8b421fea10cc2170a520bc432e82190b42167c2c9826710021fcc3ff87e5036a135c196863f088d099e178872706861e3c2af891a84330bc4485872717da200c31f8c0f104a2c1426b832d088d085e3498a030d0a17dc478413f800221aa01dc1b303f60a8409f807f00762e9a0fdcb710e0e24e45d3413f89fe06cc52c85d30e0e1ccc15b8b7081131a4c34386850a5a2fe2040c655076e0f9c044808106fa216c0d984ff0e9e217c29086870d1617dc354408990b20edc50185290d261a2c430859310ba18fc40585a10fd2021e430885f0b3e17f44b48851084e135c21b878281032124000c00111b6193c22f845d08b202240438081076e07ec46581b315ee1ccc49c8ba70d920ddc3e981af027d07ee46d88c70c9e117c22e84590112021c04085290d1604fc0fd8a110fa604dc0d4838901aa141c0a986e70eaa13220fdc77f05e60e5453c8a3f06de0db409e82b10b6a02640dd846300e62cd42a48712809b13bc4b7400185e600041bb8389009a189432788290fc6025402b874101ca12641b28909040e07ae2cd880680af03b40fd404d80020e241bb82f3076e0dbc1b6804d0f3a20a43f1846304ca097453c8a3f027a1d04497809901da01e4109812d1226167c02b88c0809b0004026806f87121f42026c04d00020e241bb83b700de06be179836d04ca118c1b7813d147e29e427f853b0caa0f9c0d18365035e084c008831f025a1aa4343852116d21ccc49c891907ca195c1a187f0835f0bcc1b28463147e1dd43a2859b09161cf41a1831e83470bcc076854110d2096414b8afb066e0c742cd85930d961cf4299838080af015c180412d8bba04b2037c2f3076e)) (q (ReplayFast.packedGroup 6 0x5c417881830366077c3f180d50a02000c332846f100e0cb41ab8137176621f41dc8152800700140ef83e7030614ec08981d702e20bc40008915076e192413d800283bf04fc1f38005030614ec3538171000224540ed83af16fe19bc286892f000a0edc47b8001122a076c17883af08de201c48785f317fd060e0b882f1000a0edc0ef890082ab1f8c5f183af0cdd04fe09f80050002245431e800501b104fe00280d9000a000448a81db076e055409f887d030602de1bb837b016d060e00283b7000224540b882f1030607ec403827b8e4e243a0fdc5a114ae244a0c1c005076e000448a81db02aa04fc43e83b9120206cc46d86690cce0ebc27a87e302a7054c3968a0c82a703543608153023d05560028001122a0edc0ed817111ee055454682f108de19ac35888070a1224bc2d085c9122505560028001122a076c546866882a703540d486c10dd21a440a98155013a060a0b8c00510c904fe1798bb3072e0b8c0a286b10cd2091449741398a1e17944db40cf8d1a09da00ec82510061b3c00e4005801200141db81fb10560b3418b405d86ba168435e805c800b00140b880cf05e60bc41a78848819f05c41db8001000a07ec09f863d03b60ddc089827b0272104c47687d706f6258c438881d0a422ecc1a484630d16030406380ff019e0cfa20ec37b0fa1104e13d83b7000a0ddc0fd81db0c7a11bc15583e186ee076c31e846f06221a34209427b82e2001413d834f86f61f2213dc86b10b20edc00281fb000204fc0b883b703b60b8c346837706da0d3c2cf859304f620544118821086e299c2b080250b1105c61db800503f60ddc0b882f110160d3c304827a82e318f40ed83b707c221a41b0841d02e110861a482aa883b0f8431e81db08de0aac0ed863d08de21a41b0841390060216412859b010a1b321f0c63d03b6202c3b7836104f7218442f85a1123215841f087e8838f18f42d08593100209ec3ff81c703610cee401838707ca0cec159413f83b61a3c50281b9027e1f5c1bd8870859f166c1678906877708544bd42db8b4616842cd88bf05b62442194c5990bbe2432123c5931221041e12381068627176428a89b686231a1433584e706131ac433485ad05650b8e31e839706510af635885c30cd10ace23982bc83db0eb44bf41b98c7a0ebc0dc403b83da005c5e54005876e07ec002883b10b200ec0b8c8f30b421fec1a4881c820f1a3c0dc403b85e221a431e81db0d1a1a1c34285210bea00ec3eb810711da04e44b141078d1a2eb413a85d90a1e26da01dc63d075e0d82002c1fb0076001441582b7076e0b344214005876e076c5028005030a0bc40b8810682db0ebc31e821506ca12640b68258820f0edc0c2810705571684570427b8b2620043ff833b0b9a15845c982bc830b18242d087e91016217c3598918823328142d087e90c7a053c1d7827b023218d431b828b06220c4c0c28609022619bc21182e3143214bc2798587099e1354270844d089215f401b80790bd5046608c81858ab2167c42885bd10bd04661d7814f140a16843f486090c7a044c337842305c62864297849f096a2e4c27981430b0e0acc26784d5064e13842c1844d0a82180c0f682ab049d001631e83b703b6281400281b314360ebc08c4005876e0ee41dd834f020e0bc443481db140a0d7400083e702260c240eb800309ea00141d686650d0e148409c853f103d04e60c28732800b13d41a781070c7a076c08c84130d1a1e5446a87df10060354002832d02c2054c39881390306148c34887350a7d104e50286b109ce1462184c2f10c7a0ebc1b08309072a11c4286852f096a2e4c001866f09e6055c0a183270aea079c2f583d180ae2bea1cac63d06120bc415e838790062fb4607890b0ac617f414243618d1a2dfc144868509ce17d415ec0190e1504665028083057a23f2083c2f110d218f40ed8a050e1e0d0c38f846f01ea041c57d83af041a0c9406581190db2061649887d105e228340c2434f90c226d442f42db93f2241a14cc34f122107ee0008845076e07ec000886311ea0edc4888299069e201214cc2f1024107ee43182f10b422014090c727121900ee090803b03570adc415403b8242000401d887b00b716843f58451109100ee0908001076e044c02d803b11ea2ecc060833d053900ee0fd82f3076e00ec0b8c1b3030900ee000803b02e20edc1cb863d05e611bc5d98137034e06ac06a8386835716841cb863d0f86126c25941a78b421ff20b8c001076e06ac179836d0c120f9c35485a10d0a20142da82b10e4e180a02dc12103f60bcc000803b076e0f9c08982db072e0db40d381a90366286c24d829903c605c4392835900b50a661cb863d05e60c9c14c881e834f048416d83b700020bcc1cb8bb307ce044c1b0835900b6069c05f80310b42128a1b0c12105b60edc5d9813703f60d8406a885b070f0d5c372867114190d8611b83b70c7a0e5c13d87c909360acc22742db8002218a0fdc00100760edc09f8a030a5207ec347868b03560bcc304836d0b6a0ac430187270b42201209fc2f311ea1a3c31e83970d6219a4335836d0b6204fa0fdc001076e00ec501868f10c504861db800103f600ec16d81211222210c47988790c7a0e5c179846f10060bcc4348bb3026e23f40d983610fbe0354196835686c30bcc1cb863d09360c241b08a790e15) (ReplayFast.packedGroup 6 0x41e08384d4830712d42d5852903be13cc21d8bd9028d04ee42c80450306076c089813a830706a400080f110c505be2e488a6827304e441241198bb213f2083c1bd099d03c62a583ec819b135c0b740458012011406680f10d1a06ac42140f1819a041c15b8107019a03c43e3804503b6210c18980b3907621042fb80b307f60ffc41b8229168d041e066882a81e303343e38107008903363e880f1008a076c08983af02320bc40dc868d038a16840eb81830b2608643ff8801038e1584066421985e20d0c1aa89b3131e0a5a0e2c68d05e20ebc118823711e60f9419d890b0ac22e4a0dcc11905e201141d781db149219a435883110a1a0acc1ee83090b5e1a0c31c8535096e06e42d081d706fe0d0c5e183208373292428682f1075e0c441ee83090d0614d433486b1056617241188797046e0e5208cc04503b606e40e2885910be167c2c9885d02321584428867705090716346886083730ebc0ed8a490cd21ac428681b90b26076c15e8860837314342bd850d0de60712078c0450d1e06e43e84045808a03c4004884481e30114078816482db14c434340f182da0114078415582aa2cdc42a40f181e2085e004831681e308440048693000203c436384ab0b762ca415c83eb0e0e24e432c40f19066168c3f3883b045203c2108c0091081077e349860683431a4c255852905c905b6022808082cb050c084c0091079030e0a0858b0475021e32782f30d061a1c2fd8a09037605b2023c2f30f0e025402b875101ca0ec424d83d70375011602380870f021f4406183ab103a16840a182f115fa2c143498529008a085c34340c38756030c17883e7160a06d42c9834310422eec411820f061d030e0a18afd03ae1a4c06181df161214a4340892b0ff5030e34982f1022604243fd837106861c9c1e18687067217d4296810d01862efc31c820f0ad904263498bad03ae14a450183010c96042453740878f920eac4054047810e011c3f082f1022a059447a416d82da05c6285893682cb168414c411588d620144d984f10641011e023808680cf28fc57d40478286011c1d3811500cd050e00082a280cf0e9c3fe4047808e1f42029c2f10421011e08981430d26060c29481650b42011c3cb81710431011e00085a10a521a4c089862f0c9e014c20880670342154c26780f516c6011c60783e508a6242a10cc2f110d214a40b285a10226086429481650b4216520b2c2f1046205941a189b30397122c190416585e21f942c987ff100208542b086fb04ce0c820a1c001022605940c181cb07b60f540a185a10f2e06ec0b8805300cd05c611b83d507b60f741788b090376019c0b8850b070e0aca0a1c3d507b60f7417881d7161206ec0a181710c9a192c4ca8a6f0423081c10e41d785e208420a1c5290d060f541ed83dd05e22c240dd817104be0acc30184b50a16075c5c98ad115f2156c0a185610836029c056848b085e03b401b425f85e216d42d98639096e122c1908327065607c412c417188ce05c2118c80306860d544c78380839714a41788001022621a450186890c9e072c02980670b420ef40dd405389ea144432d841100a61d5a0e5ca030c9614a43448bad05e221a40e5860303761c9c53787191006156c2c982310ffd072e1788601056a0cdc1a188008307060c14e88f282cb0bc4000811302ca0f6c0e581df008a1e1c58481bb058624dc285816d0c9609d2022c25f0082011426984d71615097e1ed8b09037612c416189370aba142c26b816d0c96133400c80110b461cba0efc2f103be08465e083430ec5077e1ed8b09037624dc285816d0c9619f4495871883970f541ed85290d021e1c58481bb0962060c3fd806709ea196c3ab870d07d60ae4310418386860d542f789b30bf105961788869175a059434483010d0e17dc2fa8011099a00643a54165975a0bc443485290a5a060c0b28685011217d40e5817104e90596325816504e9060e178864f109e28fc025826107a105c628880751359056640587c905e60c540b8408790c6060c00083e702260a8c42c87c910b614a434988610b2621744058215093205641ac80870b3e217c42884d71339060e43180010546216c0c1800103be18b4318864d0c9609ec33e867f0ede1f2450c825f0cb216ec15688610b262174405821105050ab60aa84a5036e187a12fc5110eae097c386848307c60fb213dc1df0c961934318862d10b21dbc3e48a190a520c04430859310ba202c10882150bc609ea141c21504f70eec4c5425f8e9a1d5c141870d06c62a0c1f641df8226216409dc85f0b5604ec2a241d7896a2f120c1c8490002218c0c182a310b5060e42c87c905e614a4469880b0c0a05c604a805713661dd20b6c6830bea0acc0aac5110de904fe0dd89370a160b0c2fa838a826f03d436d8690800b0ebc001c2f106aa0d0c0728bb9064100060008005122a000c31e80d88007001406c813f0002001448a80030cc623dc0ed83b703f6201c0b882f108dd000e00280d9076e0014000891503b6000c09b853b06ee19bc47b817105e211bc4038155029e0dec43e8829087a14642428bfd042a16020aac005076e23dc000891503b605c4178837708de201c41481538b361f8c3ce890906ca05b44c682ac826f0ddc337890102aa1424287837b125e21f412f8828800704fc00288f7000224540ed88db076e)))) (q (q (ReplayFast.packedGroup 6 0x94023809500ae030c57d80030082010c16b803e808f000c05c82f306ee044c03680470a22142c03a82b280db14ec179837707ce0c8c1ac803987aa00e2023c00301720bcc1bb83e7022603b40728afb008e012c1ea83590642078c0f380c706e5012e1b68a7903de2f2a023c003017203b417980e515f6053c1bb83e70226011c1ea803e808f14a402381bb11a6280c1b6836f0d2609a409e815d05ce0acc04c84a700d900fe1bb8158804b0bcc0018377007e1a4c02580b9004a1444285854d0aa20acc03a83270646083c1068249086a115c12b407585e603b4072815f0e362bea025c14f00060ddc029809e804b000c1bb80b9007e20741798529004a011c0dd80cd1412253c04c404787ae0db4158868a804b14a4469869305e600941eb8677141206ec02382b300960c9c0bb820d03fa096a025c2f301da03942188afb03fa09a42b585b90afa0bba023c2f3094e01d40be817901da03941b38afb03fa263c023856503fe07c412180b4804b14a4469836d06de1a2c1588025027a16d42ff81bb01320acc301800f094e01d417f8557098a2b0c023c2ef0866123201fc2f300060ddc01f85110a160acc02382071582057c2054047800600fc40e850b05e6144415983770a521a0c2d985b50c720dcc25b815f064e081c05c8bc2807f00fc0018377010e011c179800306ee012c1ea8858810f053c50183d5010e027e18a8a0e810f280c1eb85290d06234c1798377017206ec504855b15f2129c05382b302fa16cc07680e50c722f0c04f403f85e6000c1bb8087012a081c5078ac101860b5401f8258810f02cc1798377009602e450480870d0224aa063c0c70c7102e6009800b002a1cea059c23706ee14a44698087166e004c005801508e6122c309873a81131b3c36b85c910490156267844909a900de04a8a3f06da0dbc232825d027a05d41e940358d1a1b52015c0950ed628fc1b68a7906de1d6412e8265106e04f403c809905a60f4c24084871026055c010c055041200da001c02101b20084001863f121200842cd8807121e000c43288f70b3227c44604003804203640108089100e000c48a81db00021684489890f11ee00ac48081b303f60fb424987e30b460ebc4608b7f0cde17cc0ad402b8042000c48a8089100e168447b890f10ca244c0ed879d0d320464059802b006a2422044c02100062454000808905e200143f181a907da243c38481370e4102ce010879d121e23dc01585991181000e0108003100e166c48480b301b100ae25584d7086e12e43fb8455024600ac20a40b381120bc40108003100e168448980f10fc61e7441483ab00ae085437085a909321052001c02101b2008407887e301122adc001408980422192041c4e117ed0086004802080a3243431e8840808b240c31f884080430114010883b010618fc47780510b2623ca028c045004223c40a188ed0f0e014431286930112166408b8091116a28cc28e881c813b1bdc3cd8844810720ec31e88f480a32164022c0830042011402880091086211431d8593107d020e004808300a2011401086250ed62114346882b01662fec2ec84a916a62102041c045004218942d5821080a301140408217008a0204028816480ff18a40834045804218f431f8045120e091c010863d008a18fc4838627121a17dc1944045804218fc022807f02860e4447e407f8042011431f85290106246a022c0210c7e189c022814311f223ec2cc85c515a501160228051804218a431285290b56041c07880210c4a1a4c51185fb0a5216ac020869d0fba06ec0b88154808b008431e805110b614a402280210c7e01fc041c2570c5213da03fc045004218fc48d4045804218f4028885b004218f431285ab121a008431286290b5603c402240518286218a022c6931446280c2fd804509ae068426881bb0fa101162fd85290d2610ec26a80410332026409f87d08077259c1f64021808a03540d48001004203c400483ed0e0e1c2424989310db61304348811f01ea110c01d807f00a223ec41e808305e21c840d3407f8d1e243447a88bf09ae275201dc8630d1e216a010c04503520004010803b00120fb438484930db6069c41e88fb10b61a44114834305e2249201dc045004201440ed803b00fe1c1c384849312521b6c3c5869101ea02e404e89b5022e0f6c1ea8873151220f417887210ffa1d9c45b8a330a3a207a05cc021008a01fc249885a807706a4000803b11f90276022807f092623ea03fc045035200041f6405181e206a400088ff0077124c1f64021808a03540d48001007616841f687070e121b8c49886db098211dc348811f0042167c2c984250e221c5c36886c500a201fc04e80f90172054201dc13b035600ec47981db008a053c2948a050d060f741ea890b0bfa04e43568509096a13cc0a382fd17b2160c5c9403b8356076c09d8045029e046406e8183136a17dc1ed83d50d06149c13a85c90ace05bc33486670d8e151c21c861f0b2209cc197803b04d5060e022814f027606ac0ed88f101bb04642948a05166e060c15980190036004431b833101b9060e50283d507ba060a0d5c04501e204ec48881ab11ea03c4326864b0c8e1e6429481b90bee1a24584854f104d06e6078890c835701140788911035623d2044cb09011106ae02280f10b562432078c1a9000203c20c1c5090305) (q (ReplayFast.packedGroup 6 0x1be10a830680db12bc31040678c4a18ac1e08b4a80bb0cdc56c8b0880b708840c04007871200fc5b882a10a0606cc36480f30eae1d5424881890d821cdc0d285430142183c37681610116168c3988723000d00fe38389390d9100f61078254807307840f28336806f0bc41a08336805f193c01e8374804308a448b86350b1900762e7830a800b0bf41b540038b82238a000c001003a0362000c01d00060ddc1f3800110fa0df41bd891510521f8c0ed863d005e037c01082f1000a201c0ed8152805f0074000887d00060df448a81db0c7a02dc29d80f710520ddc1bd87e30a262a9c4f64001803a000c000802f0fc606a41c480d5122a20a401b890109260fc40108349100e283439686c1047e047a01bc01d000600bc3f18389122a18f441489f706ee287448985a1100e0d24010402f803a000c1bb8829012a00840128401121207ac015c3430589009607680e50e810086432801d80060f9c00e80250042046c0b340218006007401289710042076c1bb863d006a000c20e805b10f1009600e8003004a0084015886b06f20172015c0030042007401280c503b600ac1bc876b10861a342ed82770a2a143441b85f5166e1a140ce851d0c3500ae00e886a804b008400183770c7a00ac01285a10842053c3f2834306aa263c07686a4804b008400183770c7a00ac0ed8025010a08c2015c08100420614010800306ee18f40ed802e803b00fc01081db006e0be4001837707aa21a400e810f005600e400482b680571be417c83d506de1a3434384ef032e013404c8097051d007601f803707aa0be401081db00060ddc00e85a100ce002401587e680cf00fc02ac009101100760018377006e0be41ea8a79007e00840ed836f10d2022402a863b00ce137c03680cf07ca0072036c4f50a2a20dc356865f03e60cd2033c37714f2053c412868d07361a1428a85f5132901561bb82f907aa29e451f83610cde209428a84df0e1500fe089800306ee00840ed803707aa0154155803e80ab18f417c836f08de030419e403f80060ddc01081db006e0be41ea863d06221a341f088f28073210c1c287de806f02040108185004218f40ed800306ee202c01a8860804b0ddc012402f90c20a2434686d2804b0a24346850d011219a2010c00306ee0084327807b004a21ec1bd87e10c4a18c408a864d0c96191c31682da804b0084327802f000500860018021004a00dc43d837b0fc100de1c4837d0f95009600183e700422b141bb8001022600dc42287e10352209c01c83d50df2284401f88050b42244401288ff09260fc415c890d07aa0bcc3cc85f703a609f439c8197051e1afc1998098807f21141ea82f3024100e60108863006f01bc001402587aa118c3498a030d0a17dc07f4021804200dc001807b004a073c0a78377007220142d082cf122100e63cc82f10226081c1a18bbb063e0ea411085ef174608f201bc003004200be1be886a804b0084431800306fa2122010c00900060ddc012802101a61dac3208095005e034404085a107aa1bc44908843147e04cc3ac402f805e0086012862b00060ddc31f803900420f54378803f0f3e00dc02a88051482165c09683f480ab18fc01f8037115e053c1ea800306ee06ba01fc07d006f000c1bb83d5147e1bc40a78343092a1c7c0d1831e80430094010863f128100864058039004a00dc43183d907ae081c04a863f0c5218ac313800306ee044c42d876f09fe02641698073115622b42dd85b106ce00fc02389890912138c2f38021019203d4088869b03661b64399811d0a86111442f8aed10a10086314810b0eea0084217805510b100fe0a78572806f18ac001837706da099412e8a11027a29e451f8095029e1dbc2a087751432026403c8021090e00da01cc0250c7e18ac0a7800306ee00fc01c80950186019c37c83d50f3e21a453c81bb124201b40be85110e32166c1d9406d80060ddc37883d5029e068a033c00306ee030c04a83e70226130c5a282130ee900e629d8003022600e4405403f804a18ac0a7800306ee00fc04a820700ce0d0c1ea89170d460c7a033c03f040e000c1bb806700da0f5c1ec876f00e101d6294807e80e302640dd82d302e501b6012803f00060ddc06180950a7618ac0a7836d14f20974132809a80cf000c1bb80c3012a130a025c1dd0bcd00fe012800306ee044c4058343087e0f543788a3f0e3e0434294862b176e0db2012c35d00060ddc1f38113004a034c3b58095007e03441ad85a11086020417c86f907aa213c378879f061a28fc53c851d0eb220dc2548071057500fe012802f8006034c1bb802f00560be4040402f87aa0202012c02505e6000c1bb802f00ae02541f38113007e012c191835907aa21a4033404b805e0bcc001837700ae02540728afb0082010c16b876e807f000c1bb814f046e081c2278a0e805f000c05c82f306ee0f9c089803f009602ec191835907aa213c3788a3f14f2078c57d85ff005e1a14354806d02fa11a428b898904da11fc152406d8bfe076404880b1015e09b4122861c809700fc02583d51015012e00180e501da1cec179837707ce044c1b6804b03c607bc1908359015604a201fc00301720bcc1bb803f064e07f424a8141147e0dcc1eb8a09008e11a4136404782f602940bb403f80060ddc07680e50e76263c1a1880a804b0bcc0a7800306ee) (ReplayFast.packedGroup 6 0x29dc12740f98c9a048a042c83d08062382033c1391112207c1c782d1006a1954004883d040e0bcc1a68a5b153618940338085011e03e42078405078a1a840968a25116d03e609c8889103e0b441c78009107a0bcc1a6820714b618940338085015226aa076c81f027222240a782d1001220f41038369069a1c9407681e9049903b640f813911120e941a6820706d2053c39289dd0c4e03b407d807503e1011e02380f902ed04e609c87b7001220f4476885b05e2041407741538c7e025a0a8c2fd058d03c6024807501e1051e02881f082870054078413f80621a1209dc02701f70bd417b877c806b002441e88ff103e0eb407d87fd0c7a238448081db006a14e209bc34505e21cfa09ac0310d0503ee004883d11fe04d407d8009107a0d4447f863d131e261409b82e8826b04d444487b702730004470413791fe002441e863d01d60b7209ac85b001220f447f83a30c7a014c40f4123821605b404c410d8d0a1a0c30d826f033a0434154810f07bd003e007805f0f6103de1f3882513020e9409140af88120a9c0c680af0131024e0048842810b03dc04c80930809002e005808480bb002c02e413380160a32096c00b03b9034e00580d28207002c08141298016185a05ac00b0169049e00589928247002c5cf41218016261a08fc00b031504760058b8c8237002c2f6411980162de208bc00b1541045600584148227002c20c4111801606da087c00b161104360058a088217002c4f141078016147207fc00b146903e600589d281ef002c4d140998016026207ac00910860bc443040038006239a03ec0010ebd003e03e800e81e728e400740f19136003a010c021001d03be390800e81bf1c9c00740dd922e003a06dc7cf001d03660fa800e81ab2eac00740d38a4a003a068c127001d033e4b0800e819b04d400740c789ca003a062c947001d030e29b800e8183274400740bb96a6003a05cc0db001d02de46e800e816b0b2c00740b39462003a058cb9d001d02ae5a4800e814317cc007409f94fe003a04bc1b1001d022e493800e81132bc4007408794ce003a041c22f001d01ee113800e80eb088c0074051845a003a027c437001d012e300800e809315a400740458452003a021c591001d01062c6800e807b162400740318bee003a00ac561001d004e48f800e8017002c01e80308017005400580130ee61dbc02180410ebe00043ad895b006100f63b7800b05160d045e0403180121daa017c2c90a3d00b617e81cc801f003c1084017863e0c8431a804e801f217c478802f068200c4002808705e200bc1a08031067200dc00b822b0d3a003c3ee83a10392171c411400f806200bc01e8017001e0d04002814f01de012418f4017805a00bc0188037060a005c022862504660ad42c9890f12161a54342402d805e0d040188005006e0c1400b80510c7e18f43148625007a0bc43c9871f044a1d2c03d831b0d4603b4016807506721a744648993080a075438f800514c229942568149009a09b4233808300960a6a03dc02f06820c1400b8051156a2b1c3ee838d00eb022443b4031805e0f2c4874017805e01d40178341002e21dc1df8a5b000a00c401c874a802f00f43dd88e5005e005c351807b06be0e8c32e890c8113239401e865d0f7501ee00b802f06820c64018874b000a2a441e3823300a6208a00bc03d005e0d0400b800f01de0e844ee882280eb061c024c39f104500f6017807b121d00be446802f11f6243c47280010f7600f4478810500e900f644688e500021eec487802f11f600f4478810509b214a426980490875016e0718b1e807b223447280010f760d1448782f1007a03a419280970162021a01ec05b007a0e4c411403d80b600f41da405b911a239400080a10f7500f6472888d00021eec1a2890f05e200f440080b1181607e40b5874b0aca23c45c989a5040900f644688e500021eec1a2890f05e2073436f8207011e017c16f805b0e9500be446890f005e022405582f1068a02c410f8822805f22340448345005e1f74074808b100202c404382f101660c92017c90d111a02d4400802f040e208a017c88d121a02d440082f1039a017c04783451776053c04f8793005e038c16f80fd063e1894314843f019204ac1da814b031611c4277803d0c061a0a017c88d121a0d140d683890a0602d440082f1039a053c05b809f0e9603ac0b5831f0c4a2ebc1da83d5005e013434340b78e3e026c1db82b9127a0fba05ac50307120d141788237181602c431f81f9064a032c2db88e4813f027c4724007800e00fc13c40ab8692208a04fc0ab013e24341d68822813f027c44680010f760bc40e6805f0a76195435482e1104600f61a2803d1206081c33686cb0495027e44680010f760d141788801013e02c404380b302d61d2c60585650d5e208a059c63f181502c61a282f1002e03f40b183388157223400087bb0a76028431e80ab0d51025e074809703fa08343a540ab8c7e00043dd82f1181620040e682e1015600ac41140ab863a03ac071809b0e9502861a282f106420c8c4c2803101421d2c400898d1815028636f81fd0e95021e0438822813f0654400409b86960bec110839d0399025e1a580fd05fa05a40e6408b89ba208a044c8e500021eea043c21304021d2a042cb0908f101fe032825080fb139448b407b87961dea038c0091075))) (q (q (ReplayFast.packedGroup 6 0x56c02280b680730b64002401f85a2001200bc63f002d0016405804d000a0d0402a400580aa001440a8043003e04fc032401f800a166440a4005903a0224021804d000a00e439d804f016a1f9404583370672020c34e85a1003e2092045c2f100a902261fe804c808701341fe804300a901ae057840680870134021835f0c4a18fc4108829009a04a434a85931049010e17880430f4629f440e404385e20ce402680ad104e206c18287150a0e0ddc17880df066e1f9404188290b42209434a803100d61a240218521053d01ae01880ff03361a22014c0450051013640d804d02aa01ac01087e480d7166c414881d01a22082026c815009a01962d187e480bf26140e5404d80420552021c08b009a1032014c34707921ec40938ad6803f12bc00f400d868a0bc40984007868a04041788339068a001c403800d02020bc406a88f7060602cc46080290c7e1674484400d801a0d140038101011e0bc45ea8997008602fc5d480510225010e1a2800702020bc419c8bd50c5200a40288302801b0d140038101011e0bc400680e3008604ac09780bf00d5010e047899680430d2c01081051352010c0228a910172105a021c0090042041404484d500ca0d2c02f88470d020114021863514d10226010863706960114534406580ca008203fc009107d019608280c280bf0bc4077405d801220ba010c02111ee073402f80ca80430d2c17e82fb0ea202f402e843911ee0d2c087802080bb23dc02e8065039a0bf417d8751039a18d4007834b008a022403f80c704120baa032c06501970d2c02280cb04a5017647b834b01a6011402e40d391ee18d407940cb85a6207205ecbaf1039016602c8b4c801f034c00740bb8246042404c40a38f7a000447340a181761862046c347008a1b72031c0a1100d009604687c1004a0004475402590ca0bc41a1808d112602f407383a111d618f431f811b122a24245498ab501960094072896d00c61c7c11080fb11820fdc1fc824b083e028c54c848f0116048441440bd912602f448a80f110ca0d0c17883bf01b902f6449886505e2023431e83a305da061c05e80ee81e31f8c078887c81f71ec458e811c81e302343e0865d11d5039e1d0834d02c2263c5dc8025156902fe26d88f6815b18f40a6408d86a2219402288f705e229a2023c63f06a204ea001c003005f002441c402b8aee11f430c400785e214aa001c81b000e16ec00188e912e60eb4015400390ae000c1cf834102b2011c4754003800e16ec01680070b76215c001805711d600bc45980798b461fe203bc439007900be018802f021a193432586aa80af081c1a1804505aa0932023c3cb0322045c2034007800e015c02388e680af015c3fc800711d600c45b94057846e02ac5f8405385360a4c052818f00ad011e2d085930ff2238c1038152805b18fc10a809680572a543344007800e23a42f088e30bb60232003c0070bae239c42b802b0c7e08541a18053050e0114126402b8b421fe2003c00711ce164c471400790ae01e447188eb0c9a00b444280070faa0eac2cd87f9005603c45a1402d873e04e2003c04710de0e0c42b88eb0cb21d5c3868bf100f2081c16a8007005a1eca003c64d000e01dc05681f6808f011c475407787122a3a023c04700ee0f5442b40778c9e1a1a026c0fb02160262023c8eb01ce1a041c9864f05e60dbc0268675028a0e4c32782f306de13bc1b682650d56065c12e809900ee118c05f81490ebe011c5a1813d090a2aba05fc3930c9e0bcc1b784ef017e013408f888502821f5442b846d0f66001c05388de828b081c5f8413d8726011c24d84890ebe084c14d411f878a019c5f840e7979e215a05fc8e912e619a435885d10d5501363a18401017e013204dca9503d9025600a820f0c7e17c44ae898a80f317742e586aa80af0abc04c402d81360d2c12a805900be00b43af4047812a0e641798b43008e039c0bf875f0426015c23d80790c4a04f40a2811f05360a44243825d050202a404c411f82222d2c08f414587321aac3c2872902220a42073c09502ee05f40a080e6808f194c0a2804681432ff428d8015001221942d1884711ee0bc4460863f010e013c05089f900a224bc0ab8bd9140e1d020b0c3a11365057e178863882bb0afc1f9415b81b601145488438829b0e8c1af4121812a048420283c90f6201cc14882630bce119c244814c82b3102420783c9022d05360a6817882af13ac27641558f460004407413f841e25e2031c34305e207f4110871f17aa1ec40938063049504ee10782de82730d04094413387ce04ca007c353001d04b629d86a880271574009412383a2004a085c1d5002504260df801281f7070400940f989b2004a076c4b1002502ee2558012815b149c00940a78a52004a048c6930025022e34f8012810b1a3c00940358d2e004a017c4a10175004e01787fd0a72002441e802f103e02ac457400f801e004a017c02f11fa0e4401a80ed0fb204e44448085103e082c1b4834d153e18fc5ac813a805f207c0178207021100be09c8889005e0d34084402f8116023c048802f11f204b42cc88b68117240440f808b0b96177410d864d0272222434a810b027d022e48081391112207c168808a80cf0b441cf8934805f240409c88890d2a019c40f82d10416175c58083e9005e186c23e85f5043603e405380ad052a) (ReplayFast.packedGroup 6 0x18e042800080bf056c000405b80f2000202bc0cf0001014e06d8000802b00540004017802e0002026c0970001007600e800080872634000403981620002013c027000100de50f800080532a6c00040218afa000200fc0d10001006e0578000803318fc0004013908616843f3400d800201541a38042800702ac000c0030b3600040068021012601bc00587e8801b0084004804d000e0002005c0cd003e0d3405c8067081e029c0618053014a02a403285b100b5001e0188039000d0006006800b000201aa005c00d0016000c00c8029005e166407787a701ea2142006c00b003200a402e80571095002e005800d0035002e4a08013000600343d0802f068a002c178805f0c521fec2cc80b30fe500860018593017900662c9800280271fb4006c59b0005001e049806d16720312001c07f10ba001c001888b0126027c03883e50ffd001e001888b0172000c445885d013e00da001c09d07ce000c00c8021120a217400680610146141c43a80630eae1c3402b800711de1dec1db80c10472026404180bb01da03e4009400d87ce006442e834501f6003418f80e30e8a23bc08280d4801b000c04e800d0a0e0f9c00c885d068a03ec1788021120a033406580070e8a038c4c2847901fa189431483b7012a00c4064887501d2018c277875701e61c3413c400d87ce006442e834501f60bc4010890501be13a404387ff000e032c05f874508f203f4060800d0132031c039889918210086010885c810f018406f831e80430f9c00c809d010e21d405a802109d216843ff402187ce0edc1be80190006141c03187570e1a008452a87fe816b0f9c00c877b11dd021e1f38019010e028c42e8345012a03ec07384790e8902761f38305120e027405a80ff003203ac071874501ee0d1442e40ff87ce00644838305013a02d42bf885c81bf037400c40c58062030c04580c4818f049406f8996804b00f40128438818b00c404980c680df027c05c8036802701bc009402580de0092061c0c501860262079c08300490046008888281e318fc00a815e811718b4048808b011200f2024c049145503a60a7814a80e701cc3e840df83861f4206ec0e90fa100963418024818f1a140124035806a0092062c3cf0049030e1e6802481830f6c012404b80960092053c3c50049027e1e58024806300c4012409587aa0092049c6950049024632680248117192c01240878c9e0092021c021008501660458058810b0d4404a4065819a019202ac34700a901a600a8a0680a70444029400f801e01a203cc63f026d01c617880de80d7000c4424061818e1f42028c085004900de1a082f1006e01ac19c402f801201c2001c093000618fc01740038012024c00a80611072281c001885702be237c25b808700a21d7a030c8b300c2024c61380c50ff1000e0498015004a0f9c3128a950c96193400186ab0ce60244096814313f2175404b80c1116611f430e824100f1024601280930c9619343558625012222cc068809e81230094001809100c3167c030409391c6024c2c980608127002441c885700ae2fc2041c091004901be053802480cb02e400f80c280c30234049405b81ba007c53b80c2807702ec07c81028037006c3f6402380ca221a00dc0010ff1002e3fc81b5016a201428380830ff6028c3f58b3f0ea619c400087a10fd212fc178834503260bc4012801b0fa2008c03780f10ffe122c02d815100160184365401b80360e24079401b804a1fe417887fb01f2136c53e81ad0a021fcc1db859f07da00ec00d803f0a4220140ed868d026903ce079880480c70e0c32d405b868a016a012c009108e0094031401b8052200a008c01b002103be2c980570119020e05c87ec80fb212c42b80010f4d006604188e280230064008807d0eed020e041888a80b303bc2bc400580b2001204dc09b0009015e02b800480a7014c00240fb84e20012033c067000903de4ee8004815702ac002406f80de001200ec01d000903d6336800481e713e400240f1860e0012062c0c5000903be4d2800481cf118c00240e5953e001206ec9830009036613f800481a70a1c00240d18bc60012065c2010009031e1d58004817b00a45f6408d922600a4401859b07ca303c00a863f140e00143668215017a15f4326819f022a0bd45c988f2805300a4063888f011a2182051c393000901de11a80768053032c43080a301ea00a2051c8e710c2032c05189110582024a051c86110f2032c05187df001e19743de4029868e095c01480dc819b081c00240c7818e239a065c8e7111e031e00087bd00422182051c91301a2032c3de80a311ce000444780c7108603dc55880cc818f032c3de88e70002223c06383cb10c1031e06880a301961ef44738001111e0e844c084048147024c06880a3111e0464063886080e701cc00240d181a20d1c43040d1911e028e06580a2819b244409980048197002442184dd0009031e1788bba81870a4400240bf820e001205ec5cf0bc61ab205cc39f000902de1b2800480ab00a402a402b8baa00aa05ac3ad000902be2eb800480e3211c038882b107202bc00088330f4a034401083fe815f16642cf85a3107e210c3f3801501e502b610a8004811f0364002402d805a0012045c2030009022600d80110032105a041c0010f7101963da800111bd015606680dc809b20fc2cc88328087)) (q (ReplayFast.packedGroup 4 0x74016801f0022024401184b5000100160148003000e002400280e0800f000c0048055000e004a002c04500a600340078347087218ac08e805f00722e8a001c003000a02040288064800b0014001801b00e202040028019002a002c02c8091004e2162005c02d003e006400a806b00420074033803d022a0224048819e800b020400c8003002a0334024804b0042121c005835100c6011c03a811500ce00cc0028017007601da005c003010201f401a800a80370094018808300360282012c0250c4a005401880830056022a012c0150062020c0124027809e12d40204003800601b40404003805e0204013803710c6212c3f48389007e06b40ae8003011900de01780270102000c03880610032019c03e80dd051601ba017c081004e01f400c8015019a0084024835100c6011c03a811500ce00140698016805300bc02e40278102009c3f48add000e168404640278102006400a80cd004202e41a68019005200dc02182f7004e0452025c04b00ad012600c80cd0099010600a8041009200f202bc07b00ad00f600a8041119a00f2038cc0f01ad01a6178834100d10006078800080ab0154000406f816e0002036c08f000101ae056800080b30164000406981ca0002033c069000100ae0158000808f011c000406581360002016c02d0001) (ReplayFast.packedGroup 1 0x3000a000402d834505e2006400a806b005a0b7c190802101b2051c08a400180060014034801900d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366294 : (runProg 6 (evenMask 217) (s2366294,get4 s2366294 0) p2366294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h106 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3994 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,Z895,Z1651,Z2850⟩,⟨⟨(R u7 Z306 7),Z4067,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1112,(R u101 Z1934 101),Z3257⟩,⟨⟨Z525,(R Z4152 u63 63),Z525,Z525⟩,(R u121 Z1280 121),Z2342,Z3611⟩,⟨(R u7 Z707 7),Z1507,(R Z2593 u116 116),Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1727,(R Z2910 u116 116)⟩,⟨⟨(R u7 Z344 7),Z4090,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),Z2049,(R Z3311 u124 124)⟩,⟨Z575,Z1336,Z2382,Z3670⟩,⟨Z758,Z1538,(R u60 (R u52 Z2665 52) 60),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4029 u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,(R u52 Z1830 52),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z4113 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1202,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3339⟩,⟨Z631,Z1421,(R (R Z2460 u44 44) u64 64),Z3818⟩,⟨Z794,Z1581,Z2764,(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z185,(R Z4046 u27 27),Z185,Z185⟩,Z1054,(R u37 (R Z1888 u5 5) 37),Z3187⟩,⟨⟨Z467,(R Z4133 u106 106),Z467,Z467⟩,Z1227,(R (R Z2275 u106 106) u124 124),Z3449⟩,⟨Z687,(R (R Z1469 u25 25) u61 61),(R u121 Z2516 121),Z3899⟩,⟨(R u65 Z840 65),Z1603,Z2797,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3999 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,Z1655,Z2859⟩,⟨⟨(R u7 Z316 7),Z4072,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1118,(R u101 Z1939 101),(R Z3262 u123 123)⟩,⟨⟨Z538,(R Z4157 u63 63),Z538,Z538⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2358,Z3616⟩,⟨(R u7 Z725 7),Z1516,(R (R Z2641 u116 116) u123 123),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4016 u22 22) u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,Z1751,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z365 71),Z4095,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2053,(R Z3316 u124 124)⟩,⟨Z591,Z1340,Z2414,Z3710⟩,⟨Z770,Z1542,(R u37 Z2710 37),Z3944⟩⟩,⟨⟨⟨Z155,(R Z4034 u27 27),Z155,Z155⟩,Z1010,Z1846,(R u121 Z3138 121)⟩,⟨⟨Z436,(R Z4117 u43 43),Z436,Z436⟩,Z1212,Z2203,Z3384⟩,⟨(R Z647 u69 69),Z1426,Z2464,Z3866⟩,⟨Z798,Z1585,Z2781,(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z189,Z4052,Z189,Z189⟩,Z1067,(R u101 Z1892 101),Z3206⟩,⟨⟨Z478,(R Z4138 u106 106),Z478,Z478⟩,Z1231,(R u101 Z2311 101),Z3458⟩,⟨Z693,Z1489,(R u121 Z2529 121),Z3903⟩,⟨(R u65 Z849 65),Z1614,Z2801,(R Z3982 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4003 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1659,Z2887⟩,⟨⟨(R u71 Z321 71),Z4077,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,(R u37 (R u7 Z1973 7) 37),Z3294⟩,⟨⟨Z544,Z4163,Z544,Z544⟩,Z1316,Z2370,Z3632⟩,⟨(R u71 Z740 71),Z1529,(R Z2646 u123 123),(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,(R Z1760 u106 106),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z369 71),Z4103,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2057,Z3321⟩,⟨Z596,Z1379,Z2424,Z3754⟩,⟨Z776,Z1546,(R u101 Z2736 101),Z3950⟩⟩,⟨⟨⟨Z164,(R Z4038 u27 27),Z164,Z164⟩,(R Z1020 u116 116),(R Z1867 u116 116),(R u121 Z3149 121)⟩,⟨⟨Z450,(R Z4122 u51 51),Z450,Z450⟩,Z1219,(R Z2220 u123 123),Z3422⟩,⟨Z673,Z1434,Z2475,Z3875⟩,⟨Z802,Z1590,Z2788,Z3968⟩⟩,⟨⟨⟨Z285,(R Z4057 u43 43),Z285,Z285⟩,Z1103,(R u101 Z1901 101),Z3210⟩,⟨⟨(R Z490 u106 106),(R (R Z4142 u43 43) u51 51),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3563⟩,⟨Z698,Z1497,(R u52 Z2553 52),Z3908⟩,⟨Z859,(R (R Z1631 u28 28) u64 64),(R (R Z2831 u51 51) u63 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4007 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u101 (R u65 Z1703 65) 101),(R Z2906 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),Z3304⟩,⟨(R (R Z569 u28 28) u44 44),Z1331,(R Z2377 u106 106),Z3661⟩,⟨(R u71 Z748 71),Z1534,(R u60 (R u52 Z2661 52) 60),Z3936⟩⟩,⟨⟨⟨Z88,(R Z4025 u106 106),Z88,Z88⟩,(R u52 Z980 52),Z1813,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u1 Z398 1),Z4108,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,(R u121 Z2109 121),Z3328⟩,⟨Z609,(R Z1390 u123 123),Z2434,Z3763⟩,⟨Z787,Z1555,Z2748,Z3954⟩⟩,⟨⟨⟨Z181,(R (R Z4042 u27 27) u43 43),Z181,Z181⟩,Z1041,(R u37 Z1873 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1223,Z2256,Z3433⟩,⟨Z680,(R Z1445 u124 124),Z2484,Z3881⟩,⟨Z809,Z1595,Z2793,Z3973⟩⟩,⟨⟨⟨Z290,Z4061,Z290,Z290⟩,Z1107,(R u37 Z1911 37),Z3247⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4147,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u121 Z1274 121),Z2332,Z3570⟩,⟨Z702,Z1501,(R Z2589 u116 116),Z3914⟩,⟨Z879,Z1642,Z2839,(R Z3990 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,Z1652,Z2855⟩,⟨⟨(R u7 Z311 7),Z4069,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1113,(R u101 Z1935 101),(R Z3258 u123 123)⟩,⟨⟨Z526,(R Z4153 u51 51),Z526,Z526⟩,Z1282,Z2345,Z3612⟩,⟨(R u7 Z716 7),Z1510,Z2632,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4012 u22 22) u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,Z947,Z1732,(R Z2911 u116 116)⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1143 7),Z2050,(R Z3312 u124 124)⟩,⟨Z578,Z1337,(R (R Z2408 u43 43) u63 63),Z3689⟩,⟨Z764,Z1539,(R u60 (R u52 Z2667 52) 60),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,(R u52 Z1834 52),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z428 65),(R Z4114 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1205 u22 22),(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨Z632,Z1422,(R (R Z2461 u44 44) u64 64),Z3823⟩,⟨Z795,Z1582,Z2770,Z3960⟩⟩,⟨⟨⟨Z186,(R Z4048 u27 27),Z186,Z186⟩,Z1056,(R u101 Z1889 101),Z3199⟩,⟨⟨Z469,(R Z4134 u106 106),Z469,Z469⟩,Z1228,(R u101 Z2304 101),Z3452⟩,⟨Z688,(R (R Z1470 u25 25) u61 61),(R u121 Z2519 121),Z3900⟩,⟨(R u65 Z843 65),Z1604,Z2798,(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4000 u22 22) u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,Z1656,(R u52 Z2871 52)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4073,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1120,(R u101 Z1940 101),(R Z3263 u123 123)⟩,⟨⟨Z540,(R Z4158 u51 51),Z540,Z540⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2359,Z3618⟩,⟨(R u71 Z733 71),Z1519,(R (R Z2642 u116 116) u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1754,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z366 71),Z4096,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2054,Z3317⟩,⟨Z593,Z1372,Z2415,Z3713⟩,⟨Z771,Z1543,(R (R Z2722 u49 49) u61 61),Z3945⟩⟩,⟨⟨⟨Z158,(R Z4035 u27 27),Z158,Z158⟩,Z1017,Z1848,(R u121 Z3142 121)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,Z1213,Z2211,Z3386⟩,⟨(R Z649 u69 69),Z1428,Z2465,Z3868⟩,⟨Z799,Z1586,Z2783,Z3964⟩⟩,⟨⟨⟨Z190,Z4053,Z190,Z190⟩,(R Z1070 u69 69),(R u101 Z1895 101),Z3207⟩,⟨⟨Z480,(R (R Z4139 u63 63) u106 106),Z480,Z480⟩,Z1232,(R u101 Z2313 101),Z3485⟩,⟨Z694,Z1494,(R u121 Z2532 121),Z3904⟩,⟨(R u65 Z851 65),(R (R Z1628 u28 28) u64 64),Z2802,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R u37 (R u1 Z1666 1) 37),Z2889⟩,⟨⟨(R u71 Z327 71),(R Z4078 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1124,(R u37 (R u7 Z1974 7) 37),Z3298⟩,⟨⟨Z546,(R Z4164 u63 63),Z546,Z546⟩,Z1317,Z2371,Z3633⟩,⟨(R u71 Z742 71),Z1531,(R u60 (R u52 Z2658 52) 60),(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,(R Z1762 u106 106),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z370 71),(R Z4105 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),Z2059,Z3322⟩,⟨Z597,Z1384,Z2427,Z3759⟩,⟨Z777,Z1547,(R u101 Z2738 101),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z178,(R Z4039 u27 27),Z178,Z178⟩,(R Z1021 u116 116),(R Z1868 u116 116),(R u121 Z3150 121)⟩,⟨⟨Z452,(R Z4123 u51 51),Z452,Z452⟩,Z1220,(R Z2221 u123 123),Z3427⟩,⟨Z675,Z1437,Z2480,Z3876⟩,⟨Z803,Z1591,Z2790,Z3969⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,Z1104,(R u101 (R Z1904 u69 69) 101),Z3239⟩,⟨⟨(R Z491 u106 106),(R Z4143 u43 43),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u121 Z1268 121),Z2325,Z3564⟩,⟨Z699,Z1498,(R u52 Z2557 52),Z3910⟩,⟨Z864,(R (R Z1632 u28 28) u64 64),Z2833,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4008 u22 22) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z911,(R u101 (R u65 Z1704 65) 101),(R Z2907 u116 116)⟩,⟨⟨Z334,(R Z4085 u106 106),Z334,Z334⟩,Z1128,(R u101 (R u71 Z2000 71) 101),Z3305⟩,⟨(R (R Z570 u28 28) u44 44),Z1333,(R Z2378 u106 106),Z3663⟩,⟨(R u71 Z749 71),Z1535,(R u60 (R u52 Z2662 52) 60),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u43 43),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u52 Z983 52),Z1814,(R u121 Z2977 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4109 u51 51),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1187,(R Z2112 u106 106),Z3331⟩,⟨(R Z621 u5 5),(R Z1391 u123 123),Z2435,Z3795⟩,⟨Z788,Z1556,Z2753,(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z182,(R Z4043 u27 27),Z182,Z182⟩,Z1050,(R u37 Z1875 37),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z456,(R Z4130 u63 63),Z456,Z456⟩,Z1224,Z2258,Z3434⟩,⟨Z682,(R Z1446 u124 124),Z2485,Z3896⟩,⟨Z810,Z1597,Z2794,Z3974⟩⟩,⟨⟨⟨Z291,Z4063,Z291,Z291⟩,Z1108,(R u37 Z1913 37),Z3251⟩,⟨⟨Z520,(R Z4148 u51 51),Z520,Z520⟩,(R u121 Z1276 121),Z2335,Z3589⟩,⟨Z703,Z1503,(R Z2590 u116 116),Z3915⟩,⟨Z891,Z1647,Z2841,(R Z3991 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,Z899,Z1653,Z2856⟩,⟨⟨(R u7 Z314 7),(R Z4070 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1114,(R u101 Z1936 101),(R Z3259 u123 123)⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1288,Z2346,Z3613⟩,⟨(R u7 Z722 7),Z1512,Z2633,(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4013 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,Z1735,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z362 71),(R Z4093 u51 51),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),Z2051,(R Z3313 u124 124)⟩,⟨Z579,Z1338,Z2409,Z3690⟩,⟨Z765,Z1540,(R u52 (R Z2670 u51 51) 52),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4032,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,(R u52 Z1837 52),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z430 65),(R Z4115 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1209,Z2198,Z3359⟩,⟨Z635,Z1423,Z2462,Z3854⟩,⟨Z796,Z1583,(R Z2776 u22 22),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z187,(R (R Z4049 u27 27) u63 63),Z187,Z187⟩,Z1058,(R u101 Z1890 101),Z3200⟩,⟨⟨Z472,(R (R Z4135 u51 51) u106 106),Z472,Z472⟩,Z1229,(R u101 Z2307 101),Z3454⟩,⟨Z689,(R (R Z1472 u25 25) u61 61),(R u121 Z2523 121),(R Z3901 u22 22)⟩,⟨(R u65 Z845 65),Z1605,Z2799,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4001 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,Z1657,(R u52 Z2872 52)⟩,⟨⟨(R u71 Z319 71),(R Z4074 u51 51),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,Z1957,Z3292⟩,⟨⟨Z541,(R Z4160 u51 51),Z541,Z541⟩,(R (R Z1313 u25 25) u58 58),Z2365,Z3619⟩,⟨(R u71 Z736 71),Z1527,(R (R Z2644 u116 116) u123 123),Z3927⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,Z1757,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2055,Z3318⟩,⟨Z594,Z1375,Z2418,Z3715⟩,⟨Z774,Z1544,(R u101 Z2729 101),Z3947⟩⟩,⟨⟨⟨Z159,(R Z4036 u27 27),Z159,Z159⟩,(R Z1018 u116 116),Z1853,(R u121 Z3143 121)⟩,⟨⟨Z443,Z4120,Z443,Z443⟩,Z1215,(R Z2217 u123 123),Z3390⟩,⟨(R Z651 u69 69),Z1431,Z2473,Z3873⟩,⟨Z800,Z1588,Z2784,Z3965⟩⟩,⟨⟨⟨Z191,Z4055,Z191,Z191⟩,(R Z1072 u69 69),(R u101 Z1898 101),Z3208⟩,⟨⟨Z483,(R Z4140 u43 43),Z483,Z483⟩,Z1233,(R u101 Z2316 101),Z3545⟩,⟨Z696,Z1495,Z2537,(R Z3905 u27 27)⟩,⟨(R u65 Z853 65),(R (R Z1629 u28 28) u64 64),Z2803,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4005 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u101 (R u65 Z1692 65) 101),Z2894⟩,⟨⟨(R u71 Z330 71),Z4079,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),Z3299⟩,⟨⟨Z548,(R Z4167 u63 63),Z548,Z548⟩,Z1328,Z2375,Z3635⟩,⟨(R u71 Z745 71),Z1532,(R u52 Z2659 52),Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R Z1763 u106 106),(R u121 Z2943 121)⟩,⟨⟨Z386,(R Z4106 u43 43),Z386,Z386⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z3324⟩,⟨Z598,Z1388,Z2430,Z3760⟩,⟨Z778,Z1550,(R u101 Z2742 101),(R Z3952 u43 43)⟩⟩,⟨⟨⟨Z179,(R Z4040 u27 27),Z179,Z179⟩,(R Z1022 u116 116),(R Z1869 u116 116),Z3158⟩,⟨⟨Z453,Z4124,Z453,Z453⟩,Z1221,(R Z2222 u123 123),Z3428⟩,⟨Z678,(R Z1443 u124 124),Z2482,Z3878⟩,⟨Z804,Z1592,Z2791,(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,Z1105,(R u37 Z1906 37),Z3245⟩,⟨⟨Z493,(R Z4145 u43 43),Z493,Z493⟩,(R u121 Z1270 121),Z2329,Z3566⟩,⟨Z700,Z1499,Z2574,Z3912⟩,⟨Z866,Z1638,Z2834,Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4009 u22 22) u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,Z1712,(R Z2908 u116 116)⟩,⟨⟨(R u7 Z335 7),(R Z4086 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1129,Z2034,Z3306⟩,⟨(R (R Z571 u28 28) u44 44),Z1334,(R Z2380 u106 106),Z3665⟩,⟨(R u71 Z751 71),Z1536,(R u52 Z2663 52),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u52 Z986 52),Z1817,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z415 65),Z4110,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1199,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3333⟩,⟨Z628,(R Z1392 u123 123),(R (R Z2456 u44 44) u64 64),Z3801⟩,⟨Z790,(R (R Z1579 u27 27) u63 63),Z2755,Z3956⟩⟩,⟨⟨⟨Z183,(R Z4044 u27 27),Z183,Z183⟩,Z1051,(R u37 Z1879 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z459,(R Z4131 u63 63),Z459,Z459⟩,Z1225,Z2267,Z3437⟩,⟨Z683,Z1447,Z2486,Z3897⟩,⟨(R u1 Z817 1),Z1598,Z2795,(R Z3975 u51 51)⟩⟩,⟨⟨⟨Z293,(R Z4064 u63 63),Z293,Z293⟩,Z1109,(R u101 Z1932 101),Z3252⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,(R u121 Z1277 121),Z2340,Z3609⟩,⟨Z704,Z1504,(R Z2591 u116 116),Z3916⟩,⟨Z892,Z1649,Z2843,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3998 u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,Z901,Z1654,Z2858⟩,⟨⟨(R u7 Z315 7),(R Z4071 u43 43),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1117,(R u101 Z1937 101),(R Z3260 u123 123)⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2348,Z3615⟩,⟨(R u7 Z723 7),Z1513,Z2639,(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4015 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,Z1750,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z364 71),(R Z4094 u51 51),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),Z2052,(R Z3315 u124 124)⟩,⟨Z588,Z1339,Z2411,Z3708⟩,⟨Z768,Z1541,Z2700,(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z141,(R Z4033 u63 63),Z141,Z141⟩,Z1004,Z1845,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z431 65),(R Z4116 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1210,Z2201,Z3382⟩,⟨(R Z646 u69 69),Z1425,Z2463,Z3861⟩,⟨Z797,Z1584,Z2780,Z3962⟩⟩,⟨⟨⟨Z188,Z4050,Z188,Z188⟩,Z1060,(R u101 Z1891 101),Z3205⟩,⟨⟨Z477,(R Z4136 u106 106),Z477,Z477⟩,Z1230,(R u101 Z2310 101),Z3456⟩,⟨Z691,Z1487,(R u121 Z2525 121),(R Z3902 u22 22)⟩,⟨(R u65 Z847 65),Z1606,Z2800,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,Z1658,(R u52 Z2878 52)⟩,⟨⟨(R u71 Z320 71),Z4075,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1122,(R u37 (R u7 Z1962 7) 37),Z3293⟩,⟨⟨Z543,(R (R Z4161 u51 51) u63 63),Z543,Z543⟩,(R (R Z1314 u28 28) u58 58),Z2369,Z3620⟩,⟨(R u71 Z739 71),Z1528,(R (R Z2645 u116 116) u123 123),Z3928⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R Z1759 u106 106),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z368 71),(R Z4102 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2056,Z3319⟩,⟨Z595,Z1378,Z2420,Z3750⟩,⟨Z775,Z1545,(R u101 Z2732 101),Z3948⟩⟩,⟨⟨⟨Z161,(R Z4037 u27 27),Z161,Z161⟩,(R Z1019 u116 116),(R Z1865 u116 116),(R u121 Z3144 121)⟩,⟨⟨Z444,Z4121,Z444,Z444⟩,Z1217,(R Z2219 u123 123),Z3403⟩,⟨Z652,Z1432,Z2474,Z3874⟩,⟨Z801,Z1589,Z2786,Z3967⟩⟩,⟨⟨⟨Z284,(R Z4056 u106 106),Z284,Z284⟩,(R Z1075 u69 69),(R u101 Z1899 101),Z3209⟩,⟨⟨(R Z488 u106 106),(R Z4141 u43 43),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1234,(R u101 Z2317 101),Z3548⟩,⟨Z697,Z1496,Z2541,(R Z3906 u27 27)⟩,⟨(R u65 Z856 65),(R Z1630 u64 64),Z2805,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4006 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u101 (R u65 Z1698 65) 101),Z2899⟩,⟨⟨(R u71 Z331 71),Z4080,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),Z3300⟩,⟨Z551,Z1330,(R Z2376 u106 106),Z3641⟩,⟨(R u71 Z746 71),Z1533,(R u52 Z2660 52),Z3932⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,Z970,Z1799,(R u121 Z2944 121)⟩,⟨⟨Z387,Z4107,Z387,Z387⟩,(R u71 Z1175 71),(R u121 Z2106 121),Z3326⟩,⟨Z599,(R Z1389 u123 123),Z2432,Z3762⟩,⟨Z785,Z1553,(R u101 Z2746 101),Z3953⟩⟩,⟨⟨⟨Z180,(R (R Z4041 u27 27) u106 106),Z180,Z180⟩,Z1023,(R Z1870 u116 116),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z454,Z4125,Z454,Z454⟩,Z1222,Z2254,Z3432⟩,⟨Z679,(R Z1444 u124 124),Z2483,Z3879⟩,⟨Z807,Z1594,Z2792,(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z289,(R Z4060 u51 51),Z289,Z289⟩,Z1106,(R u37 Z1910 37),Z3246⟩,⟨⟨Z494,(R (R Z4146 u43 43) u63 63),Z494,Z494⟩,(R u121 Z1271 121),Z2330,Z3569⟩,⟨Z701,Z1500,(R Z2588 u116 116),Z3913⟩,⟨Z878,Z1641,Z2837,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4010 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,Z1726,Z2909⟩,⟨⟨(R u7 Z340 7),(R Z4088 u43 43),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),Z2048,Z3310⟩,⟨(R (R Z572 u28 28) u44 44),Z1335,(R Z2381 u106 106),Z3666⟩,⟨Z754,Z1537,(R u60 (R u52 Z2664 52) 60),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4028,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u52 Z989 52),Z1818,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z418 65),Z4112,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1200,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3337⟩,⟨Z629,(R Z1393 u123 123),(R (R Z2458 u44 44) u64 64),Z3813⟩,⟨Z791,Z1580,Z2758,Z3958⟩⟩,⟨⟨⟨Z184,(R (R Z4045 u27 27) u51 51),Z184,Z184⟩,Z1053,(R u37 Z1880 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z460,(R (R Z4132 u43 43) u106 106),Z460,Z460⟩,Z1226,(R (R Z2270 u106 106) u124 124),Z3439⟩,⟨Z685,Z1455,Z2487,Z3898⟩,⟨(R (R Z833 u25 25) u49 49),Z1600,Z2796,Z3976⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1111,(R u101 Z1933 101),Z3253⟩,⟨⟨Z523,Z4151,Z523,Z523⟩,(R u121 Z1279 121),Z2341,Z3610⟩,⟨Z705,Z1506,Z2592,Z3919⟩,⟨Z894,Z1650,Z2845,Z3993⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2366294 ok2366294)
