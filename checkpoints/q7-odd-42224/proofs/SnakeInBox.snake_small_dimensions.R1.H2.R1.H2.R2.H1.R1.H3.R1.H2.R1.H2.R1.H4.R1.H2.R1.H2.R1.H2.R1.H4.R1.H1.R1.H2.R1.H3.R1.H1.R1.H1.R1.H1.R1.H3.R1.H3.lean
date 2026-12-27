import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1856964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 55528357404707) (lf 11953940561512599404548) (lf 679987)) (node (node (lf 774704907479523460) (lf 116560312827956) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318121824393) (lf 6107603027) (lf 3162391)) (node (node (lf 117110136283269) (lf 1835087) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 6107586587) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 33539064504365) (lf 1908841) (lf 3473779))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 1044953874766020804) (lf 1693419988264484952)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 11678343330) (lf 118761551593620) (lf 3473693)) (node (node (lf 100615582834835) (lf 15034138710) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 1826911) (lf 3342667)) (node (lf 10805829783) (lf 864795044384964764) (lf 1908965) (lf 3441023))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 1679555) (lf 14093884494345342271550)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 8707655931444491223180) (lf 118761685827734) (lf 3457321)) (node (lf 10330573015638421454856) (lf 12617949348) (lf 7181475939) (lf 3359067)) (node (lf 88521357631641) (lf 106115691372703) (lf 1639370194860933196) (lf 475143))) (node (node (node (lf 22541666230281) (lf 11543371820) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 647239) (lf 3416479)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 123709622509721) (lf 3473717)) (node (lf 32437673631771) (lf 12752183462) (lf 127558718357668) (lf 3457383)) (node (lf 8265006124671624741008) (lf 106115624304816) (lf 13503584176538449985582) (lf 15301640199)))) (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (lf 55528357437477) (lf 15369674949) (lf 8121147479)) (node (node (lf 253969) (lf 126455917625396) (lf 253969) (lf 253969)) (lf 1044928033423917192) (lf 48933972369477) (lf 3326231)) (node (node (lf 7822230220957683957892) (lf 15435874383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318390276241) (lf 51132995575837) (lf 3547567)) (node (lf 8117414155484147122316) (lf 35738221977629) (lf 66527500738601) (lf 3408249))) (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 1044953874766020744) (lf 2040024)) (node (node (lf 1187857) (lf 12885426234) (lf 1187857) (lf 1187857)) (lf 59926672416811) (lf 48934106587159) (lf 3277089)) (node (node (lf 118209782161559) (lf 14362329174) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 12913288357382577569822) (lf 3424597)) (node (lf 12819095703) (lf 35738356244511) (lf 2040041) (lf 10200743943))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 7315497029) (lf 3162371)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 48934106603545) (lf 3260715)) (node (lf 88520954929289) (lf 103366241058964) (lf 1876069) (lf 3277149)) (node (lf 123705863954585) (lf 70922862583841) (lf 15906676909) (lf 1597447))) (node (node (node (lf 92919001325701) (lf 15033794604) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 1695943) (lf 3514795)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 15101272277) (lf 3408183)) (node (lf 10404368998033204142098) (lf 104465886920854) (lf 61029942616103) (lf 3391851)) (node (lf 2886000675) (lf 106115489988768) (lf 15906709681) (lf 16643981319)))) (node (node (node (node (lf 1335429) (lf 136349643374616) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 125908377182341) (lf 8523800631)) (node (node (lf 647215) (lf 105565330604086) (lf 647215) (lf 647215)) (lf 32438747504683) (lf 12544200349672429731908) (lf 3490073)) (node (node (lf 30238650343447) (lf 1032271) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 15101305045) (lf 3227975)) (node (lf 2214846487) (lf 12953559221) (lf 15638257893) (lf 3506553))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 745549) (lf 1941693)) (node (node (lf 3288604689) (lf 1695802) (lf 3288604689) (lf 3288604689)) (lf 90671650296583557193433100) (lf 52232641372183) (lf 3211559)) (node (node (lf 7895918115861830975622) (lf 1835134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661720085) (lf 123710025212065) (lf 3359063)) (node (lf 18144022470681) (lf 69823350956063) (lf 7449976939) (lf 11274616839))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 14832738501) (lf 3227907)) (node (node (lf 46731190509587) (lf 126456722931776) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 1549304248486510616) (lf 3440941)) (node (lf 119307280490633) (lf 65424633159703) (lf 13134568226422340206660) (lf 3318163)) (node (lf 106113677893777) (lf 11806492703664705601568) (lf 15906676909) (lf 1105999))) (node (node (node (lf 10268844169) (lf 11543756844) (lf 10268844169) (lf 10268844169)) (lf 26940786663433) (lf 1712333) (lf 3211529)) (node (node (lf 86321931657349) (lf 16643981379) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 14564368537) (lf 3522871)) (node (lf 18143888236565) (lf 11584834534455804051498) (lf 108203214782563847118798886) (lf 3244399)) (node (lf 11208532131) (lf 680003) (lf 130857723101360) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 2039929)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 12544200349672429617172) (lf 3277083)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 14832804045) (lf 3195211)) (node (lf 4228112407) (lf 103915996946589) (lf 15638257833) (lf 3416479))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 745539) (lf 14093889002893308969054)) (node (node (lf 14027071633) (lf 15301640250) (lf 14027071633) (lf 14027071633)) (lf 103915728511141) (lf 122609976533143) (lf 3326247)) (node (node (lf 48929945346057) (lf 136354877866086) (lf 48929945346057) (lf 48929945346057)) (lf 1387137825643986964) (lf 1013431976714698912) (lf 3178841)) (node (lf 35736342732825) (lf 69823216705567) (lf 13355938164705535475754) (lf 12080021511))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 14832738445) (lf 3318163)) (node (node (lf 46731190542357) (lf 1597519) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 136903762043093) (lf 3260721)) (node (lf 972861642219094152) (lf 11437512780695877238806) (lf 13134568226422339960868) (lf 3391845)) (node (lf 123708011454617) (lf 106115691421873) (lf 69826438324327) (lf 14362001415))) (node (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 10920940892388331913224) (lf 15101206673) (lf 3244303)) (node (node (lf 117108257235077) (lf 14227767375) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 136904298930329) (lf 3473723)) (node (lf 51131384569883) (lf 1548349) (lf 130857454854310) (lf 3482023)) (node (lf 24741763391523) (lf 1613893) (lf 974931) (lf 100065759117336))))) (node (node (node (node (node (lf 155653) (lf 10201194520) (lf 155653) (lf 155653)) (lf 55528894275619) (lf 14295867589) (lf 1666396739890462770)) (node (node (lf 918820095555379332) (lf 117659824472116) (lf 918820095555379332) (lf 918820095555379332)) (lf 792726454291169416) (lf 5704933395) (lf 3211543)) (node (node (lf 6641530511650192507012) (lf 1835215) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 12765570287955625000986) (lf 3408193)) (node (lf 103914386137229) (lf 33539064504349) (lf 66527500755045) (lf 3539315))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 972891882010476680) (lf 1693423836756508760)) (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 120960574849172) (lf 3490077)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 69825364451415) (lf 3195219)) (node (lf 12819112095) (lf 1564735) (lf 15638241449) (lf 3539327))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 13826097346) (lf 70927023808577)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3522857)) (node (lf 10330573015638421438472) (lf 12617949332) (lf 6778806307) (lf 3490139)) (node (lf 106113677910173) (lf 105565935485086) (lf 1639370194860736556) (lf 1105978))) (node (node (node (lf 9739988966106397196292) (lf 13892943916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005875298467) (lf 778319) (lf 3424517)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 16711885015) (lf 3506485)) (node (lf 32437539397651) (lf 12752183446) (lf 129757741613220) (lf 3539303)) (node (lf 1335331) (lf 106115624304800) (lf 16040911023) (lf 15301927012)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033630744) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 14295801989) (lf 8121147447)) (node (node (lf 385041) (lf 136351522422836) (lf 385041) (lf 385041)) (lf 1044931881915957384) (lf 51132995625029) (lf 3375385)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 1567303803656110156) (lf 3178821)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 1621361843598295080) (lf 3424633))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 1044953874766004360) (lf 16712007896)) (node (node (lf 3288473613) (lf 548922) (lf 3288473613) (lf 3288473613)) (lf 59927477723179) (lf 52232775720983) (lf 3359011)) (node (node (lf 100615985488019) (lf 15302656100) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 123710025162911) (lf 3473749)) (node (lf 14966579351) (lf 69823350956091) (lf 16712016041) (lf 10201653272))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 7315628109) (lf 3187075)) (node (node (lf 29138736029715) (lf 117660629778496) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 66526426882073) (lf 3309867)) (node (lf 119307817394327) (lf 1499191) (lf 57731139264581) (lf 3342685)) (node (lf 123708011454623) (lf 70922862469153) (lf 1941709) (lf 1105987))) (node (node (node (lf 10268778629) (lf 125355869110316) (lf 10268778629) (lf 10268778629)) (lf 8486322024707295297670) (lf 1827023) (lf 3547567)) (node (node (lf 117108257235091) (lf 15302418532) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 136904298930389) (lf 3424567)) (node (lf 10404369013426501148690) (lf 34638710399003) (lf 61029808365607) (lf 3178861)) (node (lf 6644097059) (lf 1597507) (lf 130857723298000) (lf 16644104312)))) (node (node (node (node (lf 1597573) (lf 10201579544) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 8412670172895966150788) (lf 7986798679)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 12544200349672429731860) (lf 3522841)) (node (node (lf 47830836387863) (lf 1695870) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 123709890928797) (lf 3260743)) (node (lf 4228128799) (lf 106115557073053) (lf 128108608659625) (lf 3539321))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 876621) (lf 1810621)) (node (node (lf 10805715081) (lf 14227767354) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307651620) (lf 103367511432038939215151174) (lf 3227943)) (node (node (lf 7896026205551422750854) (lf 126459138850916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 123710025113761) (lf 3408215)) (node (lf 35736342749213) (lf 34638576148527) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 1237127) (lf 136350717116456) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 15906480325) (lf 3252619)) (node (node (lf 46732801122323) (lf 136352327729216) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 1549304248486494232) (lf 3457325)) (node (lf 720660063086346376) (lf 11437260579116744491030) (lf 13134568226422340206628) (lf 3342687)) (node (lf 123708011454621) (lf 96718788228421268288176160) (lf 130307497500845) (lf 1695879))) (node (node (node (lf 11342585993) (lf 100067638165556) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331929636) (lf 15101206733) (lf 3227913)) (node (node (lf 99516339658901) (lf 16644595832) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 136903762026649) (lf 3359035)) (node (lf 18143888236557) (lf 11584834534455804051482) (lf 108203214755541699262988326) (lf 3285391)) (node (lf 11476967587) (lf 811075) (lf 130857454665904) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 15503909063) (lf 13872528070710259417176)) (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (lf 10994736881380318601250) (lf 121510330671253) (lf 3375389)) (node (node (lf 84022336846697872777953286) (lf 126458065109076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 14832803997) (lf 3244363)) (node (lf 6375596055) (lf 12685058221) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 876635) (lf 14093889002893308969022)) (node (node (lf 7674638256168252833928) (lf 15435874362) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915728511117) (lf 122060287959238) (lf 3375401)) (node (node (lf 10330320810210796666888) (lf 15436071014) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 1013431976446263456) (lf 3211609)) (node (lf 35736342732817) (lf 69823216672815) (lf 1941613) (lf 12080701492))) (node (node (node (lf 13745036271621) (lf 11543199788) (lf 13745036271621) (lf 13745036271621)) (lf 100617059377319) (lf 15906480269) (lf 3326211)) (node (node (lf 46730922074117) (lf 1695939) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 119311441764505) (lf 3375413)) (node (lf 972865490711134344) (lf 11437512784544503480342) (lf 130307497435301) (lf 3424613)) (node (lf 123708011454609) (lf 106115691421857) (lf 69826438324271) (lf 14362402902))) (node (node (node (lf 24740957921293) (lf 13087703092) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824421) (lf 1712273) (lf 3260687)) (node (node (lf 117110136316053) (lf 14228774996) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 16711884953) (lf 3506491)) (node (lf 85835946946058649289785356) (lf 35738222026805) (lf 1071984270166769830) (lf 3359091)) (node (lf 29139809902627) (lf 55531042086981) (lf 974899) (lf 10201022488))))) (node (node (node (node (node (lf 286725) (lf 13892780056) (lf 286725) (lf 286725)) (lf 29140078370853) (lf 15369609413) (lf 8523817079)) (node (node (lf 918828892453732493) (lf 15033860148) (lf 918828892453732493) (lf 918828892453732493)) (lf 1044931881915957412) (lf 102157552558725185994768402) (lf 3227927)) (node (node (lf 7822122132367603810436) (lf 15301640271) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460911) (lf 1810525) (lf 3440961)) (node (lf 121508719730837) (lf 33539064438813) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 1409359877) (lf 10469629980) (lf 1409359877) (lf 1409359877)) (lf 125906229436579) (lf 1044949476048404616) (lf 16712007896)) (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (lf 26941055131685) (lf 990910679573102740) (lf 3522845)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 69825364418591) (lf 3375445)) (node (lf 14966595743) (lf 35738356244535) (lf 16712016101) (lf 3178881))) (node (node (node (lf 7231862348606289805445) (lf 11274936360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 1679437) (lf 211114890608704)) (node (node (lf 10134659219) (lf 12885549120) (lf 10134659219) (lf 10134659219)) (lf 8707709974640019669132) (lf 1777753) (lf 3162411)) (node (lf 88520954929301) (lf 12148048020) (lf 7181492323) (lf 3178845)) (node (lf 123705863954589) (lf 105015575691422) (lf 1941733) (lf 12885426183))) (node (node (node (lf 9740061023700435124228) (lf 116559775957036) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005875364007) (lf 909391) (lf 3449251)) (node (node (lf 46732801122309) (lf 1835075) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 14564384921) (lf 3522869)) (node (lf 50031738724379) (lf 12282282134) (lf 1892455) (lf 3178857)) (node (lf 2617548835) (lf 869299194305052832) (lf 131407076245678) (lf 15435874311)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 15369543813) (lf 8523800679)) (node (node (lf 647185) (lf 12080627764) (lf 647185) (lf 647185)) (lf 1044931881915941000) (lf 46734814781461) (lf 3408153)) (node (node (lf 30238247673875) (lf 16643981391) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 1567303803656044572) (lf 3227973)) (node (lf 1302559) (lf 33538661785629) (lf 15638257893) (lf 3449251))) (node (node (node (lf 4630814725) (lf 15033663516) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 647245) (lf 16712007896)) (node (node (lf 2214731785) (lf 1597498) (lf 2214731785) (lf 2214731785)) (lf 33538393350181) (lf 52232641470487) (lf 3457315)) (node (node (lf 118209782145171) (lf 15436873830) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 123160269275294) (lf 3490133)) (node (lf 14966841503) (lf 69823350956087) (lf 1908905) (lf 10469212167))) (node (node (node (lf 319495) (lf 15033761832) (lf 319495) (lf 319495)) (lf 30239724199971) (lf 14027432133) (lf 3195139)) (node (node (lf 46730922074131) (lf 15033958464) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 66526426865689) (lf 3375405)) (node (lf 119307280507017) (lf 30239992635415) (lf 59930430971973) (lf 3244383)) (node (lf 106113677893785) (lf 11806208975238779502624) (lf 1941677) (lf 1597575))) (node (node (node (lf 11342520453) (lf 126455380754476) (lf 11342520453) (lf 11342520453)) (lf 1384489) (lf 1958095) (lf 3383707)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622125) (lf 123709622493337) (lf 3473719)) (node (lf 10604478619) (lf 33539064422427) (lf 56631493189671) (lf 3309933)) (node (lf 6644129827) (lf 565315) (lf 130857723297968) (lf 1032199)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 55528357404677) (lf 1630279) (lf 7986798647)) (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 58827831877675) (lf 12544182333624451366932) (lf 3195163)) (node (node (lf 47832447000599) (lf 117661971955796) (lf 47832447000599) (lf 47832447000599)) (lf 12953460905) (lf 15101305037) (lf 3342663)) (node (lf 6375612447) (lf 12953559213) (lf 16712016103) (lf 3187075))) (node (node (node (lf 11074084997) (lf 10470015004) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 745551) (lf 15906611389)) (node (node (lf 11879456905) (lf 14362001466) (lf 11879456905) (lf 11879456905)) (lf 90673421238057828838834188) (lf 103367511432038939215151126) (lf 3260711)) (node (node (lf 1253401) (lf 136354743648356) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 123709622460577) (lf 3490135)) (node (lf 35736342749209) (lf 69823216705591) (lf 7449960547) (lf 11543085063))) (node (node (node (lf 1368199) (lf 11275321384) (lf 1368199) (lf 1368199)) (lf 96218610196643) (lf 13758931085) (lf 3285391)) (node (node (lf 15944596496389) (lf 12885934144) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 123709622509781) (lf 3522861)) (node (lf 7969714099905612644488) (lf 11437512784544503578662) (lf 13134550210374361710628) (lf 3514795)) (node (lf 106113677861009) (lf 11806492703664705503264) (lf 15906480301) (lf 14227767303))) (node (node (node (lf 11342651529) (lf 12080070708) (lf 11342651529) (lf 11342651529)) (lf 10920940888539839889416) (lf 123709085556881) (lf 3162383)) (node (node (lf 117108525703317) (lf 1032259) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 16711950553) (lf 3391803)) (node (lf 51129505521691) (lf 11584825526706189451290) (lf 108203214782563847118569510) (lf 3309935)) (node (lf 93469629776035) (lf 1614019) (lf 129757943038128) (lf 94568200896536)))) (node (node (node (node (lf 1597603) (lf 10469457948) (lf 1597603) (lf 1597603)) (lf 99517145063587) (lf 8486466157489704943750) (lf 1693423836756623464)) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (lf 96218878664867) (lf 120960776315076) (lf 3391773)) (node (node (lf 84023517438318590189256710) (lf 136353669906516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 14832738461) (lf 3260747)) (node (lf 6375858207) (lf 12685058205) (lf 15638257833) (lf 3383707))) (node (node (node (lf 13221601413) (lf 11274764328) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 14093889002893308837950)) (node (node (lf 1204243) (lf 16643981370) (lf 1204243) (lf 1204243)) (lf 103915460010125) (lf 999917878962077846) (lf 3408169)) (node (node (lf 10330573015638421454868) (lf 16644030584) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1387141674136010772) (lf 1013430876934635680) (lf 3227993)) (node (lf 35736342700049) (lf 69823216672799) (lf 59930565189677) (lf 12214255623))) (node (node (node (lf 22541129293829) (lf 105564659515436) (lf 22541129293829) (lf 22541129293829)) (lf 127005338443943) (lf 8707854109071898083468) (lf 3350935)) (node (node (lf 46732801155093) (lf 14227767363) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 15101272279) (lf 3391797)) (node (lf 972865490711117960) (lf 105015642742935) (lf 129757943210180) (lf 3457381)) (node (lf 7084274890716363292816) (lf 106115557105825) (lf 69826438291503) (lf 1835015))) (node (node (node (lf 24740957888517) (lf 12080242740) (lf 24740957888517) (lf 24740957888517)) (lf 92919941079177) (lf 15101206673) (lf 3293455)) (node (node (lf 99516339626117) (lf 14362001487) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 6376104027) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 127558852591782) (lf 3391859)) (node (lf 55528088969251) (lf 46734412128261) (lf 811091) (lf 105563317338136))))) (node (node (node (node (node (lf 548869) (lf 116558433779736) (lf 548869) (lf 548869)) (lf 24741763391493) (lf 13758931077) (lf 8121147495)) (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 1744981) (lf 3277079)) (node (node (lf 7822230218758660702340) (lf 15302516836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 51133398294557) (lf 3522881)) (node (lf 8117414157133615939724) (lf 35738221977645) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 2483101701) (lf 13892812828) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 1044953874094915720) (lf 2040040)) (node (node (lf 927837191354318982) (lf 12214845494) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131661) (lf 1761367) (lf 3178785)) (node (node (lf 118208171548823) (lf 136353804124246) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 12913148743045081579550) (lf 3391829)) (node (lf 14966579355) (lf 35738356244527) (lf 15638241449) (lf 3211649))) (node (node (node (lf 1105927) (lf 13892911144) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 6241755205) (lf 211114890559552)) (node (node (lf 84672462880915) (lf 13893107776) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488437388) (lf 66526426882133) (lf 3195179)) (node (lf 119307280507029) (lf 103366241058964) (lf 6913024035) (lf 3195229)) (node (lf 106113677910169) (lf 1581121) (lf 15906676941) (lf 12886007872))) (node (node (node (lf 92918464454789) (lf 117659287601196) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 1712335) (lf 3482023)) (node (node (lf 86321931657363) (lf 1835203) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 136903762043033) (lf 3359031)) (node (lf 10404224882845128286226) (lf 104465886920854) (lf 57731273482279) (lf 3359083)) (node (lf 2885984291) (lf 106115624206496) (lf 16040960177) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 125908377247941) (lf 8523800663)) (node (node (lf 647199) (lf 12214288438) (lf 647199) (lf 647199)) (lf 1400875) (lf 51133264076869) (lf 3424537)) (node (node (lf 47830433718291) (lf 16644694136) (lf 47830433718291) (lf 47830433718291)) (lf 12953460909) (lf 123709890928845) (lf 3211591)) (node (lf 2214846491) (lf 106115557138605) (lf 136904835916005) (lf 3473785))) (node (node (node (lf 78582687194285503361908741) (lf 125354795368476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130181) (lf 630851) (lf 1941725)) (node (node (lf 3288473609) (lf 647226) (lf 3288473609) (lf 3288473609)) (lf 59927477755949) (lf 47834326425623) (lf 3178789)) (node (node (lf 6715326495144419672198) (lf 16644833400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 122609909481630) (lf 3539285)) (node (lf 1318945) (lf 69823350956079) (lf 16712016041) (lf 10470088732))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 14832771277) (lf 3219847)) (node (node (lf 29139004465171) (lf 125357211287616) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 1549287205854937112) (lf 3391789)) (node (lf 119307817394325) (lf 34638307581975) (lf 59930162274341) (lf 3277151)) (node (lf 123705863938201) (lf 11806492703664705601584) (lf 15906676941) (lf 1695751))) (node (node (node (lf 92919001391241) (lf 136350985551916) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663461) (lf 15101206733) (lf 3178761)) (node (node (lf 117110136283283) (lf 15436636262) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 16711885013) (lf 3506487)) (node (lf 1286173) (lf 34638576050203) (lf 108203214782563847118798918) (lf 3211631)) (node (lf 87650737709102135901454371) (lf 581699) (lf 1071986469257216176) (lf 1106046)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 12027664488512300269574) (lf 7986667575)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 10994520702001000833058) (lf 12544200348022960848916) (lf 3244315)) (node (node (lf 47832446984211) (lf 15034122324) (lf 47832446984211) (lf 47832446984211)) (lf 11879653521) (lf 15101304989) (lf 3162443)) (node (lf 2080595991) (lf 12953559197) (lf 1908967) (lf 3219847))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 876623) (lf 15839494332)) (node (node (lf 11879587985) (lf 1835066) (lf 11879587985) (lf 11879587985)) (lf 90673421238059478307602444) (lf 103367511405016791359471638) (lf 3309863)) (node (node (lf 48929945346069) (lf 15301853284) (lf 48929945346069) (lf 48929945346069)) (lf 1387141674136125460) (lf 1013431976714764496) (lf 3539287)) (node (lf 18143888220177) (lf 69823216705583) (lf 7449960491) (lf 11543830572))) (node (node (node (lf 1630343) (lf 98967589650476) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 15906611405) (lf 3293443)) (node (node (lf 29139004497941) (lf 1695811) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 14564384981) (lf 3178801)) (node (lf 972865490711134356) (lf 11437512784544503578646) (lf 13134568224772871192612) (lf 3375461)) (node (lf 123705863905425) (lf 11806492703664571285536) (lf 1957999) (lf 14228185172))) (node (node (node (lf 6198790635083801870468) (lf 105565196386356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929608) (lf 1843409) (lf 3211535)) (node (node (lf 99516071190661) (lf 1597566) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 15101272217) (lf 3440955)) (node (lf 51129237069837) (lf 11584834533905444192282) (lf 130857454854342) (lf 3342703)) (node (lf 1351717) (lf 1630403) (lf 974947) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 15637995717) (lf 1693423836756623448)) (node (node (lf 1433735) (lf 15033876534) (lf 1433735) (lf 1433735)) (lf 11678351531) (lf 120960776315028) (lf 3440925)) (node (node (lf 84023517546408279781031942) (lf 14228111444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 1008927826794610844) (lf 3293515)) (node (lf 10805829787) (lf 12684992669) (lf 16712016101) (lf 3408255))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855876) (lf 1695949) (lf 14093889002892771967038)) (node (node (lf 1543675923) (lf 1032250) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 122060287959190) (lf 3424553)) (node (lf 10330573011789929414664) (lf 103915996881045) (lf 6913040483) (lf 3342681)) (node (lf 10625473221738958618640) (lf 106115691372719) (lf 59930162339885) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 13087637548) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 1695823) (lf 3391749)) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 136904298930391) (lf 3424565)) (node (lf 1269787) (lf 104465886920854) (lf 129757943210148) (lf 3359079)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 13503516619794991923246) (lf 1835143))) (node (node (node (lf 42334217805837) (lf 13893009460) (lf 42334217805837) (lf 42334217805837)) (lf 128104447402149) (lf 5839167571) (lf 3326223)) (node (node (lf 117110136348821) (lf 14362992726) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 6241869851) (lf 3350935)) (node (lf 85837127663780156267462668) (lf 35738222026781) (lf 130857387475110) (lf 3424627)) (node (lf 29140078338083) (lf 55531042021381) (lf 811059) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p1856964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc056808d004e00940118007000a10cc1e687010e0619b4330877b0d3a1b3c0c082b709fe16cc4e8843d0c9e1c5c358864b04a21d143b5850a8e77237c00f472588ee10a232cc88711d624fa219c10b04820224045805b00ba27341a7834d0002000c242811d05360d4405780ad011a009c0128023000e00142198333139e1b6c36f87170e321c7c33686650c96193c32c877b0d3e1b443a2876b0d621b2c0c082b704a2274c2d9850b8b8214fc301847f0a151a6e27d84f11239191e3eb88fb014d14a623b853c8867042c120805b00ba016434d805d0002022c002810b0482022402d89cd069e0d340018485023a0a6c02c802300520094056843309fe274432786b104a21e9c39d835108fe1ce429f86030ef61df433686610e4a1e7c24a84c5098e191c409810b02b61d342944765856e155c368878d0eb51d362d6828b0e9a13dc18a88cc8ebf22b43e1801e8e9b042c23f86030ef619b43928495098e277239cc7650e471b24389c8770ace2212366c22d06811b2635089db095f213429484ae8d4324ac21884af89ee056a219c1810d3e199439485e10d3510c646781d912550a6e05780ad00ba016c0458089004e0094014802300b200140018431086612bc1c2816b05361a643b986c8895f1ad43308703079a12bc19986df0cca1a7c36886a08d6b1a7436786a18302112c15b44af895e0adc36986670d420604284869b8c8a1ff43f986818b5a133a322c6451072134e2d684d28c8b12b448b88c90acf13dc2b3456d8b4e275a2b3c1d902b512be2df844b095e060434f86650e52126426284c70ad91216044808b00b601744e6834d015e02b40468027004a008c00380050006000434086830d0a1a1c325864f0ca6195434a86c70e321c8c3a687710d6a1c4c12889cf13a605ac4e88295070a1e9439c80890116016c02e89cd06a20d3c05780ad011a009c01280290046016424281810d361a7434f86a10cda198433286670f361c0c3c487290da60f3415b85bb0b7e159a2b6c75f0ada191442785a510a519164ed85af126915b62b6858b8c5a214a2b6c9db05160c5446744af8ada191425785a11019159e120810b0ace162c24c84c50c8e131c29386410bae1b343b2c80d0b42275a366c6cd0ebf191426946cd82b614a44ed88cf0b5a0c542f6464789a2191c255863c8b1715b432284af100e1ff42c5880a8c8b1684443456d93ae12bc2694567821619142b3856d0932178430e84d08bc311fc24b456d8ada201c3fe880b0fee162e28883910c6d15b6085861d095e221c44585a509a5159e2c089d709a612bc24c84c502b614a4144822d126d14a641f81d91099134e43b8839099f0c5414544af895a24644ed8848895b03ec2788158890b1e9439c80890116016c02e89cd069a0d441a780af015a023401380290046016400380030a0a112c28482b70d9a1b3c368866d0cc21994398875f0ef61e6c38187890eb60f3425784cf0bfa12142ab84ad0952134c320863d0ad215b2269c4d30bc215ba269c7a509a6191430f44d38eca162a267c2410216134c26786030a7e159c3108529101a20442d289d68a532764294891913be03ec0ac49df89f6139449349dd8c5a056c46981d9125d2766440888309b2222a4ebc80d0fe627643fb452993ae276c294884893b7169c4ecc22d0511275e294888093ab0c542f9452989e2127c24e80fb0812221a269c52909a612ac301856b0ace187432086448a5312cc29486030ad6159c31d856d8c42191a257c0890116016c02e89cd069a0d440468007000215b420b84af0c05274e21d81650535274638c8695011a0224003800302d60a5421e49cf871a0ccc36f86650d3e1b440c082b7089613fc2d9843c939b001400180010236093c34387730d69163e2c7862492ff0e944bf49cb8b3e189a4e4c9790d75136626c8628938f0ed431e49c586ae04f4345c6e70f3a1a2a4e1c093087a19dc3cb871882630d841b281a9026127062ca8624937f0f444bd8356937b144c24f49bb8b3e18924dcc511093d26de1d6897d92fa0f3a315c4f30c5526d607783428de319ac37849b38f3a1e6a4d8c5a30abd26be3c6878a935b26043c349ab85e206e41eb49a98f421bae3c686ea934f092c2b846e58cd61b92346c6dd0f321a324d2c0eb093d268e0eb80a693431dec301499f862a071c1f3466f8126019433a87950cdd267630a85710bfe0d6233fc7150cbb024c32e867e9337081419a49998396265e0ed80a6932b1b9431089938cd61e4a2e4c5c90466157a4c8c5c90abd0b1e1068334854319a439641f3858e0b0c0f982a0931f143c221498d8f321c0a4c5c4f30c51262623e8538930f25e43c3498587220f824c1c75713031e743af497f8c2a0bc412583cd12fb0d544bdc70112f31e743734977803e09a4062836492eb003c00c823a92e716ac313497187a225be3c5896d8f1a1c124b5c00b012619343cb867692d3002c329865092cf1b844b2c7790eb9258e18e833692c319ac383495f8a32110a4aec7990e4d256e28a844292b30fec4abc00b087a19443c2871a92ab199436f49538f321e224a8c789129f1e6436e46d781260be433a87950dad253610e822b003d252e2cc825f051525261a08343045603a400f49478a3a110a4a2c4b50c020d5a4a1c409093925061a08343127f03a407b821d003d) (q (ReplayFast.packedGroup 6 0x210c08580a900b2008414e84f1109a11dc22ac42b0583100c221429d8f66211c421884d09ee11dc215841308a611540ad8159039203a4053801f05fe088414e82c0932308cc2d089909327017402d87f302160164257449b88ee10ac24d853c8e0f257c31b456d83b20552155c4c7053711fc24a4297800a0224045805b00ba27341a6834f0482042c05780ad0152009c012802300b20a6c15588df052e15b43fa4297804a009c05680af0112022c02d805d139a0d3c1a688df0482042c02c85ad052d134e23b85f486db072444243518e0e264c30e42ab80b2008c0148025004e02a402d805d015a02bc08582410112022c4e6834f06a20d34002829b09a60aac3fa87fd060e275c40683390dc2199c3ae836d1016278623b89dd8b9a17d21b6c5810b3a155429f880e855701640118029004a009c054805b00ba02b408582410112022c4e68351004202bc1a7834d000a0a6c269836d055524fe20d857c8f4f11dc215841308a617d21b6c5ad065e0a2c1b688c70f8e217417d80a70f4b278c27b88cc86db0c1c18087b710c60db40538865038e13c40ad42ab80b2008c01280270152016c02e80ad02160904044808b139a02bc1a7834d000a0a6c155473984522642363c6830f2e1a52269c4d30fea1ff449f87f689a7277439c429b89a60a6c340c38b079a0ac4381858b8f321b3a269c38d06660ac404186de85370a6c34087fc85370a6c269448587220d0a14dc50b0b5a0a2c18a88c3118e1f1c4a6830301d2029c4f0815282f313ec31640838f1a1b42002c0890116016c02e89cd069a0d3c05780ad004e0094011829b01061e9c3f9858b11be20e400284f101f60b142428505093d001614d80830f4e162c02e805b0fe61ecc423884301161e942a48089004e00a402c8021000a000c000884902f215542ab85810b660a64363864f0d061ac408e8251094e15942c1841d10a61e6e27d86c58852109c23884128b17017402d87f3106e022c3d28089139a0d3401380250052008400280010f3620e419c86e10d8a199c424875d09e215542ab85810b660a64363864f0d6209442c1858a8f3720fc3d98843071e1e6c110801f139f03a41a147a78116017414d80830112016c4e6834d069e090405780ad004e009402c87a70fea273c3fe88df0adb1fdc11385ad0ad9273e02d87f5011601743d28241004e00940148059060e24fc3fb83390dc2199c3ae85550b020a2a3d3c08b00ba0a6c041808900b627341a6834f0482042c05780ad004e009402c80210f4e279c46f89e50b5a273c14449e7811601743d28241004e009401480590042279c19c86e10cce1d742aa8581051627a6185831510b9279e4f289e7060e0a0c4e7c227043621ec3dd89cf1101279e43b84ad1191279642b84ad10c91e9e045805d0536020c3d2808900b627341a683510482042c0548027004a00a402c86c5067227740bc85550b020a5e145830b0f4d05e614d80890116016c02e89cd069e02bc05680250052001400180010eb21d7433086670e061cac1e6837f02f20a5c24b86c708fe193c341811c8f4f215c42f87b70b5a0a244a680e90f4e056249fc307044e0a0a362c08b00ba1e94044805b004e009401480050006000437086e30cce19a43ae872d0aae16cc14c86c50d8e192c327876b0d06047423f84970a12170a3d2c005000214fc2a0825105321e94358436d890e15240b7885d06da08f400c8109127d27764ee89e5044e21dc183828b0b0216742d78889111614fc2aa87590cc21e2431084c502b6076444249e585120a0c2c0859d0b5e0c1c17d88d111a6231c3e380a70a7e15543ac86610f12188426289e382b627860e488cc93bb217442b885f0f6e0db44a680e9127f054c0ec886886db218c3db8289050616042ce85af060221b443780a70a7e071c2aa815b0eb2131433087890c41020e14d80890116016c02e89cd069a0d3c05780ad004e0094011808311be24fc41b884f107e0ce436f86650d3e0db428285d113b30e5431b436d83020db441e493f804a009c05680af0112022c02d805d139a0d3c1a6808311be0a6c1208059127e1fd440687fd060e275e11485a7050d237e1c488df0666274e4a7870293a32744114821f10ca217c3db89ce931b13c44c649d190d61f8c47589190436273e278801f131b03ac0ac493f81060a6c044808b00b601744e6834d069e090405780ad004e009419c86dd0cc21c0c15588df87120f32155c10b0152016415586a10b4e08a442e87b710c60a2c18080a7038e056c3d3c4f710d10aae02c82ab0b4e0a223d2c7970d8d0aae467886b060e0a0a041c29b051e01740548021055620dc427808310710b161bf883c810708cc0b7839b0ba20b1404184050ac51e6e41f838f06810aae14d824100b20aaa3a6c95d0f1119161cd834085570aac285456d86160a1a285c5ad051112160c083cd0867263434e42ab8556221c11488568557276c113886a85370224045805b00ba27341a6834f0482042c00280030002121408e829b08660e341c5838502f20aac41e87230c9e1ac4128850b0ff6090402e80590c89142e02e805b004e009401480590bc21cac333875d0a1614fc2ab450b8482142c2b6880c8e47022c00286c713a62742285c10b0e4510ce08582410112022c02d805d139a0d3c1a680010006121408e829b06a2) (ReplayFast.packedGroup 6 0xa6c4904681829e00141c480ad00b6022401380250052008c00180010d0216042ce85a70b5e24e449a853f0aaa1d6c3ae86650cce1a7c3708181067613fc18e831f02d61b1e363811a8d031a043d3862d0fd51e9e02c80050d0200843d3810b140a279410d89ec8f4f016450a87a7045227b23d3ca1502160164340802102b6280405489f713e2072405382fb0f4d10ce21983d6942b001434089e586de18b443746e788ee10a423486e693bf09541818282800b16b400249838eba187432cc6670f1d0db621f846708d2104c21140058216016401080050f9a015402b87bb13b612b436284f70fbd001e1d283cc800b001c002810b0152009c0148059004219644fa8a1506d925be20d84c08f4b25bc1eb436d82b60db43d28a0504360a244ef828c8f4b221c43f887b0d8a105444281c9014e0bec145825b04ba21cc4c1888886db21fc114828d05f60db2391c0eb09411b3e321888c8d6b0e2c05780ad00b6022401380250046000c00083d70e061c1433086650d9e1ad415887230f2e1e2c341861f098e047232cc007029e00140af810b015e02b40548027004a00a402c80210cb21e944f2815b142b13dc44249e5829e008402c8029004a009c05480ad015e042c0af8005000e19643d28549099e21fc4f2888493bf21fc16c836d86da029a3d2c4ad142a13dc27288e713be0a242628917124211fc4a083450f4a03a412b801e942b152425689f702b605640748a01129a007c1448255142a285e0e480a6942b152400f86c504ae096420a889f125a260e30585830a7e27344c1857293bf253407480c68f4b0de424a889f0e4e198438183cd074a22da32cc10b0152016432c887f110e221427b815b03921b9e053830305160a3417284770bde156c21546598dce0a5c483892b09ee056c0ac81c90cb2029c16c82888dcf0a34373822d09ee24aa003c5ad000d1e6e262829b13bd001e085805900421e6c3d2800693fb089c32247a582f227d4445479b8f9a015402b87bb0fd6276c256879a800f0164085800702f223cc445894d01d20d3c0ac40078042016401180290216053c057805b011a022401380070006000414487a50a9205e4437890f11e6222c1c584ad068a03a400f88bd04b2059449c853f0eca16fc2de843d0e32193c341811d094e10741a786c48f4b05e404589348dcf0a2c02a828d02b203a4500894c829f16b402d814f0ffa285418380590052009401380a9000a1e94145828d03e208a44068a11102227f437387f904be285c1c187fa942f016c3d580ad0112009c01280290046000c000880f04d627341a5875b0eba046c33286670d061a7c370864f03020cec34a84ff063e05aa4fec99304ba1fe44fe880e942b0164054805b029e1e941b787f4942713bc3164a119016283627a862c8f4b1ff43fb86a18b5a20143d586a1014e0e4418a880b03960fa2350c30105160b8c4c2414f821602a40138025005201640a786a10b5a1e92505c25706c91e965048a0d0f8e231c1518a0b0452233c3d280a705f60a2c12e825b11a227f44484a0f8dca0ce2506c2a310ee089c2d68a0b93d20a32504c8d3140f13ec4ffc5af0c5927d611389ed86160a32373c60b063a0ce436d866d0dce0d541d1839507c1274618e8338939b14fc2c185548d43053c002810b0152009c012802900b200844fa89ed0b5a0c1c151828d0516086c02a86a113a228144ff89cd0c8e13940e389150c12281c44d83c107cd281e18e83390db619b4373835507460e541ef49ff932609744ff4a0589e22634501c01f14030fd41fb842693ff226c48d89fd863a14fc2c1833913f7259c2aa46a1860e0a2c02a828d0452159c35089cd098a1394490847f092a1cb433486e3067a27e61c188b693ef10fc46d846708d2104c21246a18516159c4c9825d125a227c18e83390dc21de4350853f0b061d742aa49f580b2042c2b389f30b5e24ba4f9c10b0ace27c60bc892e93db16b44f649ef8eba1de439549ed8ace0c1c14682271109275e12d89d693d70b6c4f3c1a3014d27960e489e38606029a4ebc3bf06bd27360ad81c71322029a4c9c30104b60a2a4c8c46708d210a2352c66b0d491b4e3bc86d28eaf0e444a0414f821601640a7875710b9254e4a987588ac310242b049498602029a3abc56710d1053e002810b015e009c014802300b200840a7836f0e251b463cc875886df001405780ad00b602340448027004a008c003800300020e3419e86db0dbe19b433286e70d3e1b440c082b7056213fc22585b3087a1c8c38e864f0caa1a0c34c811b023a05ac30b836e899f0a3414581f10479053e2d6814e869b08741a0414f869a0fd41fb88c3084e0e4418a83e9029e0d0a1a6c29d0d420d343ab8055099e1f1a3abc757043a25344a480e902b213dc1c888cc8eaf0a241468345068203a41bc801f04ae096418a889111a2182c29f85830aaa1d5c3ad866d0cca1b9c36888a905620dbe192836f06a90d361a681790fd50d361a6894d01d20564340c4fb069f13dc497434d851a0c540bc88d2853b169c14bc22d011717142af4005815e02b402e805b0116022401380250052008c4e6834f069a001414b899311be20e434088371322213c14e85810b2e214429f85550eb2198438182c507990a7602e8025004e02b405780890116016c4e6834f069a237c41c87f3108e))) (q (ReplayFast.packedGroup 6 0xd3e02c810b038212b40028001015a009c0128029004600841a787cd00aa015c3d789db02f61f8c362869f0b3a19943f3875b13990d3e010805902160704256836d000a000405780ad01520094011834e86db236c1b6434f82b203a40ad834f1046253400f89df14250f7e3d2861e869f0564074815b0006190c373894d003e277c05381c9126107060858059069e07045168059005200940138a0909ee02a40858a3306f205bc45b838109e21e9c1ef872f0dca2742519c4f70b5e1cb433486e3067628ae18f88b69413042c02c8a08944717144674a099446056c0e688cc93e70ed446a41c1869e008402c8029004a009c054810b038228aa389c0f50a36127a0e0c1c106f6288c45b436d9322169c1b641c194460cf437188e70fbe240c2d6866903821cb42d7c4f10f4d0d3e0028001015e02b4013802500460d3c2d780590216059a2d7c0590046009401380ad015e042c0008005069e16bc38946df8f8e159c3ef4333863e0e0c19945af80b2008c0128027015a02bc0858001000a0d3c36f83830b5d1b7e00280590046009401380ad015e042c000834f02f61a7c33286df06760c7c2d746e78b5a28022d7c8a90ace22da1a7c34f103216bc367c37b103916be1b58a10869f0d3c2d7837f10e916be1a786cf000510ce373815a869f0e2421940058152016401080050216281c1a7815b02b203a42d781c9125d16be3f588f3129a007c48789df014d001602c8005021616ba3cdc5ad13c116be5038a23125d001600080ad004e00940118059140e20cc44585af071200122d7c88b106610ce0bd869f0cca1b7c19e400582161e6c2d78004866705ec19989550d3d00164f98a08800710cc0bd400180ba016c00280011086211c40a87f3109a13dc0e78002946316a431240038a2e14f423784428003016c0018001000a1fc4506c39d141a28be0768342941b1eac400894d06811406280880a8d8f0d0c1a080ed129914062d78a0c8007042c00080590006061e0798153039e05e63ef88e702f1000e02c810b000a000400184ad1052061c0b3836b8c8620d20c3c5010e4e19843818005021602bc056805902ce0f5c1ea836b1039000e00180f302a605640e784fb125d05e61ce894081070adc04187288007281c41940018006016c0bc87f70d8e1ff400287f102be000437186690e5a1404403880b100a20040c34a2788de14f20c3c51303a60e5c31b818708b6110a363c05b015e02b40138025142a28441bd87fa800705e408580590d8e000c38943df82ce288c466889f10d2240c3ef81cd13ae0c1c05383c107bd000e002810b00b2000437186690e5a14040b38a23000613c448b4167903e159c416411b839e2332001c15902b603d45134001800a016c0448027004a000c00089d10672046c18f868502ce194c34b4a2d94462212515c8851453145c0e789e588ee13dc29e4695839e24c2280c00500b60224012802900060004155811d0d06193c34a81690a0213fc24b46c793ca13dc44284f1004a00a436386e30cd21cb43d349e58b5a2792509c0a7039220b24f2c05913222804085815b000a02a401086e7039e1f7c0e046e793221ebc41684770392277437389e5014d18b61c3837b10b505e6002810b00b6009c012802900b205e4316479b91a6159c497469b851607c4146462d8d361fdc40885af1426201c3cd862d06711e6e18f87fa8d37281c41988d3111607340ad869b0f361cb433486e306720c7c45e4a27839a2322512c25b014d05e602d81790fee20442d7805b144a284c4034a2580b6009401486c70c5b1b8c334872d0c5a1314271849508fe20220bcc027005205e42c0859d0b4e16bc49c8935111614fc2aa875d0cce1b84363c00500b6022401380250006000419e833906f60c74363816682f3001408580a900b200840bc8833121e1fac479834f038305640ad80e70382007c053825506060a2a511c4f7039e056a0a7c21f05110016085805d00b6016400287f3095e053c2c0805d000a009c0148a230b42165c42788510c0e27343ac86610f12017450e861c944716a44294a178c16285a510c9510c39287e2aa875d0cce1b8419e414f80ba016c00287f3021601640a784ae8e0f17341ca8706942f18744a889d08d6b0e6c1b7c221068d053e02c805d000a016c3f9814f06de20e442684f708ee10a450b86b5143b190c42a46b580ba001442180210f66016c3f9810b00b212b4424884d09ee0564074801f0d6a286c41b4a178c0e1824428841b10950dbe002805d00b202a4085805b0fe61ecc423836f106e21342e684f708ee17d40ad82ff142d286e110864494331e6434e4a1187ae27c64e9833c829f05e442940058b5a016c002814f015227c440583c702de13a423b851103b927de1cd89f58b9a18da2f7c5bb0bdd27c602d800513e220440a780250052201c40589f5098a1374404860908fe125439386610f12285430f49dd861627720eec5370a7a06940ee49f5800a016c0a789f11022201c40589f70fee01644fa87f508ee10a450886b5142b190c4094a118c0e1824407841b1011281612f828893ef016c002836f0fea278440549f1800a016c508468189f218b2002c5ad029e00141c480ad004a1a04013833d015e1b74330870307ae190c1b7887113db24c44f0c30b13c1279618184ce8f4f131427b84e5122e) (q (ReplayFast.packedGroup 6 0x23dc4898947063e1a7452181f7133628d61098a3510a9292e0948362949314fc49b4a47825a0d92522c0dd0929290e4388a3f873e18da51bc88d146e28fc49d4a418b1a157251fc6691252165c20d88f71226110c2be857705ca172c23885f5147e108426e8930947f244c3f7845112621374513836b0a6d28de44688bf106a0e0c071831f066e1b74330878911ee244c2218607146e204c26686210b02160c51ec9370b961d6a51bc8f71226110c51b885512621ca647b891312b61fbc237872d0392172c2d68728946f181c4468835117e0e0c071831f066e1b84333875d0dba19843c486db0cda1dec47b891308861fbc2c386211262256c2378a370e5a265c2e584ad07420bfc2fa85a1126e083429f89cd0912180a3adc4050ab91a563ad861e8cd323dc48984430cd2038c06e88351026251c34a872d126128d64d8893688b70e5c0e6863708b6062a334c8f71226110c2e588bf063e23dc4898443146a19a251dc149050528e62d685f4946f256c0ec872d89ee289a334c47f098e182419b86db0dba1b8c33686610cd21dec3c4872d0c061884155854b0b020fe42ae8936946b244c47b837907060e0441a8871128e28ce2ea86368d8f23dc48986c7088528b6203803908b9287612b8360942b1d6c3114a13881e158a508c20704f11c761be83ce8cab10f432a871c8c9f0c9408681110c16002c326864f0cee024c506c24707660d52504c40309ae12724efc5810b12157c49b47918c4604f43c886918eaa1a424dbc5890c421e3c33386c10f16199438281b906f226dc1e682730746090445f800706c2229a4dbc2f1073621c24b6c36506c2042c1d1813d079a25b434749a387020c7c4cd49978392268a4c7c91311ee257e49888ad92b618da3cdc61504960d523adc951066d1d5e025804d06b11cc62c2824b04e51b2618e8387136d171e2568451088512e64a8833488ab037419e423f8f3a1cc211cc239002208fa219c1d506260f9a1b5c1a5016e029a1a7c6050c86187a160c2c1086620b41b584dd1056182430f8581104e208c41a8643103e0d3c41785c50aba1014221434f88ee208c41385810b12205418a834f0be90dae1608433105a11dc364861f08aa12e41b5881e8973209c41187af0d46072c25c44558b0217cc2fa84551062160c2e2882e88ab209c41187af0bc620d4321881f12b614dc29e81a5132d10ce4168581104e208c262843308aa20ac20d8477084210a42218403080a20a441784cd0b121fc403a881488ab131c4148581104e208c2e3882f0b1220544118827098e20a44168477098a132c3f8807508a91cbe09280a68e2f06bc1e845c7881215742e38442886713144168581104e208c3d788310b0620bc23b8433105610742638421081220a2219c82d0b0620bc2c38815098a209c4118717105213343f8858108651ca60eb89e30be910ce2e2882d08ee01d4215840d10461ebc2af821f045a007c0918075105a11dc2fa831708651c5e204898f09391c1e20d825f0af91b9e07c84a08dbf01ac20584268d8f257c36342c185821b2630288348583209c411861d0c42131441a8643103e20b436487f1099a20a428882c109391b2623b84c5104e208c0ec84b992b614f201ec039007a055425c84228d8f100c24e46a386320c1405346a1816e0b74053464b8c961c5c21e448b8c06122c2a8469f825225ba34ec31f06f60cd2280c53f0aa512be2ce841c895b18dc1a7c5cb08850cce05780ad07a90b162d885b50aa1069e0d3852c838311fc25a41878bf618f202ec9670669016e445820d1269008e3c68728800b18441da8356800707641f4400180ba001402d87f30382017402d80050fe6042c02c8001078e12ba000c023004a01740568001000a061c057883f102a0b1450e8002838328a4426418780ba016c00287f310a600a627d8a30804310242ae400580b6001402c80a9030e1ff4350805b000a008c0128027015a061c3fe80010fee00841cb87fb06661fc2010c05b000a008402c8029004a009c0c3850110221fdc3fe81c10b5a200440287fb07021fd41a78707100d0d3e243831f07021fd419c86e10dc6199c334875d0e5a0aac4048739069e131424c850513e9070602d80050fee016c00287fb00b6001401280270216000418f833b0db619b437983730746204c1da83630ff1061e02d8005004a009c05680af0a0220440c387f7038228343f8837f0ff50db638c843c869f200440686c5139a106c40741c1800a016c0128023000202b40e0817b0fe21eac4008027015e140440881870fee0e7436341c180b600142808811142a1a743308703015a02bc1eb4187830e0e1c3fa879b1015061e50a8a1082cf19a435140058002042c056805d0152009c01280290046016401080050382061c0b380f302a6046e0e6811a82cf059c36f834f119a239c3ab434f86f213dc373894082cf1b7c256834f06da1cbc0b3436d8dce1d5c466434f895a13dc2b381670dce056c0ac836d02f60724074869f014e253400f866504aa1d6c3648289139a167446841878382042c02c8187069d1e9e1168344869f07041a784f70fbe1e9c1bc88e712811e9e1a784f700b2042c0e084ad000202b40128029004620b4397c17b0d3e199439487a6869f07041a7872f0f5e0dfc3e1472f86f21cbc41189408e5f0de41bf88ad1281) (ReplayFast.packedGroup 6 0x177e23285de8a4f118c293406580920192031c04900c510660278418882f013c20b411f8096047a08ec04b02390dae235836a80ef014403b413380a604ca097c053025d09a602a826884cf0154133426b80aa09aa534ca2d122d14b6235852c8a5f11ac297441d87ee10722f2c46d0bc9069e23581a694cf14fc2b84a6588fe045425a467b8cf6024a344c6890dfe1dda326c64d00151bf638486fc8de71e7437949eb816e27aa4d0c12d06c51dce2a985ff06711dbe3ce89a0862314f429c84e10a5d0bfe18882ff014d1c6621e85df0e321e5c3b746d993661e1a354c6d90ee61aa2404c4c7099a2022161c45708b20b0a531c1210211256e458895a94c31fcc106880c889f113c22b85f094bf149429189c28d4f024c33a87950d4d17b62eb85ec94bb049c29584bc94b711ac233853a8cf71dcc33d44b1896215ca52cc4cd1015295e0fb828694ab08344354a53863a1e6a516c4c7124126de4db8a2c88270fd42094a51863a182c2c4820d04a91d3623f84c70e9a187a527c2e90be112362fe848d0aa9293609184be947b11fc2494a2586c60d840928a24946b096c1b04a2d8bea115c2214a27818a00fc08449ef8352029a350c6050d411146228844f084127b61e083bf014d279e1098205109d266e18e899a936f0fd41fb842093630c4c4a4498f847e1e1a4b8c06f017525364a6855692db11b423385f292bf0c541f3495b8f86029a4a6c3f90855250618b8073051519263ca864900151c363c2870c8ce71e14339474d8e9a1242453c93b0c2a229a393c9290c2e229a360c61f0f121e6439380e30d821a52390c721087923d618f837b066d235618e8358915b0e0c19b478b86ca0d8c17189e68eb725c430f45458a8a151c4ab472d822204344b54729841a2742363c3390d831804249430d822a185c1ab42fd861a0bf4053468f8f1a1a3a35fc0070d7e247a349c007123e1b1c003891f09d224c2335c66b0d251afe26286c68cef13ac31446658cee024a25cc68d0285095625c862084030e7407f8342838b14f4226849c82db1c14375879a800f001c3ad408189ea18a2003c00702da215451a88d5038a23dc489844304aa263c1ce86310c660e6c41a8871126211bc1a28729019228b433285a10b2e24dc49d82090402181c1fc89b708ba204c04081d70e5919962378a2d098a13342638a27102624a40a281d70982020420f845c8cb319643604007838a1e2c0fb81c5106a263c19f89310c6628d446a88f71226110c4f686310c6607141cd872902da215451a88d5000e131427a84dd09ee24f449488130c1226dc2d08936800f23dc489844308de18c431981c507361ca42c0816d10aa28d446a887105e222fc1bf86290a6e289c49e81a50a5e16842cb89371276181c0038813099a26da003c8ad0d7e199438283cd000e0e8c52588a6915b09e43988059114e04a40ac472982da28d447b8913088624c423785eb0bea0b7418d8097016e262429e84dd0a5d199e33386c084ab05b442a88f71226110c2c08589147905b60b68973127905b647b89130886071445689370fde1ca426284cd098e24c4409892912b611bc03a8941073a18c41cd872d0392265c0eb816d11ea0d1407480f7028a007c04084c104aa117420f828891eb25044a6833f0246031a456c5cf045a26c23c5c39d131d0b5e4c38620853f0b5c14f4729946a23540e288f71226110c45f878b0b02160c49d85cb08e223d4438837d13de24c44ad88ad0bea0e741748317106a27b41e687050cca1a3c394881303ba036426e813d12520454453825f12d91e2e47b89130886172c3c5895e93df0e8c1d28a4c8f1716b44f786210f1619943828a3511aa22fc47a887106fa23dc489844308e2172c0e2839d0c6620d42f585f505ba0ba42f2893113da0f3400383a3149b229c51bc25f06c127be3048a4d125127b60d781b90e5a204a4bbc7a50c4523d62d689ec8fdb0b9c2f9477b803203144bb836505c60d8a327c143027a0184327475d8c1211fc310874d09251d662e7872b880a16842ae466d8f1a1afa330c233068d194e2c6855e8ca328dc33087890c4217dc2fc855513de1252100c1c511ee244c221844511ea1fb4488839d0c620e6c41a872b040221c2245c37f149d08063c387890cda19843bd87270eb2194424a8499042a08042fc85fd0c021204241875d091519463ac8727146e155407080d10bfa15042a1800b0922194428386530e371c6c21e4a4f83720f424c7c8f71226110c2e5898e8ebb16f44ab472b838a263c527875d0cce188439585f90929293e1cd8871041218842fb85549487141431b4a378e4e1d644a346bd8da21af251ac1c511ee244c22183910b96257a4efc1290981251e2aa85fd092907160e2875b927a18a427a89308dbb0e8c1b0466989ce18a2256c4f90c51071647b8913146e251c0e288d5072e23dc48984ac838b23dc4898a37128e110c0e284c5099a24c4409846f039e14f20e2c8f71226110c2e588f7122628dc4a3888d0cd224a42218a430dba198435e8789146a071451f885510e20bc4527858113be1d6c11c4a4f8c4209cc30382411276106c2cb857c838b07142c0859d0c421a86303893a838b244c3f7893108e2137451385eb0bea07143504a4d8c0e182c49d8707114d28d647b8913128e07dc51f8871040a28d2521c8bf06f6)))) (q (q (ReplayFast.packedGroup 6 0x9da569c869046624aa568c7450e922b3e1d5871c8f930b4431d4141809601240a0474987220e7440f474587360e7440b470b8e42192c32d870b06561f2420044478926111c24a46558caa1d24286466389fa198c33d87450e9e149c23f82ab0926111c2864acd8b7a0db2281c48102ca141c27e850295970fc41f68494959306d41d483d0958f0bbc1d383ce958b064c4c4813c89fb120427e84929587037447a4989833626220c9c193032a18f2560c46508c618e2246c32b03fa150c246876e957f0ffc326466d8cda2a444294abd902a0e7455dc6370b962ae64238ab895530dec5544ab98026007400d8750956f0e545564ab587821a8a336ca91117a19b449e888b063e204448e80dd156e0ba43658379066e253c3818ab511a60eac178848b10de0e7c4194ab581ba0c7c1bc83370db626cc4878397106624bc55a89350b8a0ddc23985390be217d429085d70b1a18e43068938956f222c18f8811123a03743658379066e253c3818ab711a60eac1e74ab79022247406e831f06f20cdc4878397106624bc55a89350b8a1cac1bb4ab58dc60a8436d89b30dca0c7c06e88f108ee14e429e8521098a1374493847f0c1e2914249871f0c7a18e422385070a7e15041db87189567042c09e4989877218f2336c8bd121e2044365837907220e6c1ce88d310de20cc17881b907ae1c0438289b30cda1a4c3188377075611c43958935041226241398241156624e4306863d0a4214e44974ab38b2e2aca4c4c5810b0a17ac2fa89390bae178c18d863f0a4226244974405880a2902559c5790afa175c20d863b1563183c493479980261e62557c3ab09152ab61f483e307820bf2540c8c715012aa647a83ab155123de00988f694ab081452a4aab8096012409f4aa993a60f42553c7410dc12a961d783b10cbd2a8e29f85850aa52a862e68a88953f138c3144a9d8b9625fa54dc5cb05c52a0e43f8a82953308242a94a97821604fa54ac1b910590b8e44c801d0026006c3c0426986ca0b8c0f8826895270b8c1344a918b52189a547c65f0e220fba4bfc01312fd23be1ca89b68d97243c31b85478b960dde00988ee8533024c33d86cb0d320a640b4837683df0a4c2a381ee951b017c13a4a8b85e601ec15b4a8990c6172c532c01314c927662e689d8950f006c3b04a858906124a541c01d0036004c3be4a81803a006c009877e94ff26a431d4a7d81fa03b43c14a7b875a22fa4dbc8b1136d29e606e833694ef137c4e04a7589c61892539c63b06ee0b4c2db80930eea177a537c221068126de53789b693eb0e7c4fa4a7180161b2c14c4a6f8c6e17540094a6d8b2a189a532c01b003a1d1a03cc079056d1c76178871c9403007400d8784936f18dc2ea897f803a006c3af48f7803a006c3b34799803a1e6244ac63b0bae15fa01ec24700790ece1d9889491e7249c26e892e91df007400d878291d718a4437403d848600f2473c8e3102e0df440e48e386fe0e2c42d48db85260dc246cc9c1101d230e3088354912b0c94148837090f724ac2c4884c90832114420896a90bf239448087dd12d5210e18482fb12b5208e3c284cb0ef1200649084cb10151f5e18e87af066e1f4e4a786e8817701c423d80ba88df100c237850f08b91f36190832312d1019e03380ba8f93150c3b747af863a0d5a3cec31d06a91e6600d873a8f2f0fd4251472d802a1cb2018c4e500611e56192897e8f1b185c532401f8fbe007a3c2c7ab0f191e0e3f587848f031efc3c1477f8f8e1e023bec7bb0efd1cee3eb873a8ef31f6c3be47698fce1de23b3c7af0ed11d863f187668eab1fbc3b047518f661d523a3c7b70ea112be23484ae88871f4c22147438fa21d0a37fc0470dfd0fde02b83f687d71f2c1f5441d88d2107220cc7d30e8d0fbe23083ee882f118420b43ef87de106220bc3ef082d110e3e68442803b007422140138026110a00dc01b0885007e473801e8f1b200400f478591e6007a3c1c895003d1e06461801e8eff21ec00f477d91c6007a3bcc8ef003d1da6411801e8ecf23ac00f476191ee007a3aac843003d1d4642f801e8e8f236c00f474391b2007a37fc7c9003d0fde1fb801e87d70fac00f44418882007a1fac3f5003d196e37f865a8d731bfc35c443d8ea210f2049c7510125002e3a8800a8e7b1e1439e46b38f0a1aca342c7850d091c463c2871086db1e5c1b6464d8f2e1932384c7970e8d198e3ca86628d871c2436146d58e121b52356c78d0d5900be3c6802e8d571e64355467d8f3219f232bc7990cad1bd63cc86f48cf31d5433c47358eaa1cd233ac7790ce91d063bc87608b731e742dc45038f3a140a0f7c79d03dd180e3c086028e3f1e0c30146ad8efe180a355c77d0c0516e63b385b88cfb1da42dc45038e82140a33cc7430a0510f638f843c83df1aac0f746758d5a07ba049c67d0125198e33a80928cbf19e4049402f8cc600ba32bc65f005d002e32b800a8cb7196c005477b92da26da396c01b0ef500f6025872c806300c401e46c98c221b2238cc4650e3115161f985448ebb131c3ae45c787ea171a4bfc37d12fd1b1650086c48cdf01243374a65899229920e2c50f0389116e28e845a928316b44a04a6b83b2279236fc4f10dbd14062c18500895f0fdc2574005864a00124edc07513b5094e0268252849f01341274251809a0942200c3ed0801) (q (ReplayFast.packedGroup 6 0x181c2c3861c968f1e6c12585ff0ae12d162808b4392a618825a0c31d06692cfe174828a967b06bc1f34add8682087456e4b3b848e090c4b54b3986f20d0259bc40312fd2cd609f8b33819a036c326426f863a258437286f104de0f3a53fc6110afa15dc12085d714fe1e72598c0f509492cbe109885a84df0d5413783349463035c0dc84b989720cf2277c4ef14610bf6332865f0c9a1f340658336838707440e189ed05f92cb6019803f05112cae118875e965307dc1a342fd85fa0f82593c081116d04be26084bb035603140974b2590ea083445c4b2388fe12ca33fc55500b219fa590c0f3068512f608584bc95f303e4250803702b11b9e20586e6954717d42f582dd0bc917e61068aa2807b18042fc803c8b37166c31342c7863a0b1a4dbc9b710b525265908af913da070c4a483e09643074418983e8963f03743eb4b1d91622a7258dc8b1162d2c663b786da962f14544bf4b1581f203ac3af4b0d936e22c45864b138b8a171c2ae4b11845608743af4b0f8c861a4a586c51912fd022e2d1808a8ddf0c34377878c961718440718b0a93c70c5c4f14b0b87120eb43eb4b09863a0eb41ab4b07807e041233fc3f9084509262b8856f049219fc20b426984d20d8a582c47708552c0e1c486431443288419b4aff82522bfc2b340d580be03540a148ad81ae22b2397c9ed06c20d8c132872e8db316f436c4b018226043c4b54aff83b201c44f683e695fb0c9c194864c871f0c3c1c783e88e6b0b9413346ef8e6a1bba579c2350e8d03f641880fd15e52bee096896e8537132414d40ed873203b41a34a3d899228f257cc9ed07c52bde06482aa95a324045684af588362482579c83101da1da236cc54115310ea636c863c831f0ea40c783d095e303f4076873a8a870cac2a186aa95df0cb424186aa831f063c1b94a0d864a2832576c71b0a8625a2575c2ef075e0f3a574c6d112ba0ffc107894695cb0ed431d4adf887a1db2568c7dd11ca270a562c2f7037a0f5a55ec82d073221a255ac82d01da03f400f4855800a21c2248c3f107da12423abc7570f7919b62a18ade82ef19b40bb883d10921fcc2668ab51072037418f8abd107e276441b838110a92af618f80dd099a0dec42ac6950c0a215255ac4cd157620fc42a834f0f2625843728ab5107e276441b8abb10720e045714abb87222aea55acac3107221545578abc95130fa455a83e29423017c50841f983f2090c139403d86aa00f41ab4a87837a197a511c05f041e09e24d5c32506e505de3368177116626ac2c485871232246c2e284050f3126ae4038a2306f22a1c3c989610dca26ac440831f13460cdc43280d7073e20a24d5c37907220e6c1ce88c910ca26ac4144a878c461314294891694e7148431e4a238c6e28562e5879991f61e620bbc66d02ee28542c48587101a203c38685cb080928563fd88130e560de4302861d0f2625843728a150fee0c7c4d183370fea038c1cf87f0942b0e441cd87fd14032b3c3fa472b8c6e172c386c805002628020bbc66d099a05dc458869312fe181430f87930f121b944ae89770c621c342c4872b11711c361bc84cd0e1a21d406e8a1508aa18040fb820d148a22e41fc856292ef172c31b470d86f20e441cd839d1152216c40e82f1037225da0bbc4cd000e181430f879312c21b940bb85890b0e1c341bc8ae314462ba44438889080a2a0a511cad107222abc46788d114461014540470d8c6e19562e2865482ef1334302861f0f2625840bb80dd01b21c345688ae510311c3606e863708021b562e58a82880303241a1437585e609e2129c5cb150105de26686050c3e1e4c372896102ee094c1bc8ae315ca20645578877072a215c53982b5910e2ba43958a8282ef1334302861f0f12257456587930cd62aac3c389b3158a2b04361896104a60de41c8839b15a2140c557885d150e06dc53988cf15d62a243328a81088a0db40bb85b10c72233429084730a7105de26686050c3e1e4c3358aab0f0e26cc5608ac5036e1b0c544865f0e1a19943c4895d0a060de456586d50de60db414a82b500fa100424a84990c0205dc1ba4aeb83ee2b362d0855e94e71334302861f0f2619ac0db87870f1225742818acb155626cc5628ac10da21b0c36a8209128e2a241fd83ff0cca2b3453941b780c206dc0a14a89876e0bac31d82d504e529ce104860513662b0437985010aa62a2c5394a87899a181430f879312c22abc3c3878912ba140c565866b155626cc5628ac10da21b5437985bb144608245434253899a181430f878912ba2b2c3c9866b15561e1c4d98ac515821b4436a86f30c6e16ec2e2865504a6140c2e68a8904120e14543c9470a02154c54583fb07fe29ce2ff85fd0a820db4385866502c60edc53942538c6e171432a85bb0b9a094c5444655920e172c00e8013150d094e26686050c3e1e244ae8acb0f2619ac555878713662b1456086d10d86082428085530bfa150c2a086550c7218f41da83b70bbe1dc43bb86b30cba094c179827295d3171444341c18c120702573c4770a712b961cb839f10ee2b3c42b4ae3863e29e2570c3bd077619923b9c5bb0ba222e4106877295bf07f42a94add81da03f43af4adb86420c8c1058ada8f2306e43c84adb92d22a9256cc061037a050a500c80514012b5e18f837b06e5195627e8493088e195256ac273004e) (ReplayFast.packedGroup 6 0x297e0258b009463118c52f412b802a04aa420c38914611ec63d888408f172bb43c5499189ca1a7a421c593108522b6305861c8e5b0c7c45641ef865607ba007c00f0e5925fe4bf899094f7169c53d41c1898e0702520c5c514812bc607f8af094cb218c5324377921e0dda257c057095d107602b841c917b2c9c45e4b5989ee2c125a9c39116251c7e378871e96a303140ad4b3781ee2cbe1158344965b0e941e84b1d8b8a00823b9c25f0ee52c5e2d3855c82632bb40984b15872e147431b4949872e2522586c12d098513ae40384eb10152c0e1b281a906c12bfe2f285f295db014c02a83649567097c1b24a9d8c1a0ebc2ee863a94f701b4117828c8827114c2094a63893e127407783f4825727b409580a69487202c48b84c9124125fe21f846708d200dc210412b82560d8a4a9c0730519171e2e285c70ac524fe26a89b891ef098c1b248ef82ae00cc0ad4037806e104a455c0e301ae201a421c22f043e0fdc2be4827904e23da1d4c605069e0eb41d44547921e151a3e1c0a3014a0f123e0c22506811afe1c283728207006c00981028ce30c7430582548bdf038c3ae452989d214a215dc5fb0bfe0aec3104003800622da1b4c54115d90d9e189830113da029c044c12506cd019609484db0981000e044806511520c5403288a9160617bc59388bd0ce21884262808911621f0c35f88bb0a7e0da43fd81d9060e000c1f3885b06f20e8c10987c11166038c26388b500ea2bfc0ad888f02161f5a3e0c4c516c90da603288a9160617bc59388bd0ce2188426284cd116614441b488ef165e2d9235fcb1d0d7d1dce2ce893e8d7f22c42cc85f508e625fa338c0651152022445886708bdf022403288a9116217bc338c581062a2a7426945ef80ca22a43c986e5164e22f433887fb01ae17bc26688b30a220da44778b2f067919c603288a90f261b94044830710b60e34109833d0192038c459865989da26e2183c395060e000a2f7c0d70bde084c42d8b1b00ca276445445ef8f121b444ae87930dca0cf419c837906d217fc30088b30aa6124c2dd8a4281132c9c45e883d0b12083404487fb01ae2c0c2f786210f261e24372895d0da20cf419c8379071a0da4300885b11661dcc52184928bdf2c9c45e883d0b12083404487fb116e05bc19784c5099a132c45988b50a220da45b2849f093a14fc20588bb020603144b7449b84e619643104089811222da1b4c379071a2c3442d42bb92a6154a044c065115222c458b8a6a80cb2c9c45e8b59164e22f404488b306d222ec303858301c60aec1c487c1115622bc30e879312c21b94335833d066e07dc1068203042e0c7419187cd107a210c447864d074619c424d85ef0ff606e40a183d7015e01922f7c7c1115e01d42f78aa5117d126e59388bd098e1334237c8b514961fea1b4c0891166038c1c48b27117a0da441e8589041a0cf44a7878908de2d6a1b4c0891166038c1c48b27117a126c3fd81b9099a2c0c23786950d7e187c18e83d10f26223c1d1866b04be2acc1b4449b8b3a2c9c45e849b0c12182c45a8707111d126e03a859d011222cc071838902de0cbc45b84f708de126c18e8b51111e097c1b28b2d14c5126e59388bd0d2a131c45a841b0e49022645b849b041a20f404488bb0426216c2ce89e08d7f1c0c382894f135e0cdc2fd861e8113126c109885b041a20f410b820303ee0aec1c48b27117a1f0445588af0c0e160c45b846f0c3a1e1c3c9898112c21b9433586a510861afc3fd80d703720cdc1eb83230f9a2d7432686970ce2022403282fd033204ea421c6070c3a1e4c4b0838916be0f3a35fc07509d222c43e18a7b111e1afc14182fb1086265c5b446bf91621f0c12d8257132e2c540ae45ef83760f5c17485ad0519126e5b1849b129e1e245a98b27117a2d8430286be89372d8c4a7878905762c9c45e85810b0622ec24d87fb116e2c9c45e846f0bde22d430484cb0c3d17be23b84e91162106c59b842089372c9c45e85831176162441e85810dc2259445887c309e201d42f7849b13c622dc23b8b0507f2155c2dd85f4893701d427886db12f22da4447831d16d622dc278849a96d304940ad45ef89e22da459388bd0b1220f403a85831176160445887c313c622dc23b8b05132e0fe42f185ef0aad2dae59388bd0f8622c4278807516ce223c3058155021629ec1ab4b69839222da0d0c15d034205625b3c25f051605740ac81a113c52d4645887c3063a2d44447825f051627ac0ae4b6385760e2459388bd11621f0c19a833d063a032406b888f0ff62d8c2c085890b0620f445d825f00ea0d94145812513c52d8e45b85fb164e22f4237861d0f121b442aa83f916c52d962888a1f893e127406483f9143d2d8e276851109492d8659388bd129e1e245ac861c811302240dd80ab02f6060427f816a96bf181c1c4861d0f0e1e4c4c089610dca0f440d981bb16ba197c4b487cd16ad2d7616882cd0ae12d6e581861c96a30c7451b888e96072c9c5a888bc88df2c9c58788bc857714fc45d8597116e11dc458897f117e17dc2ff83c702de0cbc59388bd0b9614542fa863707420aec4ee846f107a162445980e316052d6632188be96af033c19b4b55840625a22e4c58d0b912d4e59388bd069e22fa5a8c605117d2d3e23b85f2969b0d3c3494b4b916225fa2f6c5ad0bd907360e683e89693))) (q (ReplayFast.packedGroup 6 0x4c00d801d0ef1260e00d8013003a007a4bfc013046d103e208840f12fb110c4b6c01b003a0fd24b5c01b003a004c3b4494988122902489c4dd0a22250a487c40b0949242e02980570981235e029805506bd070e0e188d6920f245c28b88288c2724ec30989288a27279c52a883685bf144c3c8405d80ba0b7a481c05d136123fe02e8b5291f701745b0436780ba0d9a2e3c05d0b8d23ce02e894882070174081412b80ba04aa0e1c05d03850e4e02e839291af017455648c780ba2c4a397c05d0e5d22c602e89e291330174544487f80ba2ada009c05d0025006e02e801a803b017400e486380ba27b2423c05d13d50c4602e8310900b017451242ff80ba0bfa3c5c05d0f151a8e02e86a28ee701744cb44bf80ba2662053c05d014d069e0d384be80ef01dc34944df8c321b1a03bc6110c0a137c452860d127201dc429860f0ee6249a3e7c49d0082127a26fc7cf0c1e1834402892509be24b2402c7cf00ee183c40284df0b36212a402c59b00ee21323e7c0770c1a27044ff88508e171444385849c8f23135c4a144e38a2a0dda03bc0770c1a138c38ac0811259138e4e084e30c1e13d4490470b88060dda03bc70b0c0a183c493860d127224bc13681350e2a106c2a3859708ee0ddc21485f5080e01da38ac6050c1e249c3068939125e106c2cb847708411c2e302860f11e51b2628d8519104d1af61d586bc8d8f0dec45e46bd86f60f42339c3a5079d193e38884168c5f196c38a446d822a2c7a0f2c1e512d5037e06f833c88d71af413a4467873a2c8204dc1af02ed017604d846d08ce01742d485ea88bf2ccc332443f82420d9204dc09b00ba119c23685ea8137243c04d890308ce017423685f105d2242c2c0843f1226190c30e879312c22d2c233846b087e0eac1ea83cf035e0dfc29c8517104d106606b833c80c7018c339865e83f3092c1a9409b80ba119c23688c70136211c18a85f08137231c2c0890f00ba119c235843f08da026c44c89030be20ba4187886316d6106441389130a0a144447d862f0d8e1e1c3c9878912f219ac361895d03f2193c22f880509c223fc3ae80c901c6121443f445f83f2235c3e7845f1422036406681b7092600f63268ae10079193e20c851111f618bc21f846b08ce2dac41388d70f9e117c29d86c9035e201406a80d90c9e22c2317c4c5099a1e42051c32516bd026e463809b100a028c31789028d8f242c3104469867a14141bc8636814711a423584c50996028a317c46700ba11b42f8830f10c6242c04d88050b0211a4235843f0c421e4c3c486e512ba2dac41384190a0a144447d80d90eba23fc586849b10fe0814363449b87220d0458383428833119c235863707ba14e204dc58112061b2448584c50c421e4c372846700ba11b42f8830f10c610fc04d887f13462d2a04dc05d087e0e4431b8341139e0d0c01f841901e603ec0f8851f06ca051c364405d8b8a026c548805d0b9a218c4878907120616ec24d880508ce11ac27b862f0a6d126e48585810e1623ec2668b430935242e30289128e17119c235851109d214da24dc5971215026e548890f00ba171404d89070b1216ec233846d0be60ba418788630412126c48586070a021b443c4862112da240a24dc9070b121c2c48982410c0a240c24d896d88ce11ac262897f0a2214da04dc05d0b9a09b404d47c3935e187a3c8c8050d93076452d4631841a09d202ec5cd00b9028e25d88fe80bb211c4b9890f0f86218c2dd846708da028c463831516da17cc483859904fe242c45880a510fe084c18f838100ba1402052c3910681028e3e18973121e195443185bb1226028c43f82130482181432189831216166412f896d11320ba436440a38b8a02944b680a304f62ce2052c27f0c620d02051c43f12da0ba413d834101460e7441340a39226190c30283c7048202940518345019222c41e183ab12fa226412f825706c6242c08580c50b06106408080f712fe1e44402497d864a25f2461c31d075a230a3e1c86316de242c32a87c313aa22642dd8973130a243a4eac7c3014a028c1e183609307160c4c149858b0622c4463837d064a0e944898643115a1e1c3c987890de625843688371079e0a9428047c391622dbc485853f0b76119c23689d5062a16043e18379072221fc18f821316e11f0e458853f0f862dcc43f47c3869a26141a083430f8608ac1b280c508312dce18f821307022dc602e85528137029404d846708da0c6c2f94b6f8b321c2a4c1c9830a012db62d1831512d90436194810d06b125fe262897e96d7074c28b853896cf09044be49c9910e20e42c4888a8bf72724398435b92660834444435386b617ec1a94b63909224642c4891c816b1a3409e4077816a01da2fbc5ff0bee0d52509c4c502b9174e291863c8447088c2e98a1296c3175400e4b5f876a230a06fc0df0f992d6e06e8492968f036c57440cd819a2a12108c2110f99283e507879293df257436342df80a20fa41f182db016a27ba08fc67b0d0e047a105cb0306c207d416f83c283f7082c0fd8968968714fc5a18a988d4f1a9c0df468b8d160d5a59dc1870f3515ce2c285729613184458445738a7e18541258729154e15ca3a6c6090e991c2e234846d0af50fb61f6870a8cc7118c33143938b322d9a0e1c3930385251630b894487e3013459d403d87e200f2580c615168d) (q (ReplayFast.packedGroup 6 0xb420e80cf819e048409286de819f01d45b98158805b04a40598a0b01d62b82005c34f0f1225743c986e512c21e1c4d989810c860e2406780e30d821a5419e85090a0e17fc3008321153a125401686490cb6002c3e686af0e421adc5bd85d9049e0f7c1e88571154a160c17a821881cf24bc30d80ab01ce05343898a68829b02ac30d892f110a23343ef8b6d029a2c64495414d919a190c03a898d024a0d3c3c986e50fbe291c0648b93067a095c0a68af8948f23343218075069e1e4c4b08b7102b926360ac815b0192210e0d78aa9116d1a7e27988ce8b27263407c83f68a5b097c2c98843140903c612f812913be291c2968a0b0d3e0fda073c0b301ce03c236fc0750b5a22c436f8b84971b01d45c5c4090b4e109a5c3c8b10515272e2d689ca970b1a6c5014b7d80ea169c0a78429084e1034501812102b602e43c540f1825202cc4ef8a0b01e20fda58cc0751632169c0a78a0301e206845ca48d7813a027c1e188d6963304840738158945b0c7c58c461b8c3602ac31449cb88f610a230dc0ab0c3624b442688cd125e28b44e580fb0c8621345c38705135e2de6321861d129221ea4e5cb570c8629a44e5834e945b24bc44288cd0c8628b42e9861d16eb160458e887a945b24bc466861b125a245c5ba834f132228b25bac8850ba723344978643109a1f744728901026a1e1c3c986f312c21b942e98b8e96af04a405984c111ee2d3e0748ac781ee0fda42fc129016623dc5b046a592c21b942e946978f26187230dc135120223943ee884d119a24bc3218697116e186c44280e901ee007c5a4879312c22b3c50d88688d2f190c42687dd11ca240409a88b70c3622145a486431715186e3218b490f0e1e4c37989610dca2b1c2e9c3890ba62de41918b568ba72bac5bd83d116fa0f5a2d7c37f1719142e178885a89e710242d08420816704a40ac815701661e2a010c5a100410c261c58b8285f71ab437b417b969e1af2055c0ab1261053610d828305f60c2405340ab815625cc27940ab815613cc03a814d01d203dc0b5801f04ae142a0a6c14d09e6233405584e5124213c448b847f125e190c3ee8901125a13141a281f7044e08b40b58869125602f42c1861b0f0e1e244d986d10a02273422485bd07fe22dc1d585d307d905ae10e822b003d02ae466892f0c861f744728901029a24b427984c5110a187c3c387930f1208fc4d989610dca1a944ae8b85021604a449084f1122e0704291852516ea20b41c480e3019e23d434a833d0b5e0c840168a9d12d2217c34b8b7b02d60f5c055817a96eb233432184c50c3e1e4c4b0878713661f74480813502de22dc1d5837b0d7a2a745ba4b9787a20f3c05882ed0d4d2e564588a7a970b24bc32184c50c3e1e4c3728b7317092e4e0788b92970b24bc32184c50c3e1e4c4b0807517092dce0648b729727039c00f4b8582a62dc60d78b70931f263c30f499791ae265c1af4b778552154a279c93109e62332549ca9306c913ce27d884d029a24b427984c5125e190c2c3862313971e4c4b08b8701d203dc00f8a1b170913ce4668b77029a221449784f3122e139c490847f109a24b445e831f139624ac106853f16332c6434e4b91873e173431b851d8a3a260a5bbcb7711992e3e56388b6815b02b43534ac7863e0dec35e8ac7031e1a9c1d580b1079d1c9e0288726959b17145664b8d93aa21d25b7c38716a70bc41e7414d95da2d4c12f814d06c92d7e12f836502522c0c1b083c3095f0b9c2574b53919a2d4c2628931109a0d3c5a989310c862dbc5af8b8b8f2625845c34b898462007a5c3c34307362e165bf886897070bc41eb4b7f959e22da5b7c8cd16a624c432184c50c3e1e4c4b08b7f16de1b725c0c00311711b7612f80750b3a0a2c17486dd079d2dfe4668b5316ef13144428931120223943ee884d0c86187c3c989610dca2db45758b77105a033c5bc8b7b07be0f445bec2f715492dee0d981bb0cbd2de60fd80de819f0c8c067869496ef24c4321861f0f2625844268aeb0f0e1bcc3ee8901026a05bc45b831f07561af40c78b75879e02c43534b7391ea22da5b8c6bd116d2dbe4428b6d86f622da5b5c015001a007a547c461151d037e06f83348c5b18b443a837d10ad278e4f1877c96c303a407b878296bf03a407b814711ee007a0a6cb03029a28425a9ca6d125d2d3e4e9869c9663039c0788778963f0e2419e41a7843a08ac3c1412d825a069c0634b1384be08741054b0d806a010c2124b07923e183c48a4ab1956224f257cc21310d12b8609484db00ca2be41fb407780ee1814349452d84be0d7a188c3110a590d9e12f836705152ade3c1826306c12ab60ea81c7014d2a26498860f124129de038815c94b7004c00d801d0ec12896270892e942322c44a548ef8a362cc2453c2630af9053e12b814e8e4f01c4053407780ee1c9c49e861111491c9e45388ef14ee1c9a453c8a70c1a184445148ef9262184444f47278e4e1844307889c8d3f01a44778159108e00fc14140779422289403b8811127a183c493860d1272138434f4a25925e284631386291422139c2ca86129423189c03b859513d9184e309860d0c1e24924f6c8130c1a203a4f5c5ad169d12be2bf84af0af127564ea83890d9d278e1bd875e93ab22a41c1881e936314741bb49998a32260a4cbc25b014d040e08184a0930b) (ReplayFast.packedGroup 6 0xba41aa897b0ce508a648b892f119a086444f86430a4a0eb4076831d00ea22dc1bd85ad064e22b41a78a69045220b40718b0b066e042c36d89791366230c31d85690c3508a64978917119a086444f80ed0c8622dc1bd80750b5a0c9c1a784c7115a0eb4114892b0b0624b457a8a7e8453233445b892f113e15ac4348229159915ae321837b02de0c741d687dd120204d42b58b410cc307dc566461b92de24b2300c3d103222e5a2e9c0e9068901a61158069051a0a241748b668b23273c00f45258a4a25cc076456b8db625543798705031e2e5a292c4c5122e233410c889f075a03b449786430c3e1e1c3c9878912f21bcc4d9896112ba164423f8525110a15ac06480e901e603dc249882d003e0d341bc83d1116e05d44d5456b80ea0eb445b83250146001431d86ab0482042c2b58153125a06bc2ce8b3f07a9149646686430a49164626288cd0432164444288b704df190c44f861f0f2625843c389b30de625e41d687dd120204d419280a3000a18ec4c482d508ce20b41bf83d106e62dec0b1826e8b23233432189170a4b131410c889f0c3e1e1c4bc83ad0fba240409a831d0f5e230c5b6861f0f2625841e783d10d2a0b34058819101c61a9a14bc599052d12c61a6844b96c20d0a1d4c46508c618fa193c3ad0f0e1e4c4bc89610dca230c1e78b4104820ba452b42ef87361ad41a489b5171103b607682ef110a03ec1938999093d0bbe10c889f01da233442683ad064e0bbc4e0892d14a61ba4376894f0cce0ea44348b91105a0e2416389bb12550ea617882050e6224ac199c5c500410bbe07688cd109a086444f83ad125e174c32186df16f224b2076c0ed064e18a214cc6d10aa909be342811c830f20b455a8a2f17120d22076c135120223943ee8219113e2134466892f122e093c496832704de22142c8892b10f619844908a6901da03cc14c882c81db0c9c10c889f109a23344978921030e21a41cd847f11ca1f742258247048603b414cc61b0a4a1802076c8690d6a2334321884d0432227c30e87930d8625843c386f312f21e241d687dd12020c9c41688b7064a00141d486ab0216046408b85230a820a6417b833307aa09e40d781f702aa03b4035801e830f190c30e87890da21e4c36189610f0e08fc4bc83ad0fba239417882090db217dc1ea818705de09e441681af048e016419980f302aa28c42584661919a24bc321861d0f0e26cc4bc83ad06a5164648b892f119a21342a48329124229a41a787930f1225844ae872110d22b4c1cd85d10ac619841fc8af684df04d448088e50fba086444f884d119a24bc48b824f125a190c193826f125621ec106861d142e1e1c3c980c901ca25e44b08b090b22042c4b7892084df086444f884d119a24bc32183ad0e6a29a41a7879304de22da39ac135120223943ee8219113e2134466892f049e0ca44964721919a24bc3218b7e849f190c1d6858716921e1c3c981f90d86093a36fcb49130e294a1a9c96f08360d4a360c47f09060472357c0d3150912f612585870aea267420a84bc8cb7092c53346498496028a2d5c20f0b5518be11282350f050d4e08583528c5708c43b045d9844a08d43b44591863a0eb4584810b0232055c2ec81af05ee0f521a9c35304822252194c41b0b220ca456645c995be170a193c4f1064d13ee1c4875a864f13ec193459f8b3e231a193c8cd109a086444f83ad064e20b448b87dd11ca2404262892f0c86187c3c3879312c21a9444285f710d2139449081f9125a180429285c9125621ec30dc8cd075a24bc321861f0f26258430d85f710d2240447287dd0d4a22141cd878712f21e243158ae90bb20c9445b462b875a190c30f879312c2186c06480e101a20fc4225461b85ee06ec1ea46018c860ea22fbc2f107160f3a2eec0e312c50136025804d06a516c61bc8b530e8915de07b8a1b0ecd0c9e27d88cd125e190c2628219113e213430f879312c21e1c37983ad0fba24040b78135064e2e3c442432782de03cc193834284df0dec13744b182162512257c62f07dd112e594818685df0fec3a6844b0ab1061e321861f0f0e26cc4bc83ad06aa061c321861f0f121b443c986c30f0e26cc4bc83ad06aa17dc13982bb0aaa0bdc177863b0b620fec51843298afa15dc0f8873483f326044bc824b0b0e12bc0fc85f709610c9e1bc8b531579093e4c08979075a092c3cd84af03f22c0419383290336177408e86830d0e093c32645d986aa0d5c08b83f08b570ffc2aa44af92f226cc59d44a1875a0eac447424f8cf60bdc56a4219801624c2078c213067902ae03a80e70431002e30d80750016186c05580e7043203c412f88d71606284210cc0fb02b20d1459b8053043a0fd4250414d81ce109c36289db029e103402a83f481e302ac30d800b01ce235c078841d16fa16b406786c504560a32078c1290166277c5058ac681cf03a40908158819f22c418b81250f162da2005c61b140e002a016c5ab0c55002e30d80ab125e221400587df01e200b446686430fbe26340928a10805b097c3ef806900de0d940908125003e029c2578a1c801724b44978885119a190c3ef861b0156039c416800b029a00b420e8075171624ac2c1861d0f261b94067414d8c86245c53480e3025201d4421815a801724b449788cd0fbe1f7447289010c3609b4055834b069e1e4c372800b122e))))) (q (q (q (ReplayFast.packedGroup 6 0x181c1f9460f8c2a185a2d7c3c70b5d07d64b981f480db097c03641f98c1e07e20a6c0ab029913ee03b84fa859b0e1c16647d780ee28b21f9c58516850da61f983688d2b01dc3eb425580ee095232dc0770d29185e2c2865a88db185c23647ed809e2a3a039c073139516be0b785ae8f5f01dc3d747cd89c229723e4c51113311e761c8834c8aef119c1a189cf0aed1e06437844b1115034e069832386460cda34bc6a50d2d1d6e50d8645139e2caa0bfc50900fe05fa27dc1b909f51d460dc80d90279133e3c3879312f225843728b0907a2258c2678b40837b06f41ef40ad899a187a024c04901590b0e0da82c28e9b0c7453c474b8a2e026a39ac2dd06351c86040811e8e270de447386e7904e1b7e28a8a328d970e6c2e686370d8b145438646a78a2e28fa0cac1950d4d18ce0da8a868ad3148c08e452592c214920f4c37103d20942292c6e5158a29e456d8454899f064405f44b187621a9a020c04104be12c2020c47710a616b4020834500da12c64a0852480db096c13d8afe8083113c1ce84870fd604d419f843f008212c40824041808201b2258c097018a0d8c3c581ad0c662b9a036c4770b5a01b4019842509ba107221fc5ad116210fc12d8284887f16b44588953014d099627b8075034e0564094841c819f033c267420b841610fc227820b068a112c3f584f70b2e11dc35582630bc60d8416d85f284c709941318773047600d40ae420b96c20cfc10543d3889e0cfc1e9444f89c61b2a1e9cb6109ee11dc2fd83d3025214ac1b2856906c50f4e1a08b6109ee11dc2fd83d3160614ba1e9c7eb04c21dcc14fc63313c907d62cc84b107362d8412c81f5053e0a1212ec1af0ee60f4c12e8b3e834301d427b8599051a0a2445881a101ee113a35ac07509ee16b423b81a716b2107416c822b08262a8a16cc5ad00ea13dc144828d05b222c43b9812702b5163e0ad825b0ee510fe2c786ab068a099421f862e8b1f13e42c746ab89ee1dcc0ab815d024a1c9a105c26304151a662e284770b422a8a2cfc4e1025202cc2cf8a0b169d186e27b8075034d15ae1c581bb0ad517ee27185368b3f13844ef456b85ea0f4a2b4c2610785112e1cd8a1b0895069e2d6872481cf1fac27b80750b5a039c0d380cf0519154612f8b0306c216641e1809908ee149646b8361160622c43f680a6889f1efc12e82590ee62d443c04355834e214a193c81504561d9a170c47f098e124a019c03300822c12113c2e1044e0874115874685c320dc11882210ea10b0e0de866483e707dc1a04187844a157a08fc3c7090e061a025c04b023d017e06d805e830f2a440c3419f8a3e062e1618459089e0b840f94187833e062c016892f0c8629641a7879312c2061c1ce83271059061e497818b005a29641a7879312c2190c0c38327955e22da0c3c19f030e0c9c1a68ab506850c9e497802d14b20d3c3c989610e4221320c3c19f10d2286c0c3420395ba0d0a0f0c7c90dad067e0bc8884831700b4405418980762c340c4818b08f6067c0f041fb87561fea0bcc179119907b6101895880bf017c0a14179922e05a60bc802d101614941bc8169172220b454a88b715860eac18f86db12aa1bcc382837106e60f340b0816306aa0b2c4058ac30dc61a4406e87dd11ca240417b865f03f616a453a8a43124204f406a847f14be07b45164169865e21a40b483a0859b0bc410289f1079905a61bc880b01ba05bc19388b715860eac18f86db0dc62554379869105421c141b8837305221f7448089731376213426282f115b20f340da865d0cf61d2c34c8169059a124a0b4c481090605a2292c02d101605e45b6852510d22e442e68a950c6e22dc4c18ac307560c7c36d89550de61c141b883cd051e0ba416145258b3e202c1938a950a4a0eac593452596da03744958213067a255438283cd05e20d564b9884c864f05bc45b83ab063e202c5b680dd1256084c19e86db0de60dcc1b8829112e621341938a9f14850c9e5b680dd04260cf44aa87050dc60a8434887dd12020bc456c83cd036a16a432e8a750e96248423f8a3d059b111c27f850c8553253c4f74179925e00b4321880b122e296430f87930dca2b0c45b4027815e009c17e40bf80561ebc05f8178805b00b4498426f846a0d220f2c5fb0f3505e61e783d10f3a02c416681e480d3160434d402d81da01a40bc802d125d05e610c889f01da09bc44288b7064a05e4466806901f60bbc47383ad0c8613c403a815d02b206bc08589be84df01a44c58219113e233403480ed125e190c2788075116e0dec2d68327115a09bc4958583125a0d54416852505520c2c2a8801f133226922a8c21b04b20a1a292c4f10dcd0d562788712855324ac19783ad0fba2404136886904262d0436d895512f21c1446183cf07a2090417482cd05ea06cc143865f047a1acc0f1825084df01d42788409171609bc520892c84df159420e89990f2108a62e5898280d303b429289ff0a4a245c4668219113e0eb4076892f0c8608a444288b7064a16b403a8179105a0dfc03483550d8a09bc534861f0f0e1e4c4bc896101460f3c1208b3e84df227c1d688b7064a16b43218179105a0dfc0348569073621a41aa892b094e106c137892d0a7e160c45687870f261e24379876f12c21b441b88489079e0aa42a84569869a16421aac075064a08b44ed828d0482) (q (ReplayFast.packedGroup 6 0x27741fc886f04262d0437089650aae16ec55140cf8b9a1a9a019c083001601dc1e38811005a24d407085650fd6046403a85ad08ee09944ee8033019d0466041881101cf01dc1e384f70059038604188110016222c03b83c7005a2474429820d0b0a14fc36380c70db61b8437989650bf215541fd8a29010620cc005888b00ee0f1c408802d121a23c422780e1054622f41d5831f06e60dc40b285b30b9103861e383a081a31f5c45e40c78d3a22f205ec9d3168102ce2c2820d0a7e2d92041c08300ee0f1c0594083801602f43f9808313fd02f63fb8083101618942c089bb00ee1c84403851109be2364406826d14c214fc50f408380ee1c8427540238a7e1c7c3cd400b865e008c1e3800b010602f448e88a501f6184406340bd8106262c19780230106002c1e3889b0c2202ca005c32f00460f1c05e80d101c2247442980ab09b613b4558800a81c3034405e832f00460f1c4c588490b3612b448d860d0431034605e881112e61fca05ec32f00460f1c1368083017a24743f580fb08960d14068893901c2217c558802d0a222694252862f0086098c55b8b0307860b9c2bf841f0af1038626d84ed156203b2068c0fb078e1834063c659005902f6041826d065e008c1e380bd095a03b44c5891b160e139c5ab40bd878e1834059c4ad0059020e1978023100e204433b880a80ff03dc11a834480fb099427b85ad00660532017c3f90555008e011860d0c2200bc4458811156224e44528a2510bd00be0118a6d13da19a430940238e7a1c8444580e70e4202cc49c811f089e0e6c43788bd073a20cc1bc890d11e21fac3f48811078e008c429859916be2294192802f05d20bd41e582ed00fa1bdc37580050146042c120828505160cfc1aa806f00fe063408c80a7124e178c27085f3149a14cc0ab407f8cf6024c34386b7010501f6192837106e60a4c14a82a702c605840b280930cbe270c35b89690a1207a407086e914320602017c721023e113c45e83c7102224e44298b5f114a0c9414b89350b320e6c437839d10660de448688f10fd200bc37b86f90de61bd437586d30e021e7c00280a3079a042c12081af0366031c148824d05aa190403e80bd022e0d5449384e103ea055a03ec379121a23c43f4881100fa07dc03a828880fb0ac4159807f00fa16f44b4864d0e361a0c2b440c783662dec34286b301071b0412881eb0d5900be192837106e60a44149829502c605840b2802f079a06ec5bd817313861acc4b485bf03d2085415b86d30dd900be192837105260a44380870512f200140f486b10d6e193404980e100fa08541ff8001005d008e3908939023e113c1cd886f117a0e744198379121a23c43f48811078e09b4178819b114a0c94011858d0b8a29040c3855f07f22d840fb862f017a020c1b8837305220a4c0af80c70dd225e44ae8701079a06bc5bd817102ea05cc4b486570932016450940c7800a042c063408385e21bdc37986eb0e02001405183cd021606bc0d981bb02a60fc402c80e100fa00ba011c3250e4221bc1788939121a23c43f4893501061bdc37d86f30dea1bac01181670e021e7c00280a3141a0f340d981bb16f619ec04986850e9e1dd436086ad0a82177c320816d02c6034408b817f09fa141c293416d8d820fc408e80e107fe12ac24a40838e4221bc49a8209064a0bc448688f10fd2047c1b8837305220a4c14a816302c205940b685fd040e06ec5bd817102ea05cc4e1896907fa16fc0418496840f21bc10482f104da243447887e9078e0f34380870312f228642c580a30b2e11dc10380a9151616ec2fa87350bd5081e1f885e1138505b6192837302c21c8449a820905e2243447887e9023e081c1e681bb02d9081e19288110e0225e43b7800508fe042c49384e112dd066e22787eb041502ce2b28721023e1fac40884870166229438e844f117a0c942b2839b10de0e744198379121a23c43f482f10f361e5437486ed0dea199c1b8837305220a4c0b18b7b12d2081c3988699126902ce390811f078e1fac23b84f707a61aac2fd80b3014214ba0b6c37106e60a44149829502c605940b986650c9a270c1fe85bf0ec9039e390888b0e7a039c452816d0e42047c22788bd064a0e6c437839d10660de448688f10fd2066c21dc3b30e0215ac1e883cf03660bb432e80930ea61ddc35b82fb0f461bc437e81e885f718ec31e85df087616dc2da852706e211fc17d43b3864a25e437989b301460dc431d82d50b6e07a42ef86b90eed066e1928acf0e021c0c4bc86f31366286400280a307660dc41b9863b0c7a066c12185b702c605942ef87190ee21ddc284807f12d2197407081bb030105b6390811f089e22f41cd886f0fd62044243856502da1c76429829d0d6905b6192816d159d039e390881111161cf445e87810e42204408f80e70e42204408f88530e3a1c044d9863d0a4211dc27b85fa8e7b0eac45e404b832e030c0254203875620741ce82028d171a2c3a8467996220d2230bc9d5103116be1bf838b0b5e20f44fe885a83d30c940f480a28bc301f428480e1030113f60d98b7b0e7a13f44e184810cf113f627e865d0ea617844e144fd8a46134427e45e18a4e0fec2f0457786f2119c2bb88e68c2b05bc1bc837f11ce1d6c2d7419587a20f3c0588194817f0cc405f44bd8c2a12f2036c27f00d9053603a814c87e7) (ReplayFast.packedGroup 6 0x6340ee88190a2e27d442b8acf10e907762bb81bf8016190c1e782f10311066e40b8acf103906363c989610016190c2fb8787136618540c4c47709ee002c32183cf07a20ba40d7853b0a4218fc2eb816d954217c2073c61d0c3e160c2c484c5098e039c42889911095039e2c088d708ee01d4073815f00da2e1a0b4c00b0c0a01cc02586430f52200c40681690fee05b43c387931366258402d87f10a2e27d43fa8187870e05f65cb819307a1016e02588ab00b505ce4b088030ffe1ea400586430d4a2dbc3f880cf0fe905b630e861f0b02160c2c48809101e1c1c3f941698016181432183c70d961fec3fa837d02d218743c387931366258431d83cf159e175c17489eb0fe505a62c18589101e15443f941678c760f3c1e882d10162064c17c86a9037d04ee00586050c86162434b4113802a00343c24073875622cc03984a081a3002c302864301c613dc06887930c3a187c2c18589098e228c41d810f913a01d420d81a681a311dc1c488930f7a225c00586430dca1a9419e883b042616b44ee885880e70eac1d1804b03f601cc45c8875000628a440e407388de002c3218605098e187c3c989610f0e08fc58d84f708ee002c2638467103a181432189f713ca14dc42d81af0a420c24591883d082a28dc03e405f88361b14039405b8016190c1c4847710061ffc3d486e50d4a0cf43f982130b5a27743fa404b801618141e3802d023e201a020c4e91285002e0b9892f02e6002c274870a801705cc005875906ed002e0b9891d0016010445283ad0c22047c23b804b1066145c4fa886f00be222c02d86c708da2d04493895509ba1c14068853c80bf0e74227404b82e62294308811f08ee0eb4005893503720364025888b00b60c743638b4111be1b6c1748981031a21bc2e685f50be216b42cb85d710a6183c49c404b801606e40b98611023e11dc1d6844f06f20e6c45e886f064a012c087854702da0f3438089b30c82175c2f585ad0b2e214c3ca89388097131426e868b022a249a020c173123a002c1e3805f0e7a0104445807702d21b1c23b805b08aa2554382804b1066145c4fa853d10de03460d781890799012e0058173123a01044458077078e05a4363847700b611544aa87050dc2259437181670d221b6c4c080dd0e7a017c1a58935121a06e41e682e901a2249c0c389390a7e044c420813b031a21bc2e685f50b0216b45ae855510a6123c17b804b02f9063623b81898a8e05b2089c53f05d201dc02c811310de17342fa85f10b0216b42eb857104e2214a089c2cd02da214c2dd85ad1299034600584c901a1010602f8173123a002c09a83c7008220cc1ce844f023e183455889390b2e2bec20d88a7136229f40c4404182e624bc0b9891d001605bc02f8135078e11dc02084c9031901060058173123a017c39e8477022605bc49a8135078e01040c6c927030e138c29e81dd013202dc2a385e50be1043e23b810e82db0ba417885f50b5a214a089c60d1562061c49c410f8a4217ea02fc173123a24d448687e900161314497847709ba249c558847f0e7a0104445805b01ba1b1c22a86db0dc62554379823f0d220a843828b5b148a111c28283ff01a220cc4fa886f00be06bc5738521096a043c45e831f0fae0dcc27f836880bf12e409e83cd0226017a068c47f0016115437182a1148a0ffc5ad80dd088e1a440b9890d0fd21d44283810f06d2034202fc0af059a0bb4337404182e611dc00583c7089e0de41cd839d117a21bc419805f10a616b4020405f801603640dc847f02e624343f488f105e20f3438087030e0a25742a1868f092a111c281875115b2017c0878a5f07da0da414885bd0bb619f202dc88b126a016c109816d10a506261a381890f05061e20d8afb0b2e229c21084290f06101c01b41818f9e1274201897c82e72a7c277808102e501ce23b807303b905fe19588da82eb08a431b417395121c8448b40c787361b7c3cc40b3820203bc00f408381ae1a52019c7cf14c5002e1e3800b0106222c4088077005a00cc05980c7126a016c109885308ee05b6437814d8b5a2772070c5a70ac102ce041881100ee0f1c016803309da1fac28889a50166046403a87830a5207240b640b3810600cc03b83c7102200b428884ed0166250c49a40b381062044019800b111601dc1e3802d0a2213b4429814d114a0c741d6847713721b1c29480b3019203d40d789391066165c07088de82db16b4458869a82bf07245b4414d81062044019800b00ee0f1c016851109da269408c87830fd611dc4dc844f0a5203d43b9814504c20d7c42382e7074217342f8411981f2243a063c51109da269406387831372113c07a83a104460dda063c41101f2129203dc58d0ca61574453804380860fd2019c0330cc2020c019891d0016222c03b83c7102200b42e2844f0d8e1fac48687e9018e1b6c37189b302ce0a8427b85a108ee2b342ae85f50bd60fe416e82b90bae1dcc43789e50a76141428b85211066038c24b849908fe18e432084d107920ec41d7873f030201ec32e40e789ee01d40d38a0505b21072035c5a100d610345ac4033810600cc49c8077078e204401684f708ee165c07385470bd5039e3f585e30ee6138c29e40e185d20bc42fa85cd10dd00ce04189350016222c03b83c7102200b42b2853f01c200cc45286c701ce01d42d68477160a))) (q (ReplayFast.packedGroup 6 0x124403805b00be20a202dc049100e01cc025805b0b5e212403e8865017a16044f040bd91f21f5400586050c8618743c3879313662584068407d9232212400588dd0faa23e43028643078e01f44408213018e1e4c30e861f0b02160c48d807501a605cc05e889a81a7131446b815f1421031e4b086e5079e0f4406f82ed16f501f6424800b0c0a190c459807d113613dc2d6807502e6069c380805701ca0eca03ec849078e167c59b807d15662c4c090873a80b7002c024891911ba1f5447c807300961814321858902761874440879312c217dc06388648093012402d882f101a017e514804a80b7012406988a100e6012c02d886b01ce017c4438389021d039e48288e90fc2203402f88870712002c32186a50f4617744aa8705037d017e1cd86df14b5016e02480d31142241447487e1101a002c30280730096190c1c5805b110e133c2ee861d12aa1604382817280b701240258073101a034c450805b109e0e2c3f189050fc222e4072818880b7012406988a1120a23a43f0800b0c0a01cc321824f0bee24cc380870512f226cc4d7861f098a131c1a989228093034c039804b00b60124073805f06f2059c0b6817d06f6061c28b89b6830f017c02580e701a601cc02d804902ce05b4367817d9032033c42b416d86f22c84389416786f20a8c1be883d0c5a273c40e80f30cf1017e073807301a6012402d800b0096017c0a6800b0c0a190c3c38793136625840b34169906e033c40a405f81ce017c03980d300b6002c025804d029b28a4160404d8016190c3c38979136601341d4800b0c0a190c3c38793136625840be40e780e6034c02485af00be01cc069804900b6002c302804b0c860534073861d0c3e16042c184c5098e05a423b807513ba10a4436841b10cd05a642881691095039e3c3879312f226cc4b080e6829b017c03980d30092016c00586050096190c0a6818709ee11dc2d68075085205b40b987030e0a253c4d7861f098e064c10981e88327222420d888282e711dc27b817282db16b423b84f700ea10a402b800b0c0a190c35a841b02da1c043828979136626bc02683a90c3e06240c6c4c7116905b62d6847709ee01d42148057079e0974174816c8313002c3028643064a10ea0c3c00b0c0a190c2c1861d0f2625841e783d105d206bc27b84770b5a05b20a6c00b0c0a190c27b8477029a16042c1885102d2212c263861f0f2625840b9c3cf07a20ba40d7816d8ef627920b4c47709ee106c3e6842915721c9c2e585e30bd5053600586050c8618743c38793136625841e881af03b9043e07189630db625544bc89b30e0a039e00586430752013430280d1879e0f440dd81b303c1017e03980d30092016c025883b00be024e514881a80bf002c302864301a221cc02f863b0f4226bc30f80e7098a131c08788a280bf034443987bf0016175c02f85810b06228c23b8075034217ac5ac822b0825017e068888f00be0e2c43988930f7a225c00586050c8618743c387930f1226cc4b086d10ad60f3c1e882d1036619ec04986650e9e1dd407385df05f60b14196832b157d039e3df80e58aca1ad2024c00b0c0a190c2c4861d0f0e26cc31d800b0c8618142c4861d0f0e26cc31e85210bae012c3c989610d86039c02d814d01ca002c32183a90b12181410482f104e60f5413c8247032601220a6c00b0c8618142c4861d0f26258440d851713ea2164567888e81cf012c02d800b0c8618142c4861d0f0e26cc31d85d70016190c30285890c3a1e1c3c989610bee26cc31e852101cb13dc23b853b035e0f54174816c80bf034442c887307361b7c171405b8016012c32187a910061fe4072805b0fe2145c4fa87f500be1fdc1c3821316821b6c4aa89790e0a18043d7405f873a1caa02dc04b0fe6002c3028643078e05bc02f879301ce016c3fb40e7878e002c32186050fe605bc02f87890da21e4c4b087870de61b2c3fd88e30fea0c941d983710a7e160c1e782a516ed017e30e861f0b061314404805f101d039600586050096190c2c4861d0f2625840b987f70d9628043fd40d380161814039804b0c8605a406987e1120a039442780e70f0e1e4c4d98961029a07ac41788870a2e27d40c3886a829b002c3218605009605a4069807301ca213c07387930dca25843c389b3120a23a43f0814d110e038c1c481e9066e0f3c1e881bb036618ec1688b7b04221b5a0a6c3c7009605a4069807301ca213c3f18b5f0d69039e3f1861d0c3e160426389230252167c4c882d908ee282c13289dd007e08f2072c00b0c0a190c073879312c2039441784670a2e221c4fa8b6f10d5039e30f8b49098e24cc4c8892281cb241447487e10016190c4b086a50bee221c435839b143619144e7862a81a705a4005860500e6012c32183c701ce1e1c3c989b312c21b940c681f503f6034c1c38477145220540a6881681a7062400586050c860f3c1e880b101a6084c176833d066a0324072832103261ec436e826483f70e240f48213031107d61e381f5145227520fac00b0c862dbc0c441e981c62c7a0c6c79312c21e1c4d9818d03d207ac40c851713ea215c31687b90016190c1d4860502f907ae1e38467102a167c0f5807d883a01f20f5c46716be20520f4c79312c21e1c4d9800b0c86181430a83d1035e13dc23b81dd94e614ea0c6c79312c21e1c4d9800b0c86) (q (ReplayFast.packedGroup 6 0x246c03e804d01e70de407940198202234400c88a30a220e94192813d01f6203c0d8878712f20c340c989248363144408088d10d2608441a7413d8202234400c88a3074a0c9449f89250cb2203c18684cb12f21e1c5a640a1813202840ef413188ee13a42794111822206c409e410187220402079c5c501e618da080c92d01e603fe31b80fd8b9625aa079c51512d500f65a3827904e60184121803c81bf04041a4401980321f9c1c8892d01be22641df84be81df0fa41f183c11205037e1f083e3060a12fa00cc0df11a203cc03e891b01de03f449c8135003224ec32187e701fe20c40198131069d050e3c98961155d03fe46880f300fa080448d40f381be24ec49688d1101e03cc02d84ed0a222692079c0df101e03a43d380fe81bf24ec46880df123601f4024804d0bb22ce206fc7e701be04043b480f3043a095c581843e82631e4c4b0813081e7234407e893901be03ec40780f3106206e449d8643125a21440f8821503a21c144d782190286188a10cc5810ac108560dc893b0c861a8449985890c3a1e4c4b08309027621b20f8c93b0c861a8410a85d910da24cc184858906a1037e07e893911a224ec32186a1125a037c40784ed068a02ac10a85d910a221b449985890c3a1e4c4b0821881bf03f449c88d1127624b449f8925099607c43c9896103a2037c4184219959e22ea0f8c0fd12720d3c46841d181fa24e43218131955e22ea07fc01902422a4c1b140fd8c320864098822106820d0c01f86270c5203fc07e816f020a03141b2827f04d103f6110834306821f9c41880fd02da218c0e88898826308841a08343007e26d407d876903e213640984221925a088433b891a844318a449684f9101e01f41c888d0843324ec00588d081ff0d041a189cf007e051c3b4834d04d103ce07f80f3123601f44074215846208843b4419383261f9c0f542118fce082e265892503d6064a103c00b127504ee48488ed0fca1444067883113ee222409d8692804f01f448d8143121223b43f280271275050e265892d12262492013c6430372035c03b834f09f6196c1ef879307620ebc19086e50cd60cf4013814282b3143c08140cb81960c8a049c4c70125019603a84db02520194505859302b1080e03b831f0edd048e09184c083f70e441f441f58fa6258a060c1a700560dc41b9863b0b6e079c0608a7083d7102c201896c8107045404141e988860074009801b07ea12720f0c02b06620bf20eec379066a0c7c454419d822a11fc3c3823f096e1e343c9866b12f20d6418682430496091c0ce87ed07de018459a870e8383182c2c489950e5106fe2d088c68377162431041b5876a1a520d9c9fb067504b618f821307020cd2019c4c5025a1444019417980ee05e434941a7876e0dc4169863a834323ec31b419389aa127208bc4c708fe064c291871b12ae1c4408b83ef096d064e263847f038212cc08b84ae8313144424e412d898a04b44004187919e2174104883e82fb1da42c1876082ef2004497417381f613b40ae416d83e20d820b4c20d04f1059e19283a5061902d605a896282bf087c142414f842e2d520a6c9ad0c41050623d8a38821f0c7418f888e81cf15142b885b70ce903963e1870480fb01f400340d38902124a045c8fd0115031e06e874d0992045405a40b18db608fc3c6409b88c22c8c47e40938c12263c591408b91c21f644e1407d80fa002c3218605099a187c3c4895d0f261b944b0878713661bcc08f809301a6031c04583ab15862b241d483cf07a218ec3dc887902fa02c4168809b02fe117a045c81d10ea033c22a885b03ee084c04588b881a7002c3218605099a187c3c9866b018e034c55587ad0192037a069c07d0016190c30284cd0c3e1e4c4b08093018e080c1e7811f0f0e26cc13683d1016206d406982ed07521e244ae86f305861c2404d80e5085e10e4286849081cb0324599817f103a037e1ce834281a70ea43a280d10f6a0782068c0cf0dcd031e03e800b0c861814266861f0f2619ac4b081b90ea20f4408583a306c6128204dc6050cc618f2049c07d0016190c30284cd0c3e1e4c3728961023e121c04d82a30126031c0be8ac3019e2072063c07d0016190c30284cd0c3e1e244ae87930cd625840dc80d9155e0f440a08acb10ea22bc292883c8137002c3218135018e026c40a883d0a2e0eac38b81768137002c321809b07562b3c1e8874b102d026e40e885b0a2e026c5c140c78016190c0dc8aaf07ae142c41e40938016190c09a839b01260eac55783d1035e05dc28b8515104d01f60058605023e01f405ec37f06f2238c049c6df169501f60058605023e1c4c0058605023e01ce28b83790c6e172c550837d16950136026826d00be016c02583c70b8a11dc2d088c70bea17ac56682b905ba0c6c0eb829e809b013402f805b009613dc0b783c70b8a11dc2d085eb0bea231c2af82dd05720e8414e833f0f660c6c3b98a7680d70eac40e404d809a09b402f800b00b6012c32183c70b8a11dc51485a1118e17ac2fa88250f5a0b0456682b905ba1e1c3c98817063626cc4b08b83015206fc57584b0809b017c02d804b009a05a42d38a290e72205a026c04b00be002c0a6805f00b6012c039804d00d501ce1d6806b812628a440a85a309ee01ac03a81a702be053c02b88b114060a2c090858e80bf016c3ac870c80b7) (ReplayFast.packedGroup 6 0x6204ac57b003101ce2bc801880af15f400c40558aca1072028c94b0031011e2c680188063165400c4027802e003400a8027003e14542214027801a005400b80730ece009c05d860b0fde190c3e387df13b21edc02387bb00620e3402a8963129e1e2402b86210b02014458e87e280af009c3f786430f8e1f7c00b800d002a13144858a6b104501560068015002e01cc3b389d90f6e1eec1c680310176182c39d80550212258c37287930c42131c26687db015a1eaa023c391008d01564ec805700aa005c00680150b02027447f8094813b160400b800d00a21f8c2e281f10abe0c5411b40518b0201540288017001a15242c4823d03261eca04ac57d02f901ce00b800d002a007c28b8073008f011c31b4073802e003400a8027072e1dfc029c6430ea9011e2e584428063032404f809d012a014402980e301ae191c3d584ed0ad9009e05d860b027600c43dd861f0f261b9400b800d002a1d7c039873b008e1f1c013876707061772023c017001a00543af80bb0c1604ec01887bb0c3e1e4c37289610f0e25e43e587d1008e278c1d2869d11ea02fc3d7819107a1009e05e80310f76009c0e980ff002e005400680730e7602ec305813b00621eec30f87930dca0144029874d02a61eaa07fc017001a00543af8381019e1d1a05ec073002e003400a875f0176182c09d80310f76187c3c986e5004e032408388f512c61f1c1bc83810e8e145c31b83070ba21ecc0e087e280e7005c00680150ebe02ec305813b00621eec30f87930dca01cc3b380bd01fe03244b183790702043c3a340bd801a005400b80bb0c1604ec30f878712f2009c27684d5022602f43ed40ff804e003400a80170ebe01cc4de8766817b0454002875480e702ec305813b00621eec30f87930dca258418e802700a2005c0068053002a1cb41c187ab0cb613b40648155035e0764596877e8063009c09d80bb0c16027c04e809500a2005c0068053002a01cc32380310c3e1e4c4b080bd0f5613b407d8155035e073c3b3875f074a0dfc1e840bd8176182c09d80310c3e1e1c4bc80bd0fb6025404f809d02ce256a018c0bd0fb6025404f809d00e6191c01380bb00a2005c00680150f8e00c43c3897901fe044c08a81c50d2503fe0ec8172817b025404f809d00e6191c01384d5121501ce05d860b00e61f6c0188787136603fc05d8017001a00543af89c70a42015c02984c2815b014402984e10ad901ce03980ad07221f1a056c07300fa1eac05d860b0276187c3c9896106f201540288017001a014c00a839d07361d9c3db875f074a19cc1e885f705d206bc3d98283067e054a039c487004e005c0068015015a1dfc003804d017a01cc3b340ad815a1eac01381d901760d2c04f809d078a0f8a056c0bb0c16005c0068015015a04543c38979000e0716002875e83270c54143413b80621a4c3c389b312f2131405d860b002e003400a890b0fb61d7c4e384ab000900c600b800d002a007c0188692823b168c11e410f8a3618dc2ea844281ff005c00a800d0ea902ee57687be809b01f402640318c0a015c028861d0c3e16042628724804f005c5b5401981fe234409d8019111200c4100891b01c620c4064802701fe0744468404187461a52018c027125a00c42568938806303fc4688027125a29ac49680411266009c018841d03262494100891b0a0a1d72018c027125a138407f88d103b200c40e2892d004e03fc46881d90fce14ac35183e6806324ec013892d09c2129c15180ff11a207643f381df0a4214ac351810f08fa14f428a8517017600c4043410f8746006444480411266084c07f88d1004e04d403b87e710c6029c451810f11760b244e883810db61a5437989b306e60dc432080c3032e0a542ef8689023901060208925125a009c07f88d109c21f9c0ef852b0d4616840f841df81fe2344496802703b2071623b853a80830714020891a838b009c49681c51272169434041c580322224253841d038a214410880ff11a2009c49686e305420b842828a6a838b24b430d8026836301dc510413b840e21b207fc8bb12760064444837b004e04d4496800b0c860134276851112d6127c0e280c9035e2aa207ec1ad0a5d03ce4ae82a90932034c357821703d9009e38a8939101e01dc07e8851004e246c26680f30c421624499875912d503ce3c986e50f12203c013891b0e2a24e426680191112037407e885101e60d6c15481df08a9009e07e88510e2a24e4407892d00ee1f9c2888027129e1e2402089330b12082c3104041925a14440204027925a14440d8880f0032222401388d1040e03fc4368831040a1062013c92d0a2206c400c88890e2a24e4407821510da04ec0678933004e20c210ac019111208464d188ba840f24b41ca86df12d503f607e8201925a13a449687e70a2207ac24e40fd81fa246a0f8c5c509a503ce079880f003222243c986e503e103f6407807d11a224b418a84770b5a03f42fa41f195c622ea079c0f31259077e28281b083a3116c4b5414b955a052c4eb41cd89e22e320dcc075051906c600c888906f218dc4b588bb0baa0e0443640ff872e146c07f415f872e073209ec3b50765026623d80990b5a2bfa080c25702bd01261ca85c68033040446882070202234445d892d0032246c03e813d009224ea0c9c5890c36214209ec8bb125a006449d810111a2)))) (q (q (ReplayFast.packedGroup 6 0x22dc597801f101601f448b8001110a24c4019864302860d3a028c001110a0e443ce8051156a05bc034831503f60f8405081a3014e02e404180c5068202140368364810b029c18a8085017608a42fa4085813e2502041c001110a0e443ce805100d22ad40b78005093501a6000888501ee1642028c001090a2212002c9b5003e05ac06f4001952203cc060817910d2000400288cd113e202c34987c9130622dc2e58b1507020ed4416808314122482002c92f101621a44668077000a2134034817704a220b406b80850dc6253c34887890c420c54028858304c624aa042c80b119a0944416872d116d01a626b8044800b24bc1368077028e253c3c4811b000901163e48180800305e443480c1119a03cc548892f00ee0cbc3ee88e5120201a442682050002051c36d86e1129e1bcc3338789000a01141d183bf042e22dc12680a9063e0e0411a837306e20e5c1488295105a05840b289c3088a260a022c4c5109a2dd41998239008a04841b1404583d623bc1b08241018609cc13a801f05d2016407c811907ce011428c81d50109030e120826104e6093417483e6800b2134310858703be21ea000c17910d22a4407980c100d2213444f8147152203cc060817900d221341148a91125e01dc36d89790182233445b8a0d02f221a41c086e10da6199c379831d040a1f7447289011262028c00283b504860dc41b982950186065c4c18445162a20b40b289570c96270c3b58a8b00020bcc2e0858904f1054605188b6828f268c45b406990d22334497806907f2260c2078453089a24ac10983150bea2c5405d882d116e27344b3814080d321a44668069125d03ae126815a80d301dc3e48983116e12742518381098a051c06480eb02a203e410c8a0b113e258c4a78789062a01a431041798182233407981498f9227620a0c31f07060cd2080c4c504a903065b68a9101e60404498892f02360d3c3c986e50f0e26cc379864300ee0a8c3ee88e5116e0c7c34e83ab018223d2080c92f023621a41e380770fba23944808931005a202c321810082371f2426281808203027445b40f382f203cc548892f0202046a095c7930dca1e2423482a88203213448b80dd00ee097c08087930dca0992080c9170312098c43d40f3952224bc08d8917099a037403b831501e6227c128882d116e1cb4371894f0d221e240c4858100a2160c49585c5020229ec0a0801f042e28d40954051817a01441b28059152d03ce114831500ee037426680f3031216042fa8471130503ce18a87dd11ca24043c387930f121b944ae89d112c607dc1bc85c71256084c43489d90b9a141415f80f309320a3c2a0854f0bda16e208dc80b0236213418a8259113e09c4219899f07ce265c05381490b5a264a138c315042e01bc03d805084d308d41f083bf0499097610b83e684b30c540af882d13f224c448b85dd0db625e445b80a3048201d42d6828a81e30e34078411b952224bc12f826d10160f1c48b80770fba24044988263125621ec12e8621098a29a41388397023608d444f88b704d20964132427f87d20c6410b427180ee09b4405826310f609743108a69122e131c262825f125624c43ee8901105a038c13286db0dc2259445b8269113e04a4260813b139a14fc244820284d31b6c4bc800504d2042c087426b88a2147a134c6e112ca199c36d8979139a0ffc031425d9016097c48b87930dca0974132ca2b06710966064825884c71d644c1425f83ee0834102892b009221a212ec0c901c620b412cc45b1305018e125831d00ee0d6452981990e6218c416780af00c503be1898970801b00340774251801a23ca0a5c00d0295070e00681c283d700340f54033801a00ca021c00d008500660068018849f003421f424d801a2ab20e8c00d03a1070600681c0848f0034481423d801a298a0bec00d02f905560068154846f00344584235801a2262115c00d10fd088e00683f4844300345014219801a110210bc00d10c5085600688468423003440241ff801a0bfa0f0c00d0d4506f6006836a814f00340534189899a188204ec38100ee027417a81bc813b0c7c1c080770c3e1e4c372833503fe258432d8ac903c20e9c17683ce80a700340298785078e110404c802d013a062439d89e30099062600683c700a61e1404c802d08820fd404e873b00b601342a4865506f2158c31b82330a2e239a029c00d088204d40c48377002a1d54029834e831318641084053801a0f1c03e873b00a6190c3c98189001a258403e844115e21d9c5578b4a813b13b43e481e880a71df409a80150efe01f439d809d13c61d7c18f80530cb506263e48796813b003406480d70d921e5a040c0bb017a015a013c3b5064a0fdc4bc89b3014600143cd830d0482042c04e87790986175c00bc5210c810056006878507ea1314266801f03121cea006c015001a005c00f8081004d08460058754804f009c3f540998c0a002a03dc5650131006603d8018841728dc00c42078a5a0062100c329003107b647b801883bf252400c41d1942200620e2c8a7003107061b3801883272acc00c41918aca2a8a0bec393003105ce329801882cf290400c41558e5e006209dcaf50031044e2028018801f1594007410f92de0062083c259003103fe20d8018817f178c00c40bd84be006205dc59d003102b62cb8018813f1594135409d8afe) (q (ReplayFast.packedGroup 6 0x64007887d13ee218448880450045015e054805680d30064007812280a302a431b4005817200142974029818217d2011c8f9009a0df44574019886e10d42168091011e023401188c5005201a409d887d00a2026c243807d0126200c04580ff0106244402d85490402195400c413b9222026c01188c5005201a421b8435085a0244047808d090e01f402d809310062b340b3808b044a020c02141318852109c22680128127118c2308092825f1f2424f40298052008e011812390fa0e4402b811f815225da08dc0a703c202fc2f940e7819a034c07c40098012039a013c611004d020e272808281df075407741198c222b92089c611138d04463e48906800314ec000410f8a720002081c537000103e629e800081e7075c00040ed83b60002072c1c9000103860e5800081a7076400040d189c20002067c4dd0001033627b8000818f14d400040c588ea0002061c4790001030623b8000817314c400040b58a560002059c473000102a628a80008143073c000409f8a2e0002042c4ed000100c62748000804702b40078031121a000404d8051108a01dc02b85150b962c5404289d914d6209448285131006008c07185890256062204dc8f9008b0004274804480a3003c0288057010b173c0894057803a006c009874280a30004018890d00ee24440288057118a190c1a7878713662b0202bc91108c6015c401809b112e021418e84dd09d223f447c809f0ddd026e007801e810b244402b880300a2003c05d8897010a11dc18a877b0a7902160d781d3104a035c02288f9010a0e0c4574085801e02d4063810b021e23f202bc00f017613dc03a805680a3244400780bb00622434262802300ea014402bc1c103b20c1c44b856702ba218408580c9115e0e040da4023898a200c26684cb11f223f428880ff127e13043e78023018a07143a14051918a244409a804500b5012607f8056806300c4313404789ea0002018c00f006100a6462800b122100861638aa70c1d003e01084c5001e2434312800f0b522432010c00f121a008447c802912e62112014c07708c6011c04d873312ba1cdc37288fd08fe003c4868029100603745ad8505115e0c7c57189a306720de4430820d0c6e17444824047801e2a7c48640218002003c33b890c801f011c29f890500ee171400788450b0e014446288af0092188400080211006062426588f9122623f2024c7930dca268c4308001072a012406881f70281003e023853f001e2412023c077010a24142c1804713021e1c30e80a100d22312050c077010a24142c1804713021e1c3b186e50c4200040508861072a052406788f9104a1334071880303b20c1c11a88450e52225a050c085120a160c03b80470ec61b9409688ae810b0214422800f8002028440185a309ee003c03a8b05122202a4462831509a6156c0dc40a991f201341c48a29104902860008135065e02a4050840909d2143c24e40a98b4623e403e88c5062a07c2050c409026213a402a82df0205021603b832f0b0e011c4c087870c42131404288030312132c00088f911fa10243c882df02b102162e280218b0e01dc3108051118a021401088f8813f0ed44574085898a131c00088fd03b211dc2d084d30a7614ac0f0405180a201a6321891080a32d2403b84650f0e118c4d986391221011e23084650add00f618f8254805b093412d8a3b13ad008e07f812e803f02f44a082170415003e204807501c2087c117872304410006000892f0b520004313892e800b06b41f1400180461474011802d119a014400088850722001401e8869003e227c1a18235008e01a4007849a80d309a40e381e0808f0e441a08343007e011c4ba823b093605140f6403d87221734187819e803f0014426860b126200f42c3824b003e18840348786807b24c400280230a0a014448b8001110a00b44668391008e21ec01e892108021d72023c04711fd00f6253884d0c160d2c4168505122e1f74472890104020214495887b098a1394104862110161e1c3c9878901b225e433586c312ba1b442498651036e044406680d30db200f41fd82eb15a1008e01688cd000222141c88174803f0014426802d119a014448b8a59003e24ac104887b0c1614fc12588b7064a028c1da80230dd2122414c4085827602b4135406992f2054200fc001110a0e444e787c1003e01a413740518002221401688cd0722260c3e48976805b00b4028880b00fa245c0428051101601f448b8001110a00b4177886880a300b40288868810b00044428869073602cc3e481a0810703fc0914051800222141cd834314de01a2016c005109a0f1c30c802d125624c4321860501da047c48b88b7159e1c144d787c90f2205dc5ba8622809717140b9402d800a21342c489310c86181430e879312c22dfa002c051000a012c44f860b0059012e0008885009600140b580510242064c303802c809700044428005026a0144466834501f6012c498406d89ae043a019c0e50915001602888cd101609b40008885000a0d3410e8379073a22dc41689310066227c036829d125500ce12b8b03049d001602888cd101601f448b8001110a00140598033113e0d14000888500a22334405839d105a22dc1bc826d045a24ac498806d8c16190c55787010e0a04f44d78583115900ce000888500a22334405807d122e02cc002839d105a) (ReplayFast.packedGroup 6 0xe603780f302b5004600688cb125200ec4418011124600fc0328038807f00fc46540118076220c00688cb002200fe1bd88b480230044415800d119624a409a854900b603d4005803f010e160c0e34087802200344658929026a002c01d88830c8602643ec861d116a019e18f83ab0016190c04c87870f261bcc4d989610c7a069c0b3403f801a232c49481350a92021402d403b8022119c4154011801a232c49481350076220c008800d11961b343d3837901f600e201dc00d119624a41c4803900760194491403b801a232c49483890072021400688cb12520e240058643007601d406488b5063e2aa40d881af0b062da40e8403b801a232c494800b00ea05f42c189290c8601dc30e88b5005b1e4c37289610f0e1bcc32186bd005a05c447a4039809a2452016c3ab15ad0046055805a801b03f4006812901a203aa006c00d00ce0224123812e801b0044006812100ce00e41af40118296019c0448247005a004410d819f018e085c4b8816102be021a006c14b00ce0224123802d001a044c061803a801b0034197814b00ce0224123828b005a08ac08e400d829600fc3be83910019019e016827b01de0d740cf403b8076019a077c0ef04b609340ad80d1007103be077802c807f16b44c9802d007e045c092815281130f040444153848e029c145835d086504be29780d3033e068410b40eb93ae03aa08bc9d7049a054a07ec06f042e0842077c27b033d00e610b8313005a275c126803902a600fc0b280c712e20af40c1816a807300b413e806f042e0d7a016c02d001a03f412b8117025e056c0a980ef062a0f9c10b80d1018e2cc44b8803902c20e5404340ef831e00b40068117025e054c0ad895f07b2085c0c180c701dd063e097802d001a045c0a9815b12be0f6410b84a7018e25c401c822b02d7021c0b0c45900a504be07e802d00de0a0412e411980ea03340ad411781fa096c08b40fd805a003407e824707b2022208bc12506ba10cc053402d83b200b2089c217033d041e001881c81fb0a0c016806f04b903de07980e5014d019603a8065039a01540e0400780fa121c0ca800681d303cc0d04049820e0122045c031018203e2029c0b301fa043a025c135025e2064045881f0c860b043c3879312f21bcc4d98961009620540748053045a0c9c08b805a80a70eb409a87ad0ba6207402980a30226046407b82d506920de40b340e9875a1eb41a683790e8a20740b08325031d012e045881f05821e4c4b08787075a190c097881903f2012c2d880e9033604d41b782330462016c0298117810a05aa074c3ad0b620d1a025c13501ee03ec074876700b60894025408b825e20641a5839101a6273c1f183e905d20b6c04582c10f0e1e4c3c4823f0d86257436881d7019203dc07d87671052286c3e084c708fe0d0440b882f088e07dc2c487310db2045a0ebc3c5035203340ab408b8722273c40a879d0ece0c9c07b808a822f04bc40c87ad1042182c06480f701d20aac3b381e30f8220bc1ff8116825f04bc40a82c10f261b943c38979063a04d40ed83c701a60c540eb83e901460de41ca8241066a205c0fb812d050a168c41741db85821e4c4b0878713661bcc18e832f0f5a182c40f8643075a185c40e81a702ce044a097c12f090e04d40ed81df00c6016c40f41df85821e4c372806313b220bc40b812d1039076e0548826825f20a403182c10f261b9441787290192021409741d9860209320ebc83d0ff622a440e831502bd07561c888a883a71e9416040df94de037a0e7c085093d059618a816507c1037e4da87670462037a0e5c20f1519072603b88d48143030405080cd01f1071e03a817c838b16b40e1c0c1085502ae04280aa82d71f244d240cb86f60c7c3c387930de625843728371079e0f4434e88f501960b2c0f3816b005625a20e0c1930242081a0dfc2130ce100ce01988c880f70c5c03d41bd8f261e2436186d10cfe09e20dcc03311920e440daca15036900ce01983c703021a4a019c033123d059610b80ed0019058e0b1816502e505ee05f83c281730e640e1409d81c203b405340338016018c02d89190c861f5446e88b30f32285431b803310520e7c1ce88651102084c04e817b098a02cc05c40338016190c04c88b30756018c02d8799155e00cc38084c5016626cc5398102836b01443cc41ad818210a20d1c0a90f3106860618000833f034c1f340c78186031c12e4197862a00a62d68028832b018c02d4181815202320bcc1290f1505de09480d302b601c410b8a4a82eb030408d4037818202b406780ff0236006407c842908a200da08dc0ed01c2046a045c3910691018e349808b0eb20232007c00f00c50276007809c822f003c08b4009801e00220b9c00f12ad05ae007863282cf003c0ca4161801e2e5a0acc00f04910546007843c8293003c1b64147801e19920a2c00f0e3504f6007865e8117022c0df412381ba283c0c440c5812e0314188810e81172b34091813d04da0e543ac808a828702cc07c4141866a0cf4049c31f012504f63ac85c5159a006c00e8ab900862c5a09dc0ed042d048e2d088fe817306bc07c409b8c0a0b5c32440939166038c40e409181ca14bc081408f8a5e043a046ca81003600740098052811700744bf40698fea01f442e405781c2029a011c1bd0205006607f80cf0841003e02b8069118a))) (q (q (ReplayFast.packedGroup 6 0x3f406980050a4202d432081e107460eec1de804b07c9015607e80d3063a0014068824b0c160d2c3ab83590f3606641d183bb00960f940f08305016a0322025c005094e092c2c3860b06f20e54006820513361b6c37089810cce15d41398275015e026a012c0fd000a03442c3860b021a00944568787130226cc25e85210c7200f60318936801f092c307820d0ec61b9437886c3001e1ca2012c587018e183a002c693000a00941258643021a230a012c0fd004a232c07387c9013e245441580e3116a19241c181f4804b030407e80cd063a015412585870c16009401e86ed0f1e072431084a9098e180c464853f0d3d00f63a080630c1e233a012c0c101fa03342c3860b01a6039c00085050f92027c290804b0bde22cc32483b5014d0016349824b000a14fc307803d0ec61bc405180fd004a063403d400581fa018c09a8887019a0304012805b0862233c07c800107220012012c0c1019a1f24048808a801f00940074113821a161c58080c79302031a086c5870c1625e43c3861c81fb018c00f824b0b0e182c08986bb0f0e062408684cb022e183c3b186f1008a06e446e888101fa072409b8572822f011448c41139302183c1258979006a292405188b8821b161c305862081fb072c086804f082e1c3c57e864d06b207f409c827481f717541ca830f0316276204cc39b0019017e2fe84890906120404c81b2803f2a44409805f0ffa03ec07e87f702261fec18f837913b200344088063101a084c00f87f30b12268c12a86db0dc213144b280c101f203a429f89cd04061224022880681d30304056811a803f204c02f87fd01f603f43fb89d9001a018c406821310221fec03b812d0db61b844d9896500be1ff418a80c10b5a00a42f985bb0bae140408d801f021e03a43fc411381f61caa07ec3910e5503ee054870c80cf172c046405f808a017a016c00b005a0dec03340f58f9203be4fb800c8193030406440ed8152296a075c115099204fa074c521076a1902073c0c101cd0386054809f104d032607b8000818f1e1c45640c3864a0ed41b840ab9522222c26680451101029e4d486408137193c09e40898b0e095200cc0c10031021e06085590a020fe400cc0ad003101fe1c880d307c501f63968b8080f706e4440406f855e0ab428040698b0e026a023c3850d7e05fc0b14043808a23241cb81b4801b2a84006837900f500360228865008e0034021885d099a1fd406984c5018201bc07c400d801a2164023806910ae010c03f8a51106e27a4550802880d30114034804310ba0e4403d85bb00c621ac006885910ca021c044811500f90226021885d0722018c435804700f6022441b8589001a216430581890f0e25e4053845714c9029e021885d0722003442c8855136d0226021885d0722018c435807b0b76021c05d89e90182046c0fd4087801a2164023860b0b0606243c486d103e6140203dc05114c901a6021885d0722011400688590fea273c05581f7044e01a443580d307d20f8c17483a300f6021c0f2407b808e219400688590c16010c42e8391139e02ac113806910d616240fb80d307c60fa417482db00f61884263807d806e219a03dc3a3019a1e1c3c989790d8609e4398805902b6042c0d48357014e04cc2ff80c301fe06f2038c7c902ea022a037c0a914c9010e003807a807f01f402d402b81f6073a012c025005609d201ec60b0b0e053401ac60b0b0e269a006c03f001a0efc04e83c103c203241f4400d811201bc006816d13421d1c01a8043019e07dc01f80c7007e0de41c8885710b600f42c081c2801b00343fa808900de07dc023807b10ce182423f80e90f1201c41bc80e108aa188436d86e310b60a8452282030a9601fa070c0e100e103a600687f5011201bc0fb8071129e01ec1bc845501c303ac01f40c9811200fc1d1821707b20f6c438885b01da03aa038c03f00e20322006c03f001a034c066817707c60f0410b852f01d101c61df83c101c1003601f80cd01a60224037807b090e0034061807101f205740ad8185067e289a006c379011201bc0fb803f10b60034075803d811200f4023400d807e003441b80470b0e0552075c39110ad022603d803f0112011a037c03f00de0e8c10b887110b603ac1ec83db01da029442b40ed86f2011c302807b007e0c7c1cb88170186038c19b86db129e26cc3c486210b0217d42f98635002f175c00b810e81d701bc075813b007d03ae01f827f00dd038604e81e107d101be03d80ab10ae0324070881701c601ba070c397007d01be055885700ee03241bc885b063e0cdc4a78789008e18842c0806f106e1624566886a819300fc063c3e107c603840f040ab814a00fa037c03f078e27a40378284807f217401f832f0c5a01140558864807f00fc03d4069844a2bca024c0bb009100fe42b885d090e031c034885d00fa121c1a089cf007e016c43840c786f202ae02688708133053c0a24089898a133426387f502ee219a043c32510b5011e437804711d501fe031886a80f70114432406f84b6015a032c85300ca01fc037808904b6015c03d821680af021c02b83e6811301bc42983611282085a043c0ed07cd01fe429831500dd01964298065003e234a01cc5ad007101be4698065801624f201fc07f046608943a3403b86a20f4201cc075019a06b2008c0110252034401c878b0231) (ReplayFast.packedGroup 6 0x5c36d84450fd223c4262805f0286080c29f80e8802f15042de8552802b03642814007899a062406e812a800700a400386930c0a005422280a90166014458a806301220de40028027003e005c04d807d0db61b844a789811366199c3c4803d0c42062426284cb0286040c08b809d07b60f7429080030be2175c05f82e50042190429f83610f7a0ee40ac40178d26007c031839106f20244302888710ea00943108787136600bc1d183d907b6005c2f8402f8d26181431087930d8619ac1048031005e0d84120827305d217c417280568063288c06a82e91679009e05480e6802b00a4003801d0026006c0138063012218dc52d8379072208245a58a83063e09540738014804f004c00e802904da00c4013839100c6003402a8340804f034c3e481a301c2027c009801d00360fdc5488a830212038c02180d113be055c0ae82e30216049c02e802706f20102018c7c90346038404f85050036004c00e80290d26181400f8015020a03643108789090a2a0c154803500c62c92014c00700520e4431b8051013e1f24009801b15720c540fd834301a60412014c0070052065c41c402f8f7221e430288730c420ed419287870de6030c14a8046805300a40548063000e2c54002805106f202440cb883d13ce0c7c08080a90286034c00f8035005d00a655c83150052001e34986050b962a8432a801d0026006c024801f002a01a40358a9b00622ae403686d504260c74003406d862a03a40fd40318d261814024801f0b96004c00e801b002a01a40358a9b0caa188437f83eb154217142dd82090576001c5418031142a067401b89848063007400987c9006208f2003c007037d01ae2e58013003a006c1fb8655154217142dd80811572015410480a505761b54003825480d3172c009801d0036012400a8655154216ec02681f70426029454140498b960074009801b04460fdc32a8aa10b76012450a8069098a131c4c289df0032030401c8423153614fc55c805915320824125846a80d3034c2e58013003a006c1fb869300d62a0c03f8391046a0fa454d85e70bd20b6c18a8b4b1572099c034809480d7172c00e80130036088c1fb8655154216ec109804d018202b4066842080931f2404281e8800f048c00340438a0a03840d1804300920dda026c607168901262f78a82808702a44c2403b9522222a005c00b11a500ae015802f808a2122015c48706f200ac026869280570e4441f402783c2067a008c2130a921a4c243803f004e038c1c6802f098a131c06088cb007620fc00885ad00ea00ac18e842b0b0614fc1fc81b280771524243803f005e131c46580e3018213140b782130b1203c436d86e10cce259404385bb0076273429f84890406041a01dc0ad01fe17d421482e901bd00be071802f005a2544078402f8a92121c01f80e300ee20fc03a80f10dc6253c15087890c42160c01580cd038a00bc465402d80ee06ea015c4e500ea16b407f81310091009e002809f0141001e1c3838d0086001640e8063105e2a4441982c10f261b9400283c7004d001600281af000e04440458828800b207c5488833106a190c00281d3103e01ec0154005903e018c417883500562a444198643005a1e2436880050b06181c037806b007500b654882c1106500ae550800700561d140888636805720645488833103e0b0441087ad103a00b43494005906a2a44419881f000a206416088210f5a190c015881c805b190c015c02d0756032a002c007105200143a280c6800b001440a881f103a01ec01583ab106900ae1788a9110660b043c98961161e0f3a002c81f01762074002881b041602f40c981a902f601ca002c00710521b240158a911066182c1d2832505821e1c4bc83570216001c414806d0009012605d80750092020c110404b8b7e05ca003c04b000e207a025c063103a20bc1e38a9110660b043c986e5004f0384048812d10321d2431b85cb104d002629f87890da216ac4ae878713021e3c2a1848d0cda0cac12281fd0902251c22481ef0012170c0a8876c801b03bc3498181001a028c00f400d8096018c07a81b90d2603bc5488135030200341bb8b4b14b60074009801b0c0a13342c486210f0e009c17180b90935012e550809901ea06e4003869301de029c41f808d00960322053c00d014e2ae2058c0b10e99037e02c816880c3018455085f481b70ffc06d89468147034c051400d81f60032064c18b0019031e06f800c817302e400640af8546061a055c9f50019029e4fe800c81470e3c006409b85462952048c9d9001901ee15188e680c307fc006405b93ba003202ac2a30475013e151831a80970c2c006403d80c20dd201ac0770e5a25440c440119122004441f402581561fda002c7f1022a20aa000c001000a009401a8113075a22a201ac6431151009645f800580020c94007879b0dda1d0401a8001001e044c29f80050a7e00f2007c3a513e50016321804a8003000407e800501a2092c2c380d3001e1bb433381fb05d209dc02c815b024e0782007c0010d260e44324811f1695000600080250c1e1d8c378800e804b000415a400f911a192443a4001804a003c5878000801f0c7407e81350b0e182c1a5860f0ec61bc43ab800e80030004025c063119d000601e80fd01a60014068804b01820002025c60b0b0e092c02a86ed0e8215d402786eb0f42)) (q (ReplayFast.packedGroup 5 0x4004800b017e02b42f5400b81ee031402740098606033400440058c6e0e7400280d9000622a400680b3000202b42f585f5017e0024067800b009e025c05b808e8017000c46586931522002c26680b30002004408780530a42082c448800f064a1bba008c6930c0a06bc10a820b1122045400783251389002605980230285001e001803300061a4c04680b30302018c00980011522002c01f8877000e131426681430206007c0d28011015a0182003c00300c61a4c01f8877030218dc1bc808d01662a4400580130002002441f80bb00b617d4003821300220ba411b801f01ba077437186e105421b4c00a829b119603fc06780b5097500561fc854d00f21172004c00300c61a4c01f8877030218dc1bc80131522002c2c4802d041a006c09582550032024a000c063008a005c00680c10d262a44001800b0c0a004c0dc803f11821f14129808d0302064431b85ad03aa1d2401580af0012007c066814302060394079852f02f22244000800f064a175c52781e48013160c2668189009a1e1c3c485bd12ba0054004401781821a4c001808d0302172c31b819106f216042d68045002d006e3498013007e001c43b40178d26004c29f8a91001600cc01f88a910ee20fc18f8007041a006404481410db61b844b280168033027c05540078d2618140088213000e007a009c8cf007e2462001ca9100061604009854700320c542fa80b306ed006654880130a8e000c2c088530032018c060807101d200dc2fa891d06ee249c0f080a900a2039c087805306f20e4400f852103562724058836311490066548858500c624d2009c0030026006c03180188037018c0098003003602a407685891571006e0098a910006006c5b1801d0caa18dc1bc8391018203a401b80e7110e043c52d80531246007c290852f035602c41b188a0803b004c548800300362d8c2c48abb13920304074803701ce043c55c80531096007c290852f0356172c028837906c602c441d401b8b02018c03880198b06161c42740138006008400980030b0201c2009c0030b0200940cb85cb0caa285400e80130036088c1fb8aa1003202040608039130a2a6c212801f00b2009c036877c804f084c18e80dd06721a340754025800600862c18655032d00260c487890da2257429f83f301b60024577804a802f080c244855480072a44001854706ee02a40738a910152018c49a8051072200ec45e831f0122084c58a800506f211143f488f10d26007c06b833b0db61b8c37086f30d220a844b28017008a247401080db0a06011c0a483b5076e0ee44528147036e0192010c0a901222a44031893504260c7c19d86e112ca) (ReplayFast.packedGroup 1 0xd26000c03380450d26000c000808d0166001405685f4800b1a4c0018063011a060400381b9007e001400f800d0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1856964 : (runProg 6 (evenMask 217) (s1856964,get4 s1856964 0) p1856964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h48 h58 h92 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1856964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,Z871,(R Z1735 u36 36),(R u57 Z2928 57)⟩,⟨⟨(R Z294 u69 69),Z4025,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1002,(R u57 Z2070 57),Z3422⟩,⟨⟨Z486,(R Z4118 u48 48),Z486,Z486⟩,Z1213,(R u37 Z2294 37),Z3614⟩,⟨Z678,Z1505,Z2647,Z3839⟩⟩,⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z895,(R u100 Z1865 100),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2167 u105 105) u122 122),Z3455⟩,⟨⟨Z522,(R Z4140 u48 48),Z522,Z522⟩,(R u57 Z1244 57),Z2382,Z3670⟩,⟨(R u71 Z736 71),(R Z1547 u93 93),(R u120 (R u100 Z2685 100) 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u101 Z1890 101),(R Z3237 u61 61)⟩,⟨⟨(R u1 Z392 1),Z4065,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1125,(R (R Z2220 u105 105) u123 123),Z3512⟩,⟨(R Z571 u28 28),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2493 57),Z3733⟩,⟨Z785,Z1585,(R (R Z2774 u56 56) u62 62),(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,Z954,(R u37 (R u7 Z1971 7) 37),Z3331⟩,⟨⟨Z458,Z4087,Z458,Z458⟩,(R u71 Z1171 71),Z2256,Z3568⟩,⟨Z602,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2591 u113 113) u122 122),Z3789⟩,⟨Z809,(R (R Z1654 u92 92) u128 128),(R Z2830 u56 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3952,(R u1 Z15 1),(R u1 Z15 1)⟩,Z877,(R u100 Z1752 100),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z304 7),Z4029,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1020 u92 92),Z2119,Z3430⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,Z1220,Z2347,Z3620⟩,⟨Z703,Z1512,Z2662,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,(R u100 Z1869 100),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z334,(R Z4050 u93 93),Z334,Z334⟩,Z1080,Z2174,Z3472⟩,⟨⟨Z529,(R Z4146 u127 127),Z529,Z529⟩,(R u57 Z1251 57),(R Z2406 u48 48),Z3710⟩,⟨(R u71 Z748 71),Z1556,(R u120 (R u100 Z2690 100) 120),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,(R u37 Z1911 37),Z3317⟩,⟨⟨Z440,Z4070,Z440,Z440⟩,Z1129,Z2227,Z3522⟩,⟨Z577,(R (R Z1340 u92 92) u122 122),Z2541,Z3746⟩,⟨Z791,Z1616,(R u120 Z2792 120),Z3912⟩⟩,⟨⟨⟨Z181,(R Z4010 u48 48),Z181,Z181⟩,Z966,(R u101 (R u71 Z1997 71) 101),Z3337⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1182,(R u100 Z2260 100),Z3574⟩,⟨(R Z621 u5 5),(R (R Z1393 u89 89) u123 123),Z2601,Z3803⟩,⟨(R u1 Z823 1),(R (R Z1658 u92 92) u128 128),(R u120 Z2898 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,Z1758,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z316 7),Z4035,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1025,(R Z2138 u58 58),Z3437⟩,⟨⟨Z499,(R Z4130 u127 127),Z499,Z499⟩,(R u120 Z1224 120),(R u126 Z2367 126),Z3645⟩,⟨(R u7 Z710 7),(R u126 Z1539 126),(R u100 Z2676 100),Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3975,(R u65 Z62 65),(R u65 Z62 65)⟩,Z907,(R u37 Z1875 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4055 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1097,Z2188,Z3500⟩,⟨⟨Z541,(R (R Z4152 u48 48) u127 127),Z541,Z541⟩,Z1305,Z2465,Z3716⟩,⟨Z759,Z1563,(R u37 Z2703 37),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,(R u101 Z1936 101),Z3321⟩,⟨⟨Z447,Z4074,Z447,Z447⟩,(R u7 Z1139 7),(R (R Z2248 u36 36) u48 48),Z3530⟩,⟨Z587,Z1361,(R Z2562 u58 58),Z3756⟩,⟨Z798,(R Z1629 u28 28),(R u126 Z2797 126),Z3919⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4016 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,Z976,(R u120 (R u100 Z2049 100) 120),Z3352⟩,⟨⟨Z477,Z4097,Z477,Z477⟩,Z1193,(R u100 Z2264 100),Z3579⟩,⟨Z653,(R Z1469 u61 61),Z2616,Z3821⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2909 120) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,(R Z1788 u36 36),Z3052⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R Z2143 u58 58),Z3446⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u120 Z1228 120),(R u126 Z2372 126),Z3663⟩,⟨(R u7 Z722 7),Z1543,(R u120 Z2680 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3981,(R u65 Z66 65),(R u65 Z66 65)⟩,Z912,(R u37 Z1882 37),(R Z3232 u61 61)⟩,⟨⟨(R u71 Z369 71),(R Z4059 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1113,Z2214,Z3506⟩,⟨⟨Z555,Z4159,Z555,Z555⟩,(R (R Z1312 u28 28) u58 58),(R Z2485 u128 128),Z3725⟩,⟨Z770,Z1569,(R Z2722 u61 61),Z3903⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z947,(R u101 Z1940 101),Z3326⟩,⟨⟨Z453,Z4083,Z453,Z453⟩,(R u71 Z1161 71),Z2252,Z3548⟩,⟨(R Z596 u92 92),(R Z1365 u28 28),(R Z2567 u58 58),Z3776⟩,⟨Z803,Z1634,Z2817,Z3923⟩⟩,⟨⟨⟨Z247,Z4020,Z247,Z247⟩,(R Z996 u28 28),(R u100 Z2055 100),Z3385⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,(R Z1205 u56 56),Z2268,Z3594⟩,⟨Z662,Z1500,(R (R Z2642 u113 113) u123 123),Z3830⟩,⟨Z865,Z1712,(R u57 Z2921 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,Z873,(R u100 Z1749 100),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R Z295 u69 69),Z4026,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1017 u92 92),(R u57 Z2074 57),Z3424⟩,⟨⟨Z487,(R Z4119 u48 48),Z487,Z487⟩,(R u120 Z1215 120),(R Z2299 u61 61),Z3615⟩,⟨Z695,Z1506,Z2649,Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,(R u100 Z1866 100),(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R u71 Z331 71),Z4045,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,(R (R Z2168 u105 105) u122 122),Z3456⟩,⟨⟨Z523,Z4141,Z523,Z523⟩,(R u57 Z1245 57),Z2394,Z3699⟩,⟨(R u71 Z739 71),Z1553,(R u120 Z2686 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3271⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1126,(R (R Z2222 u105 105) u123 123),Z3515⟩,⟨(R Z572 u28 28),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2497 57),Z3739⟩,⟨Z787,(R (R Z1603 u93 93) u127 127),(R (R Z2777 u56 56) u62 62),(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4007,(R Z163 u36 36),(R Z163 u36 36)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z3332⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R u71 Z1172 71),(R u100 Z2257 100),Z3569⟩,⟨Z605,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2592 u113 113) u122 122),Z3792⟩,⟨Z811,(R (R Z1655 u92 92) u128 128),(R u120 Z2839 120),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3953 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,(R u100 Z1753 100),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z305 7),Z4031,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1021 u92 92),Z2122,Z3432⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,(R u120 Z1221 120),(R (R Z2350 u48 48) u62 62),Z3632⟩,⟨Z704,Z1514,(R (R Z2673 u36 36) u56 56),Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3972,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,(R u100 Z1870 100),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z337 7),(R Z4051 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1085,Z2177,Z3477⟩,⟨⟨Z531,(R Z4147 u48 48),Z531,Z531⟩,(R u57 Z1253 57),Z2415,Z3712⟩,⟨(R u71 Z749 71),Z1557,(R u120 Z2691 120),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,(R u37 Z1913 37),Z3318⟩,⟨⟨Z443,Z4071,Z443,Z443⟩,(R u7 Z1132 7),Z2233,Z3524⟩,⟨Z579,Z1341,Z2544,Z3749⟩,⟨Z794,Z1626,(R u126 (R u120 Z2793 120) 126),Z3913⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4011,(R u100 Z182 100),(R u100 Z182 100)⟩,Z969,(R u101 (R u71 Z1999 71) 101),Z3339⟩,⟨⟨Z470,Z4092,Z470,Z470⟩,Z1183,Z2261,Z3575⟩,⟨(R Z625 u5 5),Z1450,Z2607,Z3810⟩,⟨(R u1 Z827 1),Z1659,(R (R u120 Z2906 120) u128 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3959 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z882,Z1763,(R u57 Z3013 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,(R Z2140 u58 58),Z3439⟩,⟨⟨Z500,(R Z4131 u127 127),Z500,Z500⟩,Z1225,Z2368,Z3647⟩,⟨(R u7 Z713 7),Z1540,Z2677,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3977,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u37 Z1876 37),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u71 Z365 71),(R Z4056 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1098,Z2191,Z3501⟩,⟨⟨Z545,Z4153,Z545,Z545⟩,(R Z1309 u28 28),Z2470,Z3718⟩,⟨Z761,Z1564,(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3996,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,(R u101 Z1937 101),Z3322⟩,⟨⟨Z450,Z4076,Z450,Z450⟩,(R u7 Z1145 7),(R (R Z2249 u36 36) u48 48),Z3531⟩,⟨(R Z593 u92 92),(R Z1362 u28 28),(R Z2563 u58 58),Z3757⟩,⟨Z800,Z1630,Z2798,Z3920⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4017,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z992 u28 28),(R u120 Z2051 120),Z3353⟩,⟨⟨Z478,Z4098,Z478,Z478⟩,Z1194,Z2265,Z3589⟩,⟨Z654,(R Z1470 u61 61),Z2618,Z3823⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2910 120) u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u100 Z1799 100),(R Z3073 u58 58)⟩,⟨⟨(R u71 Z322 71),Z4041,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1049 u5 5),Z2161,Z3451⟩,⟨⟨Z514,Z4135,Z514,Z514⟩,Z1229,(R u126 Z2374 126),Z3665⟩,⟨(R u7 Z723 7),(R u126 Z1544 126),Z2682,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,(R u37 Z1885 37),(R Z3233 u61 61)⟩,⟨⟨Z386,(R Z4060 u93 93),Z386,Z386⟩,Z1116,(R (R Z2217 u105 105) u123 123),Z3508⟩,⟨⟨(R Z567 u28 28),(R Z4161 u127 127),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1313 u58 58),(R Z2486 u128 128),Z3726⟩,⟨Z772,Z1571,Z2753,Z3904⟩⟩,⟨⟨⟨Z152,(R Z4001 u93 93),Z152,Z152⟩,Z948,(R u101 Z1941 101),Z3327⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,(R u71 Z1163 71),Z2253,Z3563⟩,⟨(R Z597 u92 92),(R Z1366 u28 28),Z2586,Z3778⟩,⟨Z804,Z1635,Z2821,Z3924⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,Z997,(R u120 (R u100 Z2056 100) 120),Z3386⟩,⟨⟨Z482,Z4115,Z482,Z482⟩,Z1209,(R u100 Z2269 100),Z3595⟩,⟨Z673,Z1501,(R Z2643 u113 113),Z3833⟩,⟨Z866,Z1729,(R u57 Z2922 57),(R Z3944 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,Z875,(R u100 Z1750 100),(R u57 Z3000 57)⟩,⟨⟨(R Z297 u69 69),(R Z4027 u48 48),(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1018 u92 92),Z2086,Z3425⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,(R u120 Z1217 120),Z2329,Z3616⟩,⟨Z697,Z1508,Z2651,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,(R u100 Z1867 100),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z332 71),Z4047,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1077,(R Z2169 u122 122),Z3458⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R u57 Z1248 57),Z2401,Z3707⟩,⟨(R u71 Z740 71),Z1554,(R u100 Z2687 100),Z3887⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,Z921,Z1905,(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1127,Z2223,Z3517⟩,⟨Z573,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2499 57),Z3742⟩,⟨Z788,(R (R Z1605 u93 93) u127 127),(R u126 (R u120 Z2790 120) 126),Z3909⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4008,(R Z164 u36 36),(R Z164 u36 36)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z3333⟩,⟨⟨Z460,(R Z4089 u48 48),Z460,Z460⟩,(R u71 Z1174 71),(R u100 Z2258 100),Z3570⟩,⟨Z609,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2594,Z3793⟩,⟨(R u1 Z814 1),(R Z1656 u128 128),(R (R Z2858 u117 117) u127 127),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z879,(R u100 Z1754 100),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z306 7),(R Z4033 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1022 u92 92),Z2126,Z3433⟩,⟨⟨Z496,Z4126,Z496,Z496⟩,Z1222,(R (R Z2353 u48 48) u62 62),Z3635⟩,⟨Z705,Z1517,(R u120 Z2674 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3973 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z905,(R u37 Z1873 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4052 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1087,Z2183,Z3483⟩,⟨⟨Z535,(R Z4148 u48 48),Z535,Z535⟩,(R u57 Z1254 57),(R (R Z2432 u109 109) u127 127),Z3713⟩,⟨(R u71 Z751 71),Z1560,(R u120 (R u100 Z2692 100) 120),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3992 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z928,(R u101 Z1932 101),Z3319⟩,⟨⟨Z444,(R Z4072 u48 48),Z444,Z444⟩,(R u7 Z1135 7),Z2239,Z3527⟩,⟨Z581,Z1355,Z2553,Z3753⟩,⟨Z796,(R Z1627 u28 28),(R u126 (R u120 Z2794 120) 126),Z3914⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4012,(R u100 Z183 100),(R u100 Z183 100)⟩,Z970,(R u101 (R u71 Z2000 71) 101),Z3341⟩,⟨⟨Z472,Z4093,Z472,Z472⟩,Z1184,Z2262,Z3577⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z1455,Z2610,Z3816⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2907 120) u128 128),(R Z3937 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1765,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1032,(R Z2141 u58 58),Z3443⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,(R u120 Z1226 120),(R u126 Z2369 126),Z3651⟩,⟨(R u7 Z714 7),(R u126 Z1541 126),(R u120 Z2678 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3979 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R u37 Z1879 37),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z366 71),(R Z4057 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1101,Z2193,Z3503⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,(R (R Z1310 u28 28) u58 58),Z2479,Z3722⟩,⟨Z764,Z1566,(R u37 Z2712 37),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3998 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z944,(R u101 Z1938 101),Z3324⟩,⟨⟨Z451,(R Z4078 u127 127),Z451,Z451⟩,(R u7 Z1148 7),Z2250,Z3534⟩,⟨Z594,(R Z1363 u28 28),(R Z2565 u58 58),Z3763⟩,⟨Z801,(R Z1631 u28 28),(R u126 Z2799 126),Z3921⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4018 u93 93),(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z994 u28 28),Z2052,Z3382⟩,⟨⟨Z479,(R Z4101 u127 127),Z479,Z479⟩,Z1196,(R u100 Z2266 100),Z3591⟩,⟨Z656,(R Z1472 u61 61),Z2619,Z3824⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2911 120) u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3964 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,Z1817,(R (R Z3074 u28 28) u58 58)⟩,⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1050,(R (R Z2164 u105 105) u122 122),Z3452⟩,⟨⟨Z515,Z4137,Z515,Z515⟩,(R u57 Z1239 57),(R u126 Z2375 126),Z3666⟩,⟨(R u7 Z725 7),(R u126 Z1545 126),(R u100 Z2683 100),Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,(R u37 (R Z1888 u5 5) 37),(R Z3234 u61 61)⟩,⟨⟨Z387,(R Z4062 u93 93),Z387,Z387⟩,Z1119,(R Z2218 u105 105),Z3509⟩,⟨⟨(R Z569 u28 28),(R Z4166 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1314 u28 28) u58 58),(R Z2487 u128 128),Z3727⟩,⟨Z775,Z1572,Z2760,Z3905⟩⟩,⟨⟨⟨Z153,Z4002,Z153,Z153⟩,Z950,Z1957,Z3328⟩,⟨⟨Z456,Z4085,Z456,Z456⟩,(R u71 Z1165 71),(R u100 Z2254 100),Z3564⟩,⟨(R Z598 u92 92),Z1384,(R (R Z2588 u113 113) u122 122),Z3780⟩,⟨Z805,Z1646,Z2824,(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z264,Z4023,Z264,Z264⟩,Z999,(R u120 Z2057 120),Z3388⟩,⟨⟨Z483,Z4116,Z483,Z483⟩,Z1210,(R u37 Z2278 37),Z3596⟩,⟨Z675,Z1502,(R (R Z2644 u113 113) u123 123),Z3835⟩,⟨Z868,Z1730,(R u57 Z2926 57),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3951,(R u1 Z7 1),(R u1 Z7 1)⟩,Z876,(R u100 Z1751 100),(R u57 Z3001 57)⟩,⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1019,Z2117,Z3427⟩,⟨⟨Z490,Z4121,Z490,Z490⟩,Z1219,Z2336,Z3619⟩,⟨Z702,Z1511,Z2656,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,(R u100 Z1868 100),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4049 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1079,Z2170,Z3469⟩,⟨⟨Z526,Z4144,Z526,Z526⟩,(R u57 Z1250 57),(R Z2404 u48 48),Z3708⟩,⟨(R u71 Z746 71),Z1555,(R u100 Z2689 100),Z3888⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z922,(R u37 Z1910 37),(R (R (R Z3290 u48 48) u56 56) u62 62)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4069,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1128,Z2226,Z3519⟩,⟨Z576,(R (R Z1339 u89 89) u122 122),(R u57 Z2503 57),Z3743⟩,⟨Z790,Z1606,(R u120 Z2791 120),Z3910⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,Z964,(R u101 (R u71 Z1988 71) 101),Z3335⟩,⟨⟨Z467,(R Z4090 u48 48),Z467,Z467⟩,(R u71 Z1175 71),Z2259,Z3572⟩,⟨(R Z620 u5 5),(R (R Z1392 u92 92) u123 123),Z2598,Z3801⟩,⟨(R u1 Z817 1),(R (R Z1657 u92 92) u128 128),(R u120 Z2889 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,Z1755,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z315 7),(R Z4034 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1023,Z2128,Z3434⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,(R u120 Z1223 120),Z2366,Z3644⟩,⟨(R u7 Z707 7),Z1537,Z2675,Z3862⟩⟩,⟨⟨⟨Z61,Z3974,Z61,Z61⟩,Z906,(R u37 Z1874 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u7 Z340 7),(R Z4054 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1091,Z2185,Z3488⟩,⟨⟨Z540,(R Z4150 u48 48),Z540,Z540⟩,Z1288,(R (R Z2434 u109 109) u127 127),Z3715⟩,⟨Z758,Z1562,(R u100 Z2693 100),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,(R u101 Z1933 101),Z3320⟩,⟨⟨Z446,Z4073,Z446,Z446⟩,(R u7 Z1137 7),(R (R Z2245 u36 36) u48 48),Z3528⟩,⟨Z585,Z1358,Z2560,Z3754⟩,⟨Z797,(R Z1628 u28 28),(R u126 Z2796 126),Z3918⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,Z971,(R u100 Z2048 100),Z3351⟩,⟨⟨Z476,Z4094,Z476,Z476⟩,Z1187,(R u100 Z2263 100),Z3578⟩,⟨Z652,Z1461,Z2615,Z3820⟩,⟨Z833,(R u37 (R u1 Z1672 1) 37),(R u120 Z2908 120),(R Z3938 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,(R Z1787 u36 36),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1044 u5 5),(R Z2142 u58 58),Z3445⟩,⟨⟨Z509,(R Z4133 u48 48),Z509,Z509⟩,(R u120 Z1227 120),(R u126 Z2371 126),Z3661⟩,⟨(R u7 Z716 7),(R u126 Z1542 126),(R u120 (R u100 Z2679 100) 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,(R u37 Z1880 37),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨(R u71 Z368 71),(R (R Z4058 u48 48) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1102,Z2194,Z3505⟩,⟨⟨Z550,(R Z4157 u127 127),Z550,Z550⟩,(R (R Z1311 u28 28) u58 58),(R Z2482 u128 128),Z3724⟩,⟨Z769,Z1568,(R u37 Z2716 37),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,(R u101 Z1939 101),Z3325⟩,⟨⟨Z452,Z4082,Z452,Z452⟩,(R u71 Z1158 71),(R u100 Z2251 100),Z3545⟩,⟨(R Z595 u92 92),(R Z1364 u28 28),(R Z2566 u58 58),Z3775⟩,⟨Z802,(R Z1632 u28 28),Z2806,Z3922⟩⟩,⟨⟨⟨Z188,Z4019,Z188,Z188⟩,(R Z995 u28 28),(R u120 (R u100 Z2054 100) 120),Z3384⟩,⟨⟨Z480,(R Z4102 u127 127),Z480,Z480⟩,Z1199,(R u100 Z2267 100),Z3593⟩,⟨Z661,(R Z1473 u61 61),(R (R Z2641 u113 113) u123 123),Z3825⟩,⟨Z864,(R u101 (R u65 Z1698 65) 101),(R u57 Z2920 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u100 Z1847 100),(R (R Z3075 u28 28) u58 58)⟩,⟨⟨(R u71 Z328 71),(R Z4043 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2166 u105 105) u122 122),Z3454⟩,⟨⟨Z519,(R Z4139 u127 127),Z519,Z519⟩,(R u57 Z1242 57),(R Z2377 u109 109),Z3668⟩,⟨(R u71 Z733 71),(R u126 Z1546 126),(R u120 Z2684 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,Z916,(R u101 Z1889 101),(R Z3235 u61 61)⟩,⟨⟨(R u1 Z389 1),(R (R Z4064 u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1124,(R (R Z2219 u105 105) u123 123),Z3510⟩,⟨(R Z570 u28 28),Z1331,(R u57 Z2490 57),Z3732⟩,⟨(R Z780 u48 48),Z1584,Z2772,Z3906⟩⟩,⟨⟨⟨Z155,Z4004,Z155,Z155⟩,Z952,Z1958,Z3330⟩,⟨⟨Z457,Z4086,Z457,Z457⟩,(R u71 Z1169 71),Z2255,Z3566⟩,⟨Z599,(R (R Z1388 u89 89) u92 92),(R (R Z2589 u113 113) u122 122),Z3784⟩,⟨Z806,(R Z1653 u92 92),(R Z2829 u56 56),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z267,Z4024,Z267,Z267⟩,Z1000,(R u57 Z2067 57),Z3390⟩,⟨⟨Z485,Z4117,Z485,Z485⟩,(R u120 Z1212 120),(R u37 Z2285 37),Z3613⟩,⟨Z677,Z1503,(R (R Z2646 u113 113) u123 123),Z3837⟩,⟨Z869,Z1732,(R u57 Z2927 57),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1856964 ok1856964)
