import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 69823350956091) (lf 140203773452463) (lf 136350717116456)) (node (lf 119307817394327) (lf 12175328519692063703106) (lf 140754603065534) (lf 14362001480)) (node (lf 6778363941) (lf 123709622493337) (lf 3359031) (lf 6778363941)) (node (lf 1450033) (lf 130857387475110) (lf 3539325) (lf 1450033))) (node (node (lf 319495) (lf 106115691372703) (lf 1007667) (lf 126456051843126)) (node (lf 221197) (lf 13758931085) (lf 141303956250817) (lf 16107823216)) (node (lf 127005338443943) (lf 6510321741) (lf 3260747) (lf 127005338443943)) (node (lf 132504104607919) (lf 8121098313) (lf 589831) (lf 132504104607919))) (node (node (lf 1302673) (lf 175926223028272) (lf 8523800631) (lf 12885491776)) (node (lf 14966595743) (lf 101553901283135817486237712) (lf 3416479) (lf 126458199326806)) (node (lf 1400875) (lf 140202699612375) (lf 3408225) (lf 1400875)) (node (lf 1499191) (lf 68727060930637) (lf 16644104312) (lf 1499191))) (node (node (lf 11879587985) (lf 581699) (lf 2072701) (lf 1736899)) (node (lf 123705863905425) (lf 122060287959238) (lf 3277083) (lf 136354877866086)) (node (lf 8707709976289488486564) (lf 9445746397715736690848) (lf 3228023) (lf 8707709976289488486564)) (node (lf 101717107875993) (lf 139104396091565) (lf 16107372656) (lf 101717107875993)))) (node (node (node (lf 1597573) (lf 69823350956079) (lf 62129856946225) (lf 13892943916)) (node (lf 972878685320454294) (lf 1794255) (lf 141304359002353) (lf 16107044936)) (node (lf 125905692598437) (lf 6376104027) (lf 3359035) (lf 125905692598437)) (node (lf 35737416605737) (lf 6913040425) (lf 3441023) (lf 35737416605737))) (node (node (lf 1368199) (lf 105015911309487) (lf 2072825) (lf 139650191573046)) (node (lf 1302559) (lf 663631) (lf 9482770506747171700928) (lf 17046683727)) (node (lf 8486322024707295297670) (lf 123709890928845) (lf 3342673) (lf 8486322024707295297670)) (node (lf 106114751766673) (lf 1925227) (lf 1736711) (lf 106114751766673))) (node (node (lf 1695903) (lf 106115691421873) (lf 113039213253971785714155574) (lf 123158187999296)) (node (lf 14966841503) (lf 1008921229322190992) (lf 3383707) (lf 139652339056726)) (node (lf 102816082665643) (lf 1843297) (lf 3424613) (lf 102816082665643)) (node (lf 11437512780695877238806) (lf 59930162339885) (lf 12215058486) (lf 11437512780695877238806))) (node (node (lf 10335994003) (lf 1630403) (lf 1711436586065690716) (lf 15033983072)) (node (lf 2885984291) (lf 122060220711062) (lf 3522847) (lf 138554572243056)) (node (lf 3288719399) (lf 1876069) (lf 3424633) (lf 3288719399)) (node (lf 136902151184553) (lf 9298226494919463764140) (lf 100066832859176) (lf 136902151184553)))) (node (node (node (lf 1597587) (lf 69823216705591) (lf 1153054011731837104) (lf 102266795671606)) (node (lf 1269787) (lf 1053962173398220994) (lf 141304358969537) (lf 1736783)) (node (lf 1026915284316102788) (lf 6376087579) (lf 3350935) (lf 1026915284316102788)) (node (lf 62126769446953) (lf 8121016361) (lf 1245319) (lf 62126769446953))) (node (node (lf 92919001391241) (lf 140200551866527) (lf 2072789) (lf 13893058618)) (node (lf 6375612447) (lf 1712335) (lf 3195139) (lf 15302557796)) (node (lf 92919941079177) (lf 69825498701915) (lf 3424599) (lf 92919941079177)) (node (lf 132504104607913) (lf 16040960235) (lf 15033171975) (lf 132504104607913))) (node (node (lf 3288473613) (lf 141300197728433) (lf 8523849851) (lf 136352327729216)) (node (lf 4362346513) (lf 1761367) (lf 3244303) (lf 136354475212896)) (node (lf 1053944579064422562) (lf 12986944728738600452128) (lf 3211631) (lf 1053944579064422562)) (node (lf 104465954168998) (lf 139104396091627) (lf 1245256) (lf 104465954168998))) (node (node (lf 87421443301523) (lf 954875284410613892) (lf 14093884496544902529118) (lf 16107724912)) (node (lf 11476983971) (lf 66526426882121) (lf 3309867) (lf 11476983971)) (node (lf 7449468967) (lf 1892455) (lf 3187075) (lf 7449468967)) (node (lf 11585104751532957909018) (lf 69826438291503) (lf 11274879016) (lf 11585104751532957909018)))) (node (node (node (lf 13221601413) (lf 106115691405487) (lf 1153054011597390000) (lf 14228570166)) (node (lf 102815008776339) (lf 100344827939109294114897932) (lf 141304224751857) (lf 15034081376)) (node (lf 56628540137507) (lf 68725987057755) (lf 3522881) (lf 56628540137507)) (node (lf 106114751783085) (lf 7584129065) (lf 12483354682) (lf 106114751783085))) (node (node (lf 112159850864772) (lf 9371810785588483047582) (lf 8121147479) (lf 126456320278586)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 3285391) (lf 16913170556)) (node (lf 828759099802173604) (lf 105785658223678075989245982) (lf 3244383) (lf 828759099802173604)) (node (lf 483379) (lf 68726792478821) (lf 15436144742) (lf 483379))) (node (node (lf 11879456909) (lf 9445602264933595545760) (lf 8523833451) (lf 1597512)) (node (lf 106113677910169) (lf 103367511432038939215151126) (lf 3211543) (lf 131956697071716)) (node (lf 11068532857727317475340) (lf 123709890961617) (lf 3342703) (lf 11068532857727317475340)) (node (lf 104465886920854) (lf 139104396091621) (lf 14362542166) (lf 104465886920854))) (node (node (lf 118209782161559) (lf 1035941177349128326) (lf 14093884494345342271550) (lf 17046683715)) (node (lf 3020202019) (lf 119311441764505) (lf 3391797) (lf 3020202019)) (node (lf 11745452199) (lf 15973802182) (lf 3416479) (lf 11745452199)) (node (lf 138551150198956) (lf 140203907735783) (lf 123156577386536) (lf 138551150198956))))) (node (node (node (node (lf 1106053) (lf 35738356211759) (lf 9372022478413690945710) (lf 138549740404776)) (node (lf 119307280507017) (lf 1695949) (lf 140754602934462) (lf 15033172040)) (node (lf 95119098552483) (lf 136903762026649) (lf 3408183) (lf 95119098552483)) (node (lf 35737416622125) (lf 7584145509) (lf 3359103) (lf 35737416622125))) (node (node (lf 581639) (lf 140200686117047) (lf 811091) (lf 131953610063926)) (node (lf 761883) (lf 15906611405) (lf 141303956119745) (lf 16643981391)) (node (lf 127005875314855) (lf 8389402717) (lf 3293515) (lf 127005875314855)) (node (lf 106114751766697) (lf 8121098281) (lf 1105992) (lf 106114751766697))) (node (node (lf 1433745) (lf 175926223028256) (lf 7986798679) (lf 13893107776)) (node (lf 12819095707) (lf 132506252353741) (lf 3449251) (lf 131955757547606)) (node (lf 32438613270563) (lf 140202699579551) (lf 3440993) (lf 32438613270563)) (node (lf 11437260579116744491030) (lf 68727060930605) (lf 16912539772) (lf 11437260579116744491030))) (node (node (lf 14027071633) (lf 680003) (lf 1711436586065690716) (lf 14362001475)) (node (lf 123708011454617) (lf 999917878962077846) (lf 3326235) (lf 138553901154406)) (node (lf 8707655931444491223180) (lf 9445746396616225063072) (lf 3252619) (lf 8707655931444491223180)) (node (lf 136901614297257) (lf 132507057627309) (lf 16644243576) (lf 136901614297257)))) (node (node (node (lf 1204359) (lf 69823350956063) (lf 7584210993) (lf 14228488236)) (node (lf 972878684850667656) (lf 1925327) (lf 141304359002337) (lf 16643981384)) (node (lf 125905424130181) (lf 6241869907) (lf 3391803) (lf 125905424130181)) (node (lf 35737416605713) (lf 8121098343) (lf 3473791) (lf 35737416605713))) (node (node (lf 1630343) (lf 105015911309471) (lf 2040037) (lf 105565599039546)) (node (lf 2214846491) (lf 647239) (lf 9482770506747171569856) (lf 17047347326)) (node (lf 1384489) (lf 1135028616763703500) (lf 3227987) (lf 1384489)) (node (lf 132504104607917) (lf 7449976939) (lf 1736839) (lf 132504104607917))) (node (node (lf 1695919) (lf 141300197744829) (lf 2039929) (lf 125357211287616)) (node (lf 1318945) (lf 6107619411) (lf 3178765) (lf 125359358771296)) (node (lf 102815948431523) (lf 53332690051105) (lf 3457383) (lf 102815948431523)) (node (lf 93696104730988573316399126) (lf 68726792233005) (lf 12886147136) (lf 93696104730988573316399126))) (node (node (lf 1237015) (lf 1613893) (lf 208915598770268) (lf 15301640259)) (node (lf 6644080675) (lf 1777753) (lf 3227943) (lf 138555109113976)) (node (lf 4228259887) (lf 7315693605) (lf 3449251) (lf 4228259887)) (node (lf 136902151184537) (lf 1957999) (lf 102265856147496) (lf 136902151184537)))) (node (node (node (lf 1597603) (lf 69823216705583) (lf 1085498367919390896) (lf 13087719478)) (node (lf 3959676955) (lf 6241787981) (lf 141304358904033) (lf 1736911)) (node (lf 1368103) (lf 14967087323) (lf 3375425) (lf 1368103)) (node (lf 62126769446929) (lf 6912811049) (lf 11275395112) (lf 62126769446929))) (node (node (lf 3020038157) (lf 140200551833775) (lf 1876181) (lf 14228602938)) (node (lf 6375596059) (lf 1695943) (lf 3219847) (lf 15436775526)) (node (lf 97318121824393) (lf 69825498701911) (lf 3490135) (lf 97318121824393)) (node (lf 132503030800529) (lf 130857723322538) (lf 15033491552) (lf 132503030800529))) (node (node (lf 3288604689) (lf 141300197695649) (lf 8389615723) (lf 138551351017536)) (node (lf 6509830161) (lf 52232775720983) (lf 3260687) (lf 138553498501216)) (node (lf 1417261) (lf 12986944728738332016672) (lf 3244399) (lf 1417261)) (node (lf 104465954168982) (lf 132507057873069) (lf 1245263) (lf 104465954168982))) (node (node (lf 100615582834835) (lf 1026932878448541828) (lf 14093884496544902529086) (lf 16643981379)) (node (lf 93469629776035) (lf 66526963769417) (lf 3522861) (lf 93469629776035)) (node (lf 7449600047) (lf 7449927719) (lf 3219847) (lf 7449600047)) (node (lf 11585104749883086422042) (lf 110620845065368920025317422) (lf 13892911144) (lf 11585104749883086422042)))) (node (node (node (lf 882795696314450053) (lf 106115691405471) (lf 1007735) (lf 117659958689846)) (node (lf 119859250970779) (lf 14027432133) (lf 141304224686305) (lf 15301640271)) (node (lf 88859811084653856798556166) (lf 6510321755) (lf 3547567) (lf 88859811084653856798556166)) (node (lf 132503030849709) (lf 8121000009) (lf 12886007872) (lf 132503030849709))) (node (node (lf 112161729912964) (lf 9371806279240076607646) (lf 8121147447) (lf 136351925076026)) (node (lf 10805829787) (lf 53331750395977) (lf 3293443) (lf 17047388286)) (node (lf 828755251310133384) (lf 140202833862875) (lf 3293535) (lf 828755251310133384)) (node (lf 417827) (lf 68726792478765) (lf 16107044871) (lf 417827))) (node (node (lf 10805715081) (lf 9445602264933327044768) (lf 8523833435) (lf 1695811)) (node (lf 123705863954585) (lf 103367511432038939215052822) (lf 3227927) (lf 136354743648356)) (node (lf 130304007577771) (lf 9445746397716005191888) (lf 3482023) (lf 130304007577771)) (node (lf 106115288719529) (lf 132507057823949) (lf 15033630816) (lf 106115288719529))) (node (node (lf 118209782145171) (lf 5436416071) (lf 141304358887615) (lf 647240)) (node (lf 6778298403) (lf 136904298930391) (lf 3424565) (lf 6778298403)) (node (lf 12819226791) (lf 15973802150) (lf 3441021) (lf 12819226791)) (node (lf 1564735) (lf 132507192058031) (lf 125355600674856) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 35738356211743) (lf 1974385) (lf 139649252048936)) (node (lf 119307817394313) (lf 1794253) (lf 1153061708313116862) (lf 15301640264)) (node (lf 125905424130211) (lf 136904298930329) (lf 3424567) (lf 125905424130211)) (node (lf 35737416622121) (lf 8121016421) (lf 3383707) (lf 35737416622121))) (node (node (lf 1122439) (lf 140200686117039) (lf 811059) (lf 136351656640566)) (node (lf 761889) (lf 15906480269) (lf 141303419248833) (lf 16644694136)) (node (lf 127005875298467) (lf 8389369933) (lf 3342667) (lf 127005875298467)) (node (lf 97318390276241) (lf 7583899689) (lf 1695751) (lf 97318390276241))) (node (node (lf 1302663) (lf 1441187619047604256) (lf 7986798647) (lf 14228652096)) (node (lf 12819095703) (lf 132505178579089) (lf 3514795) (lf 136353804124246)) (node (lf 58827831877675) (lf 8265145767599913156766) (lf 3490145) (lf 58827831877675)) (node (lf 11437512784544503578662) (lf 68726792429645) (lf 17046683655) (lf 11437512784544503578662))) (node (node (lf 14027202705) (lf 811075) (lf 208915598884972) (lf 14362894422)) (node (lf 123708011454609) (lf 122060287959190) (lf 3490077) (lf 139653412798566)) (node (lf 1433647) (lf 7181475939) (lf 3375481) (lf 1433647)) (node (lf 136901614297241) (lf 139104127590605) (lf 16912679036) (lf 136901614297241)))) (node (node (node (lf 1335431) (lf 34638576148527) (lf 7584194609) (lf 125355869110316)) (node (lf 7969822190145161576584) (lf 1794243) (lf 141304358969585) (lf 16912449608)) (node (lf 1026915284316102818) (lf 6241869851) (lf 3440955) (lf 1026915284316102818)) (node (lf 62126769446957) (lf 7584145481) (lf 3506559) (lf 62126769446957))) (node (node (lf 92918464454789) (lf 140200551866551) (lf 2040021) (lf 13087752250)) (node (lf 2214846487) (lf 778319) (lf 9482770506746634698944) (lf 14363033686)) (node (lf 26940786663461) (lf 1826911) (lf 3277139) (lf 26940786663461)) (node (lf 132503030833297) (lf 7315742763) (lf 14362001415) (lf 132503030833297))) (node (node (lf 927837191354318982) (lf 141300197744817) (lf 206716307161176) (lf 126456722931776)) (node (lf 4362346527) (lf 1522266157846519874) (lf 3162383) (lf 126458870415456)) (node (lf 129205167038635) (lf 12986944728738600517712) (lf 3244397) (lf 129205167038635)) (node (lf 105015642742935) (lf 110016382146554406048989228) (lf 1245251) (lf 105015642742935))) (node (node (lf 47832447049751) (lf 55530505183301) (lf 141304224653501) (lf 15302418532)) (node (lf 2886000675) (lf 53332287348809) (lf 3309863) (lf 139654620758136)) (node (lf 7449485359) (lf 13134568224772871192612) (lf 3506553) (lf 7449485359)) (node (lf 136901614182553) (lf 69826572574823) (lf 105564391079976) (lf 136901614182553)))) (node (node (node (lf 873787397950718084) (lf 69823216705567) (lf 9445818464107209818288) (lf 12214403126)) (node (lf 6107389979) (lf 5436448781) (lf 141304358904001) (lf 14362992726)) (node (lf 30239724216359) (lf 14967070875) (lf 3408193) (lf 30239724216359)) (node (lf 91882494582086001678942224) (lf 8121098341) (lf 12214255623) (lf 91882494582086001678942224))) (node (node (lf 5167751181) (lf 140200551833759) (lf 8523817079) (lf 117660227125306)) (node (lf 6375596055) (lf 1827023) (lf 3227907) (lf 16107864176)) (node (lf 101716168335497) (lf 69825498701855) (lf 3539287) (lf 101716168335497)) (node (lf 132504104607889) (lf 1941613) (lf 15301640199) (lf 132504104607889))) (node (node (lf 5436219409) (lf 7121298999747529801888) (lf 8389615707) (lf 139650862661696)) (node (lf 6510092321) (lf 52232641470487) (lf 3293455) (lf 139653010145376)) (node (lf 59926672416811) (lf 12986944727638820388896) (lf 3285391) (lf 59926672416811)) (node (lf 101167352037526) (lf 139104127639781) (lf 1695896) (lf 101167352037526))) (node (node (lf 100615985504407) (lf 56630687899719) (lf 14093884496544902398014) (lf 16644595832)) (node (lf 1351717) (lf 123709622509781) (lf 3178801) (lf 1351717)) (node (lf 12819243183) (lf 61029808365607) (lf 3375485) (lf 12819243183)) (node (lf 104466222637226) (lf 132507192090855) (lf 14228455464) (lf 104466222637226)))) (node (node (node (lf 1105927) (lf 140200686117051) (lf 974899) (lf 123157516910646)) (node (lf 270363) (lf 14832771277) (lf 141304224686273) (lf 15302516836)) (node (lf 100616656707747) (lf 8389369947) (lf 3195211) (lf 100616656707747)) (node (lf 106114751783081) (lf 8120999977) (lf 1597447) (lf 106114751783081))) (node (node (lf 9961593105864873607174) (lf 1581121) (lf 8523800679) (lf 138550948364346)) (node (lf 10805829783) (lf 62128917192777) (lf 3326211) (lf 123159664394326)) (node (lf 828759099802173576) (lf 140202833862871) (lf 3318163) (lf 828759099802173576)) (node (lf 3959873587) (lf 68727060930661) (lf 16107233392) (lf 3959873587))) (node (node (lf 11879456905) (lf 9445602263833815416992) (lf 8523833403) (lf 1695939)) (node (lf 123708011454623) (lf 119311441649815) (lf 3277079) (lf 138553766936676)) (node (lf 130304812884133) (lf 8302034753247350751392) (lf 3359091) (lf 130304812884133)) (node (lf 106115288719513) (lf 132507057823917) (lf 15302066276) (lf 106115288719513))) (node (node (lf 7896026205551422750854) (lf 5436416069) (lf 141304358756543) (lf 1695816)) (node (lf 3020234789) (lf 123709622509721) (lf 3506485) (lf 3020234789)) (node (lf 16040452263) (lf 130857387475110) (lf 3473789) (lf 16040452263)) (node (lf 35738356244535) (lf 140203907735727) (lf 126455112319016) (lf 35738356244535))))) (node (node (node (node (lf 1335429) (lf 69823350956087) (lf 7584211053) (lf 11543314476)) (node (lf 828750302635278472) (lf 1925325) (lf 140203706269886) (lf 15435874376)) (node (lf 95119098552453) (lf 1117015867454570708) (lf 3522871) (lf 95119098552453)) (node (lf 62126769446959) (lf 6913040457) (lf 3408255) (lf 62126769446959))) (node (node (lf 1237127) (lf 140200686117023) (lf 13651140118577370775602) (lf 138550679928886)) (node (lf 1279072873855795212) (lf 1695823) (lf 9482770506747171700960) (lf 16913129596)) (node (lf 127005875364007) (lf 123709890978005) (lf 3457357) (lf 127005875364007)) (node (lf 132503030833321) (lf 8120770601) (lf 1695879) (lf 132503030833321))) (node (node (lf 1433735) (lf 175926222913568) (lf 7986667575) (lf 117660629778496)) (node (lf 14966579351) (lf 132506252353681) (lf 3547567) (lf 138552827412566)) (node (lf 10994736874783114616866) (lf 9371954918371161129118) (lf 3514795) (lf 10994736874783114616866)) (node (lf 11437512784544503578646) (lf 68726792429613) (lf 11275534376) (lf 11437512784544503578646))) (node (node (lf 7674638256168252833928) (lf 1614019) (lf 208915598884956) (lf 15033172035)) (node (lf 2617548835) (lf 118761685827734) (lf 3522845) (lf 136355548954736)) (node (lf 3288719403) (lf 6778806307) (lf 3408249) (lf 3288719403)) (node (lf 106115288604825) (lf 139104127393965) (lf 17046896766) (lf 106115288604825)))) (node (node (node (lf 1335443) (lf 34638576148511) (lf 1153054011731837136) (lf 136350985551916)) (node (lf 972878685320454280) (lf 1925339) (lf 141304358969569) (lf 17046683720)) (node (lf 1026915284114751620) (lf 6376087635) (lf 3522875) (lf 1026915284114751620)) (node (lf 35737416572945) (lf 8121016393) (lf 3539327) (lf 35737416572945))) (node (node (lf 92919001325701) (lf 140200551866543) (lf 2072805) (lf 12482838586)) (node (lf 4228128799) (lf 909391) (lf 9482761497348356702400) (lf 15034122336)) (node (lf 3288670247) (lf 53332690034775) (lf 3359063) (lf 3288670247)) (node (lf 106114751733905) (lf 7449960491) (lf 14362402902) (lf 106114751733905))) (node (node (lf 1187857) (lf 141300197744801) (lf 140754200232120) (lf 131954281152576)) (node (lf 53330676293663) (lf 120960776315076) (lf 3211535) (lf 131956428636256)) (node (lf 1053937981860438178) (lf 12986944728738600517664) (lf 3309933) (lf 1053937981860438178)) (node (lf 855785096552431766) (lf 132507057873125) (lf 1597592) (lf 855785096552431766))) (node (node (lf 1252030385236402182) (lf 1026937276964839618) (lf 2089087) (lf 16107044931)) (node (lf 11208532131) (lf 66526963769431) (lf 3326247) (lf 139654889193596)) (node (lf 7449468971) (lf 129757741613220) (lf 3539321) (lf 7449468971)) (node (lf 11585104751532957909034) (lf 69826438324327) (lf 13087604776) (lf 11585104751532957909034)))) (node (node (node (lf 11074084997) (lf 106115691405495) (lf 1153054011731607728) (lf 13893025846)) (node (lf 1270064576834289691) (lf 7315628109) (lf 141304358772929) (lf 15033172047)) (node (lf 56628540153895) (lf 1810525) (lf 3440961) (lf 56628540153895)) (node (lf 97318524526761) (lf 7584129097) (lf 12214919222) (lf 97318524526761))) (node (node (lf 1207006484530069517) (lf 7084410014100092207262) (lf 8121147495) (lf 125356808634426)) (node (lf 6375858207) (lf 1958095) (lf 3252619) (lf 16644735096)) (node (lf 6789194545579406164104) (lf 105784551419033653416149022) (lf 3211615) (lf 6789194545579406164104)) (node (lf 450611) (lf 68727060930667) (lf 15301927012) (lf 450611))) (node (node (lf 9731940489) (lf 9445602264933595545776) (lf 8389615675) (lf 589891)) (node (lf 53330676293649) (lf 103367511432038939215151174) (lf 3326223) (lf 126459138850916)) (node (lf 26941055082509) (lf 123710025212113) (lf 3309935) (lf 26941055082509)) (node (lf 855785096552431766) (lf 139104127639725) (lf 1736856) (lf 855785096552431766))) (node (node (lf 118208171548823) (lf 963883583311200390) (lf 14093884496544365527102) (lf 16913031292)) (node (lf 2751766563) (lf 136903762043093) (lf 3375413) (lf 2751766563)) (node (lf 16040468655) (lf 108203214782563297027211302) (lf 3391869) (lf 16040468655)) (node (lf 106115557187757) (lf 140203907735787) (lf 117659019165736) (lf 106115557187757)))) (node (node (node (lf 188423) (lf 106115691372719) (lf 1007699) (lf 125356540198966)) (node (lf 6241394715) (lf 15906513101) (lf 141303956250849) (lf 15436734566)) (node (lf 100617059377319) (lf 68725987057741) (lf 3244363) (lf 100617059377319)) (node (lf 132503030849705) (lf 6778593321) (lf 1105987) (lf 132503030849705))) (node (node (lf 1187975) (lf 35738356162593) (lf 8523800663) (lf 13087801408)) (node (lf 12819112095) (lf 53331750363153) (lf 3350935) (lf 125358687682646)) (node (lf 828759099802157192) (lf 140202833862815) (lf 3375457) (lf 828759099802157192)) (node (lf 20669939748) (lf 62129722662957) (lf 16643981319) (lf 20669939748))) (node (node (lf 14026940553) (lf 1597507) (lf 8255135803) (lf 1736771)) (node (lf 106113677861009) (lf 122609976533143) (lf 3326231) (lf 139653278580836)) (node (lf 6936768500368374268044) (lf 9445746397716005191840) (lf 3424627) (lf 6936768500368374268044)) (node (lf 136902151184567) (lf 139104396091597) (lf 15436284006) (lf 136902151184567))) (node (node (lf 88520954929289) (lf 5973286981) (lf 140754603065566) (lf 1736776)) (node (lf 6778331173) (lf 136903762043033) (lf 3522869) (lf 6778331173)) (node (lf 16040583343) (lf 15503769766) (lf 3506557) (lf 16040583343)) (node (lf 35738356244511) (lf 140203773485287) (lf 131952670539816) (lf 35738356244511))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ee2cd853a8a6716ac330452d8b5e14ca295c5b70a59149e2c9852a8a23168c293401d803a1442134c02b04d1097e2cf825e8a4700a43924277856609da13cc2b304f10a462d385228027004c148400980120a42008c0110521005633880148abf19a400a455b8cee00522a5c5cf0029151e33a80148a7b184c00a453b8c7e0052299c665002914b633680148a5717bc00a45278cb20052291c65d002914462ce8014851b0a3400a426984d2005212fc25f002913be28884ee89c7144427142818a7a0a0201ec53d0079000629e80008a3714f429d44498ac61122166c563059913ae2b184ea89b7158c26d44e58ae61392266c571099902e628d80b889e7146c27944278ad6109a285c5790a1513a62a385328533156c14c44d58ab6152a224c5610891109e2af8426859b14ac16644d18a5a0b3214cc52705310a062918280817313a405c403d89aa00f2266c4cd007912ee268803c800312ec000475d83c21d72088c44102211476157851c8e5f079c3974775837a1dd2273c1db09cd1bd61cd86f480df007c037411b8042046a166c26305990b0615482c087e70abc1f94339855a0ce219bc2ad066d09c6116848684cf099c13842c985620b2203ec02700f91c960bc8724825300a40944347856a0d1a137c26704dd09ce1338272868b0ad41a2427784d209da201c2b7080509e613482788fa7125c19e835e89a7134c01e402d805a04da3e8c32d090d143e28d850e8b0b07c427b85098b0a14223a7c0610e9d1f3e22884350e0e118a2aec07b03a515462c2855c833706b40cd804c8a3b0a041f9851d0ae615423e6c5830ac91f2e018808e85c701e417147c98b8e03fc2ee47c7822604f23e2c3dd06dd1556228846689a71554269479f886a1e7a3e1c3e308291f060f3825c8e2b1c54226436f82120dba3aec1d303a201d43ae447988a211e23dfc1fb07d611ca3dec221043e01323ddc10101fa17ea2fec7bb074e0e3c2fe47bb8be20e443434543835e150a11ac233046a01323dcc03100cd1ece15b82b1082d13ee21d844c89f31ecc39584f909f615e42b585670af6113420d84668f6f114421a87b58e0e119a23cc4fb08f2119a3d9c41d0e0e1dca3d8c06b065a0b923d7c12107f60dea197c2cb065e0b5a3d6c45108e91eae21686448f53048c1bd847b03a11e9e1fc83788e97076c3a5474d885a1aea256c44f085212b2388c499089d15a619184668a4b149414041d98e22090a0e4c1b7039104d60e9813503b105ee0ea81d302f61d32261c4c30ad106660d4819900991e961de8464899f133c01e47138a2e141438947a3824607423d0c07b03a91e7e21d86288a3f147c140479d80f20b9a3cdc07903a51e660fd81d08f2f01e43cac1e103a51e4e0d8841880ff01fc09b4521823a074225cc281097214820a8c17901e20542398c0db0e611e4603c81d48e27111408b81c48a5f007c01081c8822306dc389410d8b0a14ba003c10d000e04423c7c0df035e079c12d478d886a11323c5c3f506f11e2603a804c8f0f032c1214785840e0902399c7330a111e0e2808574833f067c026478182460dfa3bfc3f90efb048c1bd41a1836a0684026477b88a211923bcc71b08c911e62b5857a88ef11e420d84768eef11740f7417d81fe1b6a0bbc17d02ee04f23bac4410422071a3b9c42108cd1dc60bd813c89cb147414044c5898a13923b7c43b096f12dc22644df845e08c402644bf820604da10dc4df050212fc29242198432086a3b6c33308e91dae11681d28ed3047c11481ce8ecf0bbc22647658b0615d23b1c225044e01323b0c13d01de04fa3afc21703a51d7608f804c8eb7042409f4759846a074a3abc12302751d561fc8480896f12dc123475388a20f1c23242a588ae119a0b0c11d03a9057e0af8161054a00e210dc21b00991d2e08f874a8ea304740e7474f82ea1d3605f804c8e97087c0e744e7833a047c09e44c7898e139a2a1c19d0099130e1aa84c30a851d2637c85148cc3198400a474783da079c328462d8b561a4c02645498ad615222ccc62d0b3200523a2c64b01c61b2a3a1c1b108211d0635786bb091e1ada39fc1b1082d1cf62c1853e8e77084423a4739807a0a0426785730a391cde38b82468e27081c38982408a8b151c2a24577869e15062bb85790a81141e26385068b0716142c147358ad615a2282c56b0a0914c62b5853089ff131c27f47338b0a15d2398c0e100991c1611187048abb1574213472f8362036412d44d7807a12fc26b472d86460d3a391c7230be11cae07e81be8e5304040df472780621742392c0f102511c8e0f385d08e0b079c11381b1009a00c43824721836600c409e471f836e071238ec0ff037d1c6e381857a8e33090c38bc515099315e42bb44c18aca159c2b484c90982130c28485770a2e07c4233809f813e090a38ac5010ac91c4e0e287118a2614062c285008e1f090c25bc5690ad6145a25ac001096e12d2386c1b9037d1c2e0db81be8a33131c28c470981aa090a383c5770982159c2264705827a04fc07781288e07130c27d47018502149425ec001097e12f237fc45708c91bf62bb85790acd1bee2b386f98af213e237bc03d032a13342b884f4896700f426784b1896612c400046f5870a0e7434381230be11bce091813c8de31ab417786ae8d7b1bc435e82f10d051bc617782f30d01) (q (ReplayFast.packedGroup 6 0x56c00a82a901e20d2c25c869e86970e1421486a482b70a2c141815b06960fa421588489097078c09c47178f0a1c5c3bd48498d4a21161c7867c8697056c35083dd0d3a0766349842d1089056e35386a10d3e212c34e828b05060fa40ad884909721ecc08984a1093e123432186990d56213c09186170882081c38f834b03b1213e2f9884d873e19f2424c6a10d3e212c34e88490d49212e14583dd01e212e2424c39b0cf9211e3bd86aa908b0e143524843903e20a402647b18f6211d2420c1e50f2120fe36d86e7077a1baa41ec4510b4d20e641c883b87320e9434248398db20e7c344483785fe20123a4c2410e921c1241ac6ed0da2124c373429f8422165a137c417053e10420b9c47502e611c200dc1eb060a113a003c00704de006a419c3190e7103de07b84b48aaf0f6c1e78556906307740e9482f867a0bf41af4671888219c2410c42d0d71173e08985ce901f0f8c1e985568f8705341e983f5076517be18281ed0f990ab62f782ac8b23002c2c844b985660adc1be42ad855a12e233bc1930f85030640580c0816f02c405b4631887e20822c8c1e10b2105ee40d817a87cb10e43b3402d834a00b21ebc495101d09de0f18276802b0f5c00a43d587aa0f922ccc6310b31166e352859a84f300ac13c463b8cee18ea416c1eb089d07660ec871e90571c6c2354107842e0742016c107005920a608f822903a101ee03d82e8904f0afc06b8354904b0afc1a948238ff61f62410c3330b4e107c16b481f83aa03140e842dd85ba1e0240ec45108e11d662088417053e018c16440c7809a08d43ac80c70905206e013802903a9206609c80170279205e083813e902b10f410483f108e5204e085813e85bb048c16e45ab842216aa408c025005204f2407c22507fa1202406c64509421ad2405c2b7056a11fa060c04d0ec6096c060848281d3035c11f81ef01d2059c2594809885a17d213bc1230f020754015880700f209da02ec13900ba04ea16ec02b03aa0b7413b4807885a175a402c02b04ed200e199880181aa15de22883230aed1ffe085810504d20dfa17bc2ff05ee175a37cc6f9099206fc21084688b0b16140df47fd8d4a0f7c1e8859a8ff7114c1dc84648ff30c6c198834e8ab70d942ad47f783ce06bc0ce87bd009a075e03a81d68feb01e417c82e68fb70c743ed47f382020f1c0df842108c91fc6200822509011d5e0f087568fdf05e425940bd83c2048c09e808f011602f40cf416b8cee1fbc31d40b782d60d541a78055016e12ea275c4eb09751fbe1cd862e8eab12243aa44b181f612c23f6c1bf0fd703ec25a47e987ea0dea3f3c33d092611fa3f0c56709921f942b785190fce159c264873508ce11ac22983cb0fc11f9e18c831f0fa9164e1fc847f0192120227ac1a708210656101820509ae133427a859306320c7c3e18525032a1f9622983bb08c9164e26684f508ce11ac22984550b261ce41e581948fc7064c2c9c3c10b251cf613a82da8ceb11d439e834e822f045c103844108a206dc38f8675025a140c2c0858f0df2119423384730f5a1c14395829707de0c24140412d836e146427f8507025a09023f0c5170af61f6c3ea47df88a215a23eec3190fb7115423347d988ce119414b83190a3d04b60e2812d037d0d2e22885030a0a13242c4846706961eb23ebc1fb019609523eac241048e05e410180d70e711f3624f844e8f130fac33043b7876e1e223e1c1870b261ce43c4c45308c915de2bb84668ecb1d943bd476d86461506231854106991cde26d806e88fb074c23e82e48e4b1dec103871888b7116422d87388e3b116c238471381aa0d42382c1b70e3919de21686328ceb064410387130f09109e213857a82f308140a7c0cf048503c60bc80f1029d067e0d9819e8ce306dc10381c68cdb0c9c19d835e8cd307743de81d103a6049c3c441ad835a0b143e146658e6e11aa330c43f066611c232ec3bd01fe1966232863f8e3606fa309c1df03a5083e38d82a4841b083c10684ba83ff1f3423a40ab83fe090c05581f082db05b428e456387ee11fa2adc51f06ce12d20c2c185041209022a7c21108e50a061e682810a9d03ae07585508aaf1a9c00980090022156a1f3c6930ac50aa61f282a8802b0f841f3801487cb0f641f280158d42004c004801100290aa636c869d07be004c004855681630aa41568352815f02bc0588474855f0abc15684708bdf098c13285508b8717cc2e145cf87d60dea2e1c0090026004429343ed87da10f423845bd8e9206fa2b1c0090ac513c632184f08b6f082410584ba8b5f117410085a68a7b185c0098009002214f22d5c45d0b4f10fc3b6459f887a0fb423941c380d6070a2ccc0090b31166e004859a8aaf004429544f180260044004853a828f145437c872a807b00f42ab83f280030ebc00084f1028d16760c482408b33004c00885988ac7004c2b1459b802600442a34597888207122c9c187076e1ce20a5c3ff076503ce0a58103023a03ca2c8c0730132021c3b48031009915e60d181e704a9134626886988ae719f4179869889a30bbc34a41bb837612d225cc3310666149425c84d1097a0d9c2a8409980e20264034457188d6119418e832508a6147a2b5c1b7038d158e00885328ac3089438240158b7a00522afc5b30abd156e2e1855a8a9716442a545478b82151a29ec5970a79) (ReplayFast.packedGroup 6 0x1bb422086248f071aec22086188ef31d34220842d0c311d8e38d84de8cd3064433446958bce11042e442e78d2a0b9c37685e3087a10fc0f086e10d8a048c3c8475d83c2048c0ea4573805e022a173c573100e0bfc03c82e71082048c13c45738ae61d3e40287808d2b1a5430086c30d2a1cc20b6c3ab02d91cd621886b68e6310cc35b4725874a1a2a361c6230db51aae17c86b68d4f10b435845d98bce10fc2ec46a585fe113a350c5dd05ba178234fc42d0cfb19f435d469d85fe1a6603c827905cd1a562168693885617d4358839f0cfd19f621f86ac8ae715cc21e843f0d8119a606a834a838707ec0e1465d8e520f1c3bc4443888610dc21c86c088871b1422186e08cb7196c36c839b0d11196e1d083950d09190e1d3839d0d09188e1cf868a8c370e9c346461780261442304c3a707461a222f9c235090612041a183fd0099175620d87a48b7b20143d345a58d5a111c30c4599804e00a40e745738ae61b922c8c1fb0fa115ce22186c88ad31acc22186ac8a87186422286b289f313e42a145618c2a111c34044f9888a13e22a1c621088e1b0227dc623088e1b0a27cc4430c35137e20d8568802b005442144d1802a150a25ec0150fed031e00a80c6817b005405e44b9802a19a20cfc015033d002600a80088023005400844b3802a16420ccc0150331004e00a8012895700543de449f802a1d3a11ac0150469127600a84de893700543b14499802a1d720cdc015033505ee00a817a834300540d04479802a1cc210cc015043111b600a8560809b0054026439180be019409e435d88f206fa129c253049e074a1a5c41d0b7a091a16ec41b083a1972149c34f05260d4a15bc6b7056b10c437542b38402090a158c06b03a90a9e0f182dd089d0a260fe82408093035c0c98246802b0054024428381aa091a00ac015071a19f211cc3190fc5076607384b281ef03dc08cc1bb037d04461e080f1864a11aa024c8550d3d00563508049056e0ac400a80f10c86128420740f181e21a7402480150d420ac415b81110826103c0c081a70932123430486a70d560f1c38b861704720762088c5f30cfa03c41cf869c81e310ac024c5d501e20adc15880150d42103c20986a500921294249811102320c043494239824612e208cc6a70d560464321818105620ad43db84b7062e032c1ae41118d2619f417882890d29012607886a7056e0ac400a86a108261a9434c80490c2e044411c8643036217cc2b98609064613e211cc60908761a640c0865b0b4a0a9c3f0823882231a8400a82b1056e104c20780f10092185c0c086a50356069c32184ab0be604440db843b048204b4289856f0a02113414184d082230ad415b8852809701cc0ea40498d4a012c024811080970acc15b84370095044635286a702221a64174c44d0ace13242b440f18d4a1a8415b82b1002a103c24e849b082603c434c8643030203542b984b6853f015439c4119886a046424986aa852313243ef428b837a0a7a144c2b3056a0be4170428385660ad40e3806b05d107d619187b682b70ccc2d387d7069d01261598048823310d440586aa81e310d40ad40498d261fd4268401580921a94078801482071c1c3bd40f185660adc1c8804b86f21a7a024c04908561a72024c84d002b0ed435082890be601241ee8015101e069c34e804b0d4a1ecc24684a10d56190c078877b0aea140408985970c2e048c0ec40f1834e1ecc24686ab0942190c3bd85750b06127c34c84b90d3e040c078861682070acc15a81e310962064081829100f620f2078c4510ef615d42c188150b021464280865b0b4a0a9c38b85970e4a05e408c80530965012e350804907ba1a7407884b900950446144828b056a0a0c15b845708a2166413886aa81e31a8402485f301e2069c3d940f18d4217cc02483dd0d3a0a2400a880f076a03c408881f50c2d044608984fb094a124c32186ab0b2e1e0c3bd40f18ace1324350804907ba1a741448015101e0ed44238567099215bc27f865b0b4a0a9c249869908ca11ac3fd842108aa0c7c0df852501f612f2024c5f3076a1a8432d85a5054e0a2414582b505060adc304834b0226214435281110e6a190c02486a708da03c42b2856f0ace140428c84c90ef611943f2846b0d56115c22a84930b321a64138831f0c2e1f5438f818b032911b61598435086e1aac3d3869e81e3044c27d84930d561dec2ba85010b2e215a024c6a10696214435281110e6a03c4144828b0552122424d846d0d56012421a82398ae61132024c5650a021aac21a8113009207d6091804b870a1a7a024c6ab0c860a24025804905160a0c30b8239040e07140de81f50b311cfe0c587388e6b1254355849d0d4e12941da877b0af61cd427dc573108a13ec34f81230c2d044635082b1056e044439f864282231a841a588510d4a0ed4144828b02221a7415485570f66060415988590d561e9c42748598e2e215e30b8123109d0446145828306d20fa4088815b82b61aaa088c113070a1a7c09187b30c2e0604088485190a210a435341d983b21a7a42ac2b3056e0de2428c28b0506118421583e88b2f06dc103859686970d2c428483d8d2a07440fd883c90a707ec243485185160a0c1f4885108561a92428c4b9109f211434f484989ca060c0c584ce869712e434f828905160764154415b8912202a078c2890516))) (q (q (ReplayFast.packedGroup 6 0x12400385e300b2110c370843d088a1bb4312822303ba1e6a02cc0c7000e178c2e0804900b21bb407f87f1003503fe00385e3051a1aac07f828d050a001c02c86ed018e178c2e08049024a1b9c1fc8239044a1a2c0f1852b0c01078e00381e284730a9c12d4125800e049437580590dda03fc146828504a61ada07fc28d000e016437680c70bc6012414e822704721b9c35580fe847317040d0823881ff0a1400385e3011e001c2e0804900b21bb414e849b0bc600c407f8600853b0a34142800700b21bb406385c10092096c14e86e707f20a9e0d0834309090a7614680070bc61aac063800700b21bb41468049024a1bac142825b0bc6170420d841d011201dc0cc84d10c1e18041e1872b0e0615ec234831706461f4c368428d800e01242e085e30d8a111c3128285018e0164376822304b60a342ed8600851b048c25e423987f203ec208826f04710a16003868b0092178c35b823d0e8e180421981e3873e1b6a02cc00700b2178a092c0070e69016621f86c50d56012400385e3088218940ee843f0d8a01e404481dd0b82037c255812500b1031e0038049018e1b8421e86ed0bc6111431281dd0886088c3cd4127824612f409e40c78092031c24a812703c5094e00380490bc61b6c16e860105f21704044852b08020894090838105be121a0f1c00702971b6c0f186e6824f001c398412581be0364040804d024e073a07fc0070e49031e00385e30dda10fc36286ab000e01242f186ed088218940ee843f0d8a01e414e805983ba17040e781270112006e06f80d90099001e024814b100e001c216801b05fe15a200dc82d100d001e40381eb0d4a201c07f842d085616940f5844f106e0dfc01487f1003610b411182a7018e049424186130082037c0398083068a096c142828d0332016400340ff8d3e10b407f82ff0bad03fe07f844e82970124248814b05ee1764181867c829701240a5849101fe10b42eb878300f2094c044429d849e02220efc0790ebd052e248869e81ff07ac0ef86948093052c07f85e30c4a111c36286ab0091070e0f186da809303fc17385e30296189422286e1088e1b140e180490da20cf42e084af07fe100423c8361105e0a742cd866d0d6d12be07f82e70296189422386c503860124368833d08fd01260e180ff0296189422286e105ce106c20e85cd0dd6012437385930e621b6c2b080ff0db612bc173814b0c4a111437083f9038617040cd8410895f0b9c07f814b0c4a111c36281c3088a1b841fc80fb083610741da84650b0213fc39483978c1e0f8c1e9859a86830f6c11cc3cf0b3503ee1a0847e809303fc32885cd0dd6052c31285bf0ce61a8c11c84f90db6175407d85810a32012427d87ee838703fc0a58625088e1b142f186ab01fe13e436d82e708de070c41a81e3872e1a2a0e1c0ff09f21b6c0f1814b0c4a111437082e7083610741a485cd0dd612bc1fc837b0ac2189422286e102260fe432881a70386104c15c80d509be0c8c2c0857f0a321514121859106a1070e22286e107f2111c362841b083a0ed41f183d308ca166c2ba83410a020b940e184868b9b03fc39a45618cba183a247c10b020a151a0f1c0ff02961894173846f0c02078c37584f90db60b74247870489f303fc39841e381fe1a2c30082e70912174a07fc0ff02960b9c0f184f9100e150e0f686a489f31234215842d09f114ae044808f00ee00c402644fb8406061c12044f98d6a103e35883c1872e19fa0f1c42d0b4903fe0a580ff085a150a07fc2e7029620240f1842b01fe20e41fc842d0fce1aba07fc4290856107441084df0b0213fc0df80ff0d4d0d2e21686b48473106c20e81bf06961c0c28b857b02f2119411c8466874b002400880130a550d2e20d841d037e0d2c38180cf01ae145c2bd824108ca119c1db8203078220ca0f1c1e309f2158440287a7074a13ea0f1c5e9088e17da0a5c2e703c6052c2f1840f03c201e42f985cd058917ce2f186ab081d1736018808a897f00c4070808e881f110c091840e8917067c379447d83c20752207c44908850b160f085cc805b00b40d284bf0a8d052e0f186690296178c35b817d84f21fd20a5c1e30bc619a403c86010ca20b9c245814b0dd61d8c398817d0d39052e2f180790ec6170420d841d085e05f423e81bf0dce13dc1fc87550be6142423f81fb045a0d0431d87fd03de05040a5859b058a103a032c40f00ca1042245c2e703c61944300873109151d8e368833d05fa0b92334c1e30cd20b9a350c6db0c46180234ec41d0f6519a630084430bb71a2c40287a70ba70e94373448b88de107436d817d09161bac16e81bf091f1d8c41a448b82fa122c24486d10cd21b9a23ec17d0cd10bee092837e83c70b9c17d81e3091e11f4352880688fb123c0f1880705fe01e423e45cd903608d424c448f8e9e1732153c2a703c61ea2224c80506fd0bee17384490ba60bec247842b0b8e177c1c485dc891f0cf4247842b0852176c35082fb85f6123c0f2844e8bb70fe423f45d38ef21732224c4490b9a1a7440345cd885a15a2224c1c105ce11bc1b8877905a2112421584290b9a079417f807908fa113a2e6c41b083a174c2e685db0bca17743e481bf0e36208a3d9c763037d1de617385bd0ef11e9635682ed0cfd03a606780e88ef310b435a867f074a17d2350c5c70d421792173c2e70ef2) (ReplayFast.packedGroup 6 0x157c026841d0a41013e054802384120784037817d00461944329809304f6191c17782b10aea1f7a011c17d0412078403780230dd61144027827b0d8a04941ff404f8dd61a64362833304562002011c20900de086c0be820904161af40a78333009e01ac0114263824609ec224417d84c610c40be86b68523048c3ff8756843709ec09181e101aa086c141c56f0a32106a0bec06f041209ec37886ad066608240f081230f1a05f42b2427b8246078403c879d0f4205842b9826884c710bc21882630d6109d60cf813c804b009404542638d6e0e14359420b80de1a62104c2090416098621686ae8413082c2168645041610b42fa82090852082a10dc6bd0f19082e10586d10bf20e9c341420b8416194410d826108621112130c2f30c81086e322820b841618042df86730d46086c15a87df02f61602115c2ed0d15086e35b820b83fe082c22682f30be1082e0ff856709920a0c3ef860281d315bc27f80e90e19082635c82090b021f7a104c4ff0a321a442d4865f01ed07fe1d3867f030b10cc321417b8a3213fc07bc0f7030a0d0c1218345048d016e03c808b0112016c0bd41258522161a086c60107261a2a037c06f09be01bc376812501631b941c7868e80df01bc18186af00de0c0c322806f01aa02c205cc38d0d6902c618182ff08960bac24d83330aee0a12037c06f024a02a636686d101330e3c341406f80de194409280938c9a0e3c320406f824a0bac05886a30ce616fc37086b705f21a2c24d806f00d609d419982db0a62162405c406f8d6e0be424d833305d601bc40086ea80df1adc17c849b024a1b8434585bf0ce61a8c22182eb038201bc04c863a80df0354199827508ba08042d781b90cea163c2c6858b06420c6c28c850f09d2151426a824503e20b6c16b83810126108c037409981aa0ccc13a85bf0d4607840e087690132163c2c6858b0a3213a42a284d505b60cbc16b838106a60a4c21182b901520914105826281530e3437382750b8216fc33986a303c207040c0806f01520134018810d07d607fa086c2750f8e0dda037c06f09b2137427284d307de05a41bb409983c2026406a838d0dce0ccc13a84770c620fac29a810d0a3214fc122835303020ae40ffc38708260f6436d40b981aa0ccc13a82db0a6a043429f87f907020d3c14980b9041607fa05cc47508ee11641f88739014602e20ffc2090e72116c1f78660829f07d4363404f8382053c02788010dc5013e0f08769009e11342b785190aca078404c822a829f0fb40ff844d0aca15bc2b3810d0b0614642648261056e053c3bd855508a22074037829706320abc1f7821a81630494058806b00f20bac160802380461a1c36080d5089a15942b6810d0a8a0b6c13d8352804711342b2856f0ada04342c185190a8a0984259802305b20b6c20f82cb055611d4238881501aa082c1f784b706a60a4c14f44b38d0203541c0814f0486082427c42c186660b021f6c1ff089a1594086858307da11d4100862f0e7a18d21f6c41f08ba0b6431a42c18d820e3c34040e98372080422e85650ade142428c80e9056502c622181e105d611342b7851901aa090c04cc1fb03a5013e2268565021a09842b685450b06070400584b30132032c02680b1009e0d4c14984af0416082427c802308b6135c2db83ed0a52136c160806f0e7913e614980b10b5a116c26b87f908e20fbc29244af8e1e1132030c061027d08ae0f0822b0f0e021a115c583021a07843b48025005e00c4026822b0ea2144429682750c6107fe370863908ba08040ff844c8887110c257865106061912257c443095e1b4418186ae895f110c25784f905d6158417f83030936200c35c456185d61adc37582f910061b1227cc6ed09bf0c0c35d44af888610a439a449b8d8a0c0c356444583ea194a131c7370b6d098613082630cc60ccc16b4443824a17f2011c01f00460b6a20ec17f06f50bde239847708a20ccc363412585ee048c09281e308910ac63238333024605f6086858307fe107c15882d8824b0bdc0be81250e9d0276159809d03e105f617b841d02f910f6347839b0dbd107609182eb089a15bc28c81e101aa106e3cc824287ff048c3cc85a685ef05f417b85ed074e19021c0c0d310490bde0be82eb05ee1b5434b86670b6217e4226856f0a3213fc0c280f7068612dc1218345831e16da1a1c0cd01a212ea0a7c20b029d0bde0be82f706860bac1a281f50c050d1617581f50c350a0e21885f48313062414142f785ee05f21a1c0490c090bde21882e6854f190c15342e7818e17d215bc6c70b5e18f2074c0e9048105f602c817d0606191418186bb06061abc18182eb056e0b7e40186ac856f0c0c142c4290d7105f636886ed00b21b14199865105d603542bb82b680b30bfc355400780b2001c21b86b3000e10dc21d80590c42177c225817d08850166003843b00b20a1430f84330c310a16003843b00b203fe1cd861480b303fc091828500b201e423e405981fe048c02c42dd8736174202cc00700b20dec2e883f90742178207fc0ff000e17d421982a78bf60a761cd85f0851b15bc28c8708850b001c21c80ff0e9e17da129c3a10be108e62e8839b0bb9078e17c8644824b0be435740ff81fe190c00340ff8866001c063c3a70cfd016600384350bce10e4364879f00f21d743028007086a01261d3868e800f)) (q (ReplayFast.packedGroup 6 0x10441648031027e057421586b107d20e1c3c586b2824b17bc357854307d60b6433e812485b307ac0d8881107ae0fe400d846d04b5049635c86bb024a0bda16bc25704ba006c0bf875885ab009c108828b0eee11cc0738000848f0edc3ed81110e7219dc12342cb82260a7a04cc21101310b0622e854e856f1c6c39442b5878611aa157c2390866175a05ac45100e210d42b2856f0ace160c28c84c90f5a11cc120877b081202d20c8c4f70aea06440df42158bae01c42e8839b08661772059c21503e202cc23a42a98fca11ac18f851e84271f6c1208243019a19da05ec3c70ea616042bd84ff0a9202f40df4027842607bc0b78472804b009c012402381c2006c01141838406060c12042a187b61062149c3bd0d610a4619c8350850b01741498138820b041409c427b82021c2a13bc04d046a10042404263836e06e430841e587aa0aa41e886d8817f02fc11b41bb879611aa00cc2a1003103e625a81bb01f206fa0c8c36b0ef505c606886b082db1ac40688070822f0e5435a40d1873619fa05ec42506d902d63bd8555052e0c240b640a587960eec29240998b06140422e87b10ee9024e103809280e30644218819108660794095803d0dd6114406885e3000e11bc11e802303220c04038863b0402026431280a50a02160c15787750f5a098c035832d05ca1b12052c201022d026601e86db03ca1a2c06886e70bc6001c237823d00460e1c05e4071807a079405a86db0202183c0c8800708de08f42f18023013201c40b886e1007a18943758451000e09ec2898575048602942334171807a04b636d80f3870e1a2a038c30103c203cc41485c108f201c40964099807a178c003846f047a008c0c8830103f6081c04c862481a30644219803d038502d60c88431032210cc13b803d0dd6114400386a30b7e19cc36d82850c4a06dc385835d09ee1c0c18e83250a02160c28b857b053e19c43d6847304861fec0b880b501a21ce2142c03d0db609dc0f2868b0dd6178c003846f047a008c1c380bd0dce20fc148877a84ef0644219803d0d1607ec0f285e3040e18940f087a30dc2086e1c386da825b04b42a341e5832210cc01e86a0832300f435b40bd8dc2170410d8123017a11f4017807900e6201417d8546807b10b401e418f8f0a144c2c18473080e1c5a096c02f011d045e2898575048602942aa403d900e10ac11e846f056a1ac4142800703ca186410386910b5211bc11e8023022e00f42fa85ef031e1ad201ec451040e001c3828191025a13dc2c0858f0a021fec01e82aa822f001c32f869108de08f40118117059617d20f2c1e508561ac20f2c00703ca11bc11e8023058209dc15b42c1800e08f423780230d660b04165c5ef07061ad2160c6b3071217d215bc5f507321f3435a42b5860a001c01142b1871e0e1434242af837a1404284858305161ddc2398171075e0a341f984ef0ab10a360de845d051a0a2a027c183009d05f6003817c8133078404c412783b6049a096c007025901c6005807084c710fc131426584ca156a00ac81b0029077e0ee81de8557001c2b5429f800e1c7a14ac3d90aad064e0c9824781a2091a149c19700990a4622885750b06167c23986e107d61df20eac38d0d15063e22883bd0ef615d42c185810a3211cc2058240830f146427f82410486064c0c381d4822b00440048616807b1c1427b85010b2e0454103874908ea11cc0c780b500790a360f7811b81da046a10dc2fd0e9d01c623c808f011200c4038804c83b30e3c1c986008133166425f849880330064133404f8fca1cfa011c04f00461bb42168098812f025c053403782f221243ea4023809e195401186290daa086c37783230daa076401b42838e520f1c415415782f21f9439f87d4806f1aa433c85c5089a15942b785670ada140428c84ff098e13242a281790e160a94233845502ae080c06a80370edd086e02784310d750766179868e82af0904121871f00a605a40ec40998d76013e0ab804f04361b4c32480230c3a026421686d084c7114410385010b06098c2b582d50f59026604c86cd050613dc2ba870b0ef60dac21986ca8507114413dc2070a02160c2cb85cf08e5098e0db82070a02160c2a8859706ea11ca10dc43102ad0756066811882af1abc027c04f03aa055c10d842d0ca1086e10d864084571ca438d87528437194c104c2f303e90756027842d0046055c10d82070412081c04981d505e61a3210dc6270c4a082e05b81f48413024c37541578862013a08cc4cf097612c408c40b785e6185201bc355016e015408c84d3099a13842658097014e0a540ab8036809f19140118619040e013c04986b8809f10a402741d5840e01ba0c8c191077a1c5a0bec5010b061ec42b5414f86660bbc1a7409381aa0c8c049414787a20f9a027c6450d6e013c10380d5095e02c6179867e815305c40e240938e321552037c28d0899013e01186188093051c2ce4023809e10b4011806f0092078432a86d50dda0354049812304f61b2414183e48127008c05886ec8093013c21680230c0a0124376404f8d76008e01187ab00de0824011826304c2008c037804f085a1a643d2404f804610b410481e1004601bc34c84ad0e220b7c35c40238412078401185b30da2013c091809303aa01cc03a829109161b3c1ca86ca8127048c2d981e1005e00c40ea807300ea) (ReplayFast.packedGroup 6 0x117414681f109da0c4428d8336812b025425e43ad900a0de21c9c1fd037a115c28985150a1213240f787db08ce0e2c1d68297070a0a021aec37f09e905de21187ac828f0374072803e824b1ae4217816c81830f7c0a3408586ba021421c85d6810b128404284290d72113c06086bb08a21f7c2ba85830bae0bfc41b86ad0f120de2042c5d70cfe02141c985f4810b101409281fb094206c43c7872f04b6113c21c803f010a05dc1ebc26f0592105a060c5d7018217d40f58445072619fa060c4a1080a06c40f483d70182175c09281fb0f1d0f9e1f183d307cd0136026819f0c1601242fa447b883211ec20944c1833e105a21cc44b060a113c23e874100e219120d4c1f70352095c072804487e7154c1f9407780ee00fa1d5c29707560a021a3c315068d0d4e21c83530e1912fe25a84a486bb07ac2eb409f86ba027a097c35d025d013e1ae804e85530d74154424786ba091a109c35d042502961ae80a4897b0d74380418786ba061a08cc35d023112ee1ae86f6806f0d7401b415786ba055a07bc35d01ed05ee1ae817a84cb0d7413240e986ba03a225cc35d0fb112ce1ae87d4832b0d740ca420d86ba0832140c35d050112c61ae84e4895f0d7429244ad86ba135a255c35d099d129e1ae851e894b0d7425d44a386ba15c224fc38f0cfd12761618362892f125c33f449982460dea24bc3a10d690fd62fa83a30d690d861b083f4835f06bc393813e89270b0c194835a80c70d7c031835a887f0cf42b1435d86ba19ea146c21105190d0e22b8342804f117401340b388ba02ca03fc1e700fd0d860ee843e85f7079c17d434581be0d12160c44105810d4622083508007076c00140238086008a1a4c349094d0c1e1a4830685930d24164434786920d1a0bac36102e90d7e1af817486b70d6c0ba436386c605d2070c0e102e90396072817481b7036c0ba40dd81ba05d2193c32702e9038e071817485eb0bd40ba42fd85fa05d21acc35902e90b1e163817486af0d5c0ba433f867e05d219dc33b02e90cf619e817485870b0c0ba4329865205d2246c49302e9122e252817486030c040ba4305860a05d223ec4a302e911e624b817486bb1a441ae84330d350d761ae839b0d45111624683ed106e113a1aec42d0d2106660fb8198832f06940cb803e80ff006c08f807f0e950b560dc8457000e0a941ae85750a0214242c182d482eb11140ba426183c211e20bac6cb04c205d4368447980e61daa23bc031027d11d640283ee88e315bc2b384ff09921fca236c2d11009116e00384510f5a11cc3f285550ef60c2414b851c88b31144239444986fe1202222c4330d5d10fe21f80d981b2011a221c37f08fd0bee06f87ca843f00c4046405783ce047429082fb043e08d43b0801b00ae017c3dc43af800e0eba11bc02b0fe905d61cd868280cb120423f841100ca03240cd8175034208da21fc3f504ae087c00d4425846a096a1fac1dd04b209740da8234849b079c12681d706690b2e0fd82ca876f078420e42d980ea00fa0e8c7bf03a106660d482d901b206621a2c1af0f71040e21a81028007000c1a24081800602020d4c00303510e0600183808047000c01142d980060b62142c003050909de001827684eb000c13a401b8006006a1a7c0030a55049e0018126866b000c26842fb800612f2060c00301810a4e00183f4833f000c0cf41998006066211ac00309550866001849e8343000c11a419b80061272057c00309310136001819a808f000c0d040458006086201fc003009900a621686e6804b1d9c19182fa801b0a4c35a400b866a02bc1a740038016000c006854b076e011c022803f004a0c0c316402580520edc0f680248053000c006800b0a4e00a428843b7876e1702211c43500e10cbe3bf832e84ef09dc197441f8f160cba20ec7a3065d106e2de832e824f049c19744098eba0cba201c7c3065d10063ff832e87ff1fa419743fb8eae0cba1fcc593065d0fd625c832e87e31ebc197437186e217f21f7c781065d0fb63d3832e8243048419743d587f60cba1e8c3f5065d048e091832e87770dc4291412986e204a21bec37d065d0dee1bd832e86f30de4197437f87f20cba13cc371080500ae1b88278805300ac014839306fd0ede01580290b460e3c1bfc37f0b710276100845d0aca15bc28c850903720272062c0c5011102f608080bc865f1acc1db8433065d0ede21686e0875f117416a438980620b12040c01b01021d2a0d4c25d04b206a410c438184b209740da821886ef07340434375805e204a082c11d02090d4e37d876686a3117439d434584ba096411084d08237115c0fe81bd0981027e22b81fd037a046c2c08467025e140c280850b0a26027c0f8412f88ae10ec08d858108ca119c14b81fd037a071402785130a1207c40f7830d01da0eb4380404f83fa06f421d81c5038e115c2328467052e0a241218169081a04bc02980ad0dee1f6c027411b83fa06f421d85190a0e143c1448243038a07bc055816900a604bc275811a868707c43998464865f1b5c1cd868686370f3c1ed800885f71bf423542f787360b7e3d58650856b0c8c15a42d984ba095c06f8218824b049416c82d70d250b6e06f825c85af128416b42d9885620e42ff4125885210b409242d7860620b2092c1eb047a203435a81b10bde19fc408844f05ae20dc092826f082e)))) (q (q (ReplayFast.packedGroup 6 0x58602c85f703be17aa0abc1370bc9051e089837c827714042848583075d02ae10a85ca80f3177416e85e2809f06f40fe845700f2090c1448053009e07bc05581670975013e28685090a0a15d402741378862175a09ac1ad00c104ce246833d090904c6246833d088503360c18243019a0292097c41902530f7403041278f5601c43a6412388a20f1c234411f8786196208ec80506f900260098009002209a208cc20f0e19043e35386da821314640c4405f82120182021c41704de0b241c8804300be042e3b0812881e3126409181d0814b09040c587e5095a1f6c05280f1095d041e21d82ef07ca022c2b785670a3213240c18157063e06ea082c1bd04221dda077c1ab00c103860fb806081bb0c8c38940d78646035433240cf83ce033c00d8225033a095a067c25904ba089c19a40c3801e0e3c2e840bb85ea0b8205cc30f06160d32057c3310e3902a606780d70955026617a8098813703e41544091824204da046c00f0c49022e22a83190f69020e246843e8103080c054407f840a071a03dc4ff0a32061c0c984fb040a046203cc5130a0214542648457025e0e4c23240618c160184303406f8876021c047806b05d61c54155406983420d8a030c061073610cc306405d88a61154253404b8916096412b80dd008d00560f0812300960054200805c80cf123422440618c1e10b4305402d8916051c12d400f8bc6180400786e7005a048c033402d8d161804016800f0dce018410d40678102194403886ed03c21c84162406180de01a4037811f01b6020432880710dda07841628061006206cc163837508f6019c1ed803a80df005c0f0804b091e151c017813a80d3020432880710dda016416881e1058a018401881cd011610cc18340618102194403886ed03c20b140e98031036601cc247813e801f00b430786010102194403080710dda0784162803100d201cc0e981fb001e1b6c03f818d01aa091428a84c9056a10bc375400f801e00141b4810e80d31804030848f03850186300806900c2020432880710dda0784162803102750186040865100e21bb4162803103c204742a3807300c2021a034c601005e07541fd402d8c0200b403485470102194403886ed00de0694162406f83c2015a034c6010102194403886ed03c2012c162812300620694345875b043500b6040865100e21bb40f08389001e047401682c480b703843e5405980b2016c175807900f607ec034800700dd0166041805900b7020c0f0805a80f301ec041807903c20bf43c8811f0246023401f80c900560b8a046c03101c2023203dc797010501a604181e100f20584001807b0a761e842ae8123005601a203dc00300f2078401781e3011501a60f0805b05fa01e4034807b01860c541a3876b0135020e23a80830d7e0e1c3404083900a0fbc21580230d8901fe070808680af00bc40b4023886e000c0f0838b071e0e1434486410d0a005c02b80230a220dd40c0819f00ea022c04382eb019612da011c38f0cfe0e3c1c2868500e60e2c3448057086e078411b80690d02022c043830101760f940cf856f027e04f427f80f5023e1c3401f862f04c2008a02bc01703c200bc018851100e60b14347805701ea04c40e781fb00d20244061803f045218bc0dc845d0b09015e01780170a2201cc03481350062078402b80c30272047c01f405783c2067c099881e802f078408e8105103e067a001c0570006020c03f8073002e02ba041c0b90102000c093808302160ac205cc00303c203bc3b083350442075a041c083015f049c288838f0101020e039808281030204057842d0cfd02be040868a810707843a5801b010d02060018127020e01cc040848f043502060f0810700ea02bc04080830402049c18180b884030cd42508275039a096a057c0af0402139c00d40af806208d4057420183c2023a083c74b00360784043807f800607840988031046a073a001c1e100fe041c043800300fe09340f0803102661092083c003023e09340834003849a01fc00181e104020cd412481d6820f01d40e6878f007d01fe083807e849b0944126811f0036078417d82d9011109360f0824d0271094e182825284a302040f08251066a093403a8133010d0946128808103c2095411a803106ee04da13bc32308d509460f0825104ee020c09f427784961e52093c12700620a4a129c3010d6d08060f0813700fe00c421241db86020bea0d0c2cf053610cc139419b8d6a10cc32d40db81c2036c01f40bf88fe120c0d0819b02fe02fa0e4c2c70089055610380b4820f067400d40fb87361902074c2530bfd031e24580e304b5030624587428163076c0918106813f001c0e440658e0e1bfa026c12307fd0126319849f092e001c2d4865f0092013435d80e901621132026c04d018e1862026c37f009208f42d4865f013e1ae403283e107b2030430586b101f6040402640c7865e0b9a026c3530d5901260dc85a90cbe106c35c80c70d760dfc04f861902aa11fc19d837f07f2112413b81fb058e0124026860b07ce10520aac32f0be9031e20d86b908ae101400385a90cbe031c10085f5013e18640aa847307d612620aac20108ae06e42c785870a32143c264824105661ddc05586ff00a6059c0aa84ba8837118420d81250d75106e1bf847f067a106a211c33b08850f7e23b803e866f0cd412d428d837a) (q (ReplayFast.packedGroup 6 0x68205dc1330175049601083b102be0e6c047c2250be100860108085011e049436d82a30b360ec40f6868b073e0894300402183c60214375808f024a1b6c09883170d1600841cf808c811f02140f7408782fe084c030803100fb07940eb803e800b0014017808f010e0bf403e4225841e080c1ab80c90981088e0af81c300120de2110c4c3089900d61e48321006a09b414c421f8c9e06960f18652832f10b409141218302080a07ac0f5020206940cb812107bd08760d7820284370e3c0c741478ade159c27f84c9028d08662378348842b11bc11d421388de09e20a4c4870291083e23f8148840b120c0a4420389020522100c33f029107fe23c814883f308bc0a441f7846205220f2c2270291075e1128148838b08cc0a441bb843a05220d9c223029106be1fe814883370fdc0a4418f86fe05220c0c22d029105be24a814882db12240a4409988820262088c24b022101b6223806c81130784044402380460dc2097c189025d05a63c68070826302141cb409186d20242092c085068102ce32180b28247005432240f180b211b41f7409b885a026a000c16f0001039e34580850d11036e2df80850b7503462f180850bc1033633980850cdd027e0f3801b05f20d3a010c1010e161c6c091401f803e008404f8594815314bc0e28169015102b61dd8162802b026c35b849f00e6001c21786b901361adc00a81490cfe03340cd837f015a0bcc22685650ada14042a2818701aa1cb4319832d04e20dec24382cb0c31033604d83a10d6d02b61f681311009026e21580728103078c35c40738d62034400bc6b10d6e02141e086b4802b05b410a8071002a11bc06d85f506d2049432f85a900a618640f0801703f6008c20e401780e204942288015033611bc06d85f50b52197c1b480530c32020428c81e1002e09040c083750a6601cc01184088103078403884350b1e008c078405388a201c421a8207009216042c78467013603342288071086a081c23981b7053e02041b9845a8093081c28c84ff0a0e1e14121870b05560a7c02980ad02d2039c25f401580e208f40928461089611bc20284a90092114421a83a3071617d400a8619040e062c205840d0eca11ca0c5c20708a201c421a818e830b078c24b414d829a0eca0afc48d029103ae14083cd08aa15343da84b5061603aa09dc42708c904ce19e8148819f196c087400d819e11bc00686db0d0a082432d811f8362122c0eb40cf8292033c24886db092a047636c83a10d09044611a8249058e106206dc0db03fe1adc00680db0bad03f622880fd023d036e0ff8433016720e404286c28123079414a86e880ff0f3c08a404b83c61a32013c027036e08ac34284330cfd009e2e8867f01221c0c2bd804b030a009a025c7df01c5009e2e8867f01221c0c2bd84f70b061424280846108961f7c2f8819f03ce06dc00380270c5e03840d4804b00fe057a013c2110eea0a2c059802705820d441698373051902460db81bf0cae1684048862f01b604ec2ba40db828e10cc34240918ba207040db81bf01ea03842198685056206ec04881e7035e0112041c1e9066d01ee32880630dce11841b4883f036e16fc33980670b02044425187030fd9019e2df867300f5018e0f6808503a2052403181f700ce020c17e833d0b360b0c0ba835b01b60a8c1fe8415043204ca033c08500ce189400780850c45019e042868b070e018c04281f90b3607440a481ed06fe019c0c584f70a020a7c089c1130239062e042870504f618040c581b280cf02140e8814903f6019a0fcc08503a205241fb83ad010a03ca0fbc0850bc507be19386b680c702140f686b703a2052403183010bc5018e193833b00c507b604284050916074441a41e3810a10bc0efc43102e21ada05fc0bf0749075e07187c0817f0e6c08a406386be018c05f41d388621ac20e8c0710ca1073e0de8600839b011c06340cd8a06140426485130199070e211814882e705cc1f9400d801a10a4410400d8292112c042845103860bac18182ff060a19fc35a849b057a0ccc215800d0ed9070e21681c30292112c038882d0c89070e0a4842d0856070a0e3c38d0cfd070e2258071081e20320dec08502cd06ee2f887050c29052635d8149085a1bb2088c5170af613ec0888247040a084a01cc3bb007105de216800e8293052421e415383f610720a4c4330d75022606d808f011200c416c407f83f60874022824f05560d24035807e828f1c341b586fe80ff0c040f3821e8097122c03f804a80cb0ed4032409b8ef61144239817706120eaa016c43508a20fac1ea847303f600b2048c1e7033e057c06f801b02920244017815280bb026c3f280f900ba12e209ec2c30541049e1028203036e12ec15b819482170fac0a34085810a201a03fc04501ca0e02036c06d00fd021608582d7010a042e085844b024d042e21688070cfe1a4c0f6842b088a0e1c3584061821604f201cc03902c5015e02b8060835306a403041b386ba01820ccc19900c1065e0cb8060835b0dbc03041ab880601820d3c4f500c10696142806083471f14030415f8af201820a9c15f00c100ee0a9803a829b053403041a182a60fa20cfc1a300c1058e0b18060833b054c0fc419387a601820c5c3e300c105760ae80608313069c030405d879603e402e418788ae0ba20b3c34b03361b9a0a4c14900c1) (ReplayFast.packedGroup 6 0x10b4300406982ae076c35c4029833e06a2004c069001200a4006839502ce0e14047406980de002403481ff040901a61008029001207fc034806f801200a403e806d01ca094c0f387ca80d301a4071806d900e178a034c3350106096c0f385e280c701d44184029854e00a202dc39d0c0500be194849c805300a4350402b864e166a014c42d0d6e17d4042883b0d690026006802905ba00a4006805b0052048c180800d072a059c0318133017600bc249802b03860022031c167100a0e140c78378805300a402ec42903bd00a6091802902560034216800f0dd601ec312405b82be0e540b3404f82a2058a026c18f034d00a60068029032e0a743004049886200f621686ea8053190c091800d0732018c014402f833604c2006c1d30dba00bc00686b1085a00f2006c10f009203dc0e986dd0bba003402780cf033a05bc0dd878f0e5e013401f404f83a61b7407b802f0bba003400380e10c6e01a40c340498c9600bc35386db0b6a19ac0e986dd00921a12026c1f90439012606a8323000e0bcc1d0844d01161ed411085650ade159c2108453057613fc26481bf00ba03ac235403d8db60824342402f805e03dc03680f70d0a00bc02681d30dba001c33585b500e2177402c81e105e205a43db85650ade159c192831d0b0613fc264877b007a01243f280f9094d012620283ab08b20e3c0a9403d809a00f4088402f8bba074c36e86a70c3e01343588049005e044402781b103ce0034029c30100b5013e01780b5009900be2ee861f01ee074c36e804d009206dc003866b0b6a0034070863704220b54017848b0db2028c037402f8c3e074c36e804d01ee043c2da866b00920034070863705aa0c5c01740058192001413982ce8093074c36e866b0b6a192c024805303161604206877a809b013c07b804d00db192c00185dc809b1a1435386db009e03dc0e986dd000e177402c82f1089a04440368023009901b607b804f0d4e1b6c2ee8059000e1a14178844d0222008c036404f8c3e013c32586a701ee04440d8864b03fe03dc2ee86b103ce1d14180825b05f601f2027c6a70db6013c0af865a809f1a9c36d868505621a9c36d804f023a074c36e8007009a063c22682f10121013e0678685009e1a9c36d821b0405013e35386db0cd616d40e986dd01ee04ac202804f0c6e07e41c7808881fb07741b081cd033a01d43af40f7816617ea036c1d30dba063c03640b58c3e06dc0e986dd0bf603f436c80850c861b6a047c1b103fe023a037c451068607c42858587080e1162034c2f30d0900be00181e701c6187c108806f0d6200bc1808068814b06ec1014047808e0b6a048c1310d7d023e0c78417058e052a044c15f031e06ac0e18203074a07dc044405580aa0cb406e406d8cd601b430f81550236057c31b81ab0406070c0fb81f9011d01b62ee866b0b6a15bc03680b503f60edc048406d82be01b410781c3024a0804047c3a5011304d401f404d8bba15bc27f818f0d62023c0df87bb014a0c040af804d0c3e0494044404d831e02940af866b0b6a04c402686be814b159c264866b0b6a15bc27f87dd00b9023e2ee818f037206dc31b861f024206041db815f021217ea036c66b0ace13242b2850907a20ea420281ab032618dc1d982a503721bfc22b8141052e07cc1868280809b159c264856f0a32159428081b70306041c036815f014a07ec1014013829a15bc0a380bf011e16d433580130cd616d427f8519009a03dc2fd4147828e05360a6817b8c960bdc320414d810a074400380bf089a1144175814d073605ec1ff86810dea18540bec1b7040e05f40c8417b85a2201420f414d817e10142da866b00a6187c02686430bf5023e2b384c90ef60ed41e88753029a023a0a3c64b034a159c264856f09fe051c3f981ab0c5505d60d98202829701f40604035857600d208ac4bd012a117c0f841118cb6052a078c18f040503160da816f04b503060c7816f040502fe05f86dd00fe01c205fc071013b078c32d409182f617ea047c09d02d5020612081e3031a059a008c0e3091600440d8800303ce096c3c982c706b2030403e804502fe031410a407783c61792010c11104b500460f180770022101404886dd004201fe1cd868c80b7031c0ce805b0089004603b80210546004403f83cf054d01fe08a83a70b850046151802100ee023c1da831708a2118c03f87cf010215d4008843303620bac22880bf009a0074178839b0d7e177430f81e702fa07ec063401d804e1852008c2a3004201dc04783b5062e1144231807f0b02004405f804d003a190432b85a10092185200ec39b0c9616d433580138092187a008c08f00420ed418b80ab054601dc228846300fe16041e7831b01e2004c00884f10a7a007412f804880ff0ac41c7807e810301dc15181e3065501de19380770916048a03bc32706260a3c047802105460ed418b81c501021f3c175812301c605d416381a105e20e3c1d386ad0bea0b941f8807681030c9c040403b833a00ec02282c70689071619385d6824b0714101408f8546023c1e781a103ae049411141d7811e0f3c151818f024a068633f8327022904961c78020811f0494358815f00420ac41cd8643031e023a092c0210c860492098c133041d04961938021054604940c980be824b078c0af82a303420ec409282250bf504960f182a3024a))) (q (q (ReplayFast.packedGroup 6 0x60128017000202cc0128176800301cc2168025001a03cc0128015000e009402481b7001a00240128011000a002c230845106461f7c2ba85810afe1404284858309fe15143828067003e10b42f18601004e05ac10881050b560b041a886c5065a0be4172806b000203b40e5402780120094008800b033e0014070819904321a2c01386c505da056a013c025001200441f8809e804b009c0028009001a08f405f80d5064602ac3ef839b0afe1514012802b00b20e742f8402b8056002405f820b000900ae00480bf01260012013c0510472009c006839d00060a72013c00d01f602740028009004e02dc0fa8626803b07d4104801c804f00341cd800500121a3401381f4804b00140a78008803f16fc21685a8802b18642168624800b00142eb8025000a1adc00a801f05bd00960b8800581660012008c07105bd00160028405085a0442002c00d000a0a740e74005805600940de8009000a0744008802d001210d4006802f100a0ac401a8207036e064428085830b2e042c22c402f80120c04228800d02fa00d2016c1bd0012001402881d08057009402c82d1037a002400281d1100a0ac41f74025801202ac002c00b02ce062400881bd091600cc18080e303ce000c12d802f005a039c030802500560c04002835e805b0024006848b0016079c0cc816b0312000c13182b1006a0644280858301320a2c0168112806b03fc006402583260092019c1bd00f100961e881a68023059c0f1800b001202fc10f860301de122c03b830101c6079c0018011005e0d7c002825a8027082433f400b802610b400683c10015004e02a800b804a00340058009020200d401983850ea60e742c0816709fe1c2c00981010e1a05ac2e380b10b9100d60068101004a002c004803508c20e143a9839d0aea16040b3858309fe1c2c009848b006217a408f81b103ce067401680c70392105a009c009001a0e1400983c7020602f41cd82eb04d6048c1678329034100d60128009017e087c0058037006a00340f1805a806f059c08f81b103ce078c0ce80c700d20112012c00b0066003408080090fbe160427f870b086a0e6c1ce81f5016e17441e3802500b217c2019c0350066002a01ac65b001500ce006839b0095002e0de80b3001500c6245836101fa085c0ce400b81a204b40188009011a06dc35b807105be1b9c0e781b108c2079c019800900e20b7c0f3800d08a21adc1e38101000e036c06687df064615d42bd857d0afe160c2a4854501ce00d401b813b06da09f413f8541001602e41aa83330196034c36282cd094a0be40b2834e806f160c004800d06ca0d9c13282ad096a05cc057403380a6047a018c1bd00c6078c373401f88fa0c14416400981660022007c03f02e90026006800f00620b740378033003e0024006839502ce0a74191816f033205ac1c28041023100c603a800f80da007c0198009001e003401e8054801f019c0de8167039e003c0b780ef0062037c00d81af07ad00c60b780ef008e096c03e8031006e04fc0ae804c80eb007c006839b0e45019e03385c703d2178a020c1e701ea01040a5406f80de10c403a807f001901d6024806f8d7201bc00681e3022d01be21486b680c71bac04286e880bb077402e4033801a00cc1ce80630066007c004800d00fe0b740808007078e0c8c01286f9050604640b08567036e02dc2264063813a00ce059803280bb05bc0c7804702420672019c05d001a00cc0de803d885a0f02019c00d00c6007c00486eb011a00cc31d81bb01820442019c1b706460f1c2df86730202115c23485750b0215f428484c709e600f40a18145096a1a2c01a8115012a08340698033014d019e0f381eb0c01011e023825701b20962031c2b100c60e0c006406380ea0032030c3870019011e0f2804700f900fe0d781dd0366006c0628063007d007e00f817a80a319041cd800c807b056405081f2806f1dc4030401f803e01bc004800d006e0e5401e806705b900f609b806f02ce002401b800d003e05b401e807b0ade146404081fb070a03c201ec10102da1c2c38183850a2e03c40fd8080806f007c0378009001a014401b8123031a0efc06b803c806f04ac0de80cd01b61bac01b808c80eb0e1c073406780fe019c238807a80cf06dc1918282806f09ec0db87030506145c2bd831f06321fec01b4055880a044200fc01f00a310c4091401f801a007c03f801f032e1baa00fc17b00de0024006806700a20e6c2e8816703120c8c00f807b0ade159c27f84c904ee1dcc1b581be803f001c06a832302ce0e140c7839b038206dc02a83b507720f141b584130e160ae427b84fd0e06088428085450a2e15ec177801f02f21f7432b807480ab07040b3818f0256035c13b85750b0215fc32b85010a32151400f870903f6049c02a814880eb12c4259853700ea0a4203dc00707ca113402c80b680a306f409580cd01b602340db800700f60ee41e2836b037e13dc27e87030a02131428b857b02f21f7425784b10966138c03a824303fa06540288323012d01ee0738323037a04ac04681b708d618fc0de812b011a036c066846b0b0215fc28c84c70a8a05e406a80d70e12049c3f58827057e014429c82ed01ba029c188833880eb08fc0544067801a0e54006817b00de00241de812b064611ac2c08123085a019c046406f8166003414e80b30246) (ReplayFast.packedGroup 4 0x5bc007401782ce001c00482af06e2004e003816f03ce06c40098043035e006a009c00702de079c0d8825b0086066c043400d800e079c0b381b1003e00340058139003202b2004c009002e001a004c0070012000c09580c2801300240094017802e0432009c0050d72007435b40078136001435b80050246001c010801303c60092010c13700270014091802d000e004c0018005004201741fa40218006001401583f4802700b40038013000600140138003000a0fd407181dd0916002c077802106c1004e00286b9000a004a013c03107e900960018024800f001435b802f000e005e00282e6800f00140918007000a005c2eb8497002b079c24581b10002047c06380150075005e002867f0bae079c013848b001600a400b4007800a1adc0028123005e001400382e68057063c0b7800b01de1042003c0050d72001c0158005092e00140c7816f0362029433f84110c660bcc032402b805600be0028184805700140158122802f001400f819f03ce005c017813900320a1c027402f800a067c0f38017002a099a015c005005500b600285d68057007435c40278742059a012c60901d1000609e8000803f017c0004017835a000200ac375000100460978000801b068c000400b82520002004c42f0001001621980018002197c012842d0ce5)) (q (ReplayFast.packedGroup 2 0x1b9c345800103b1000e00685e28003001c077800b0916004400181e7003e015c00082c7007204e2006c0070716002400682af000e059c1b8800f83c60052006c2af000e0dc4001800500190026003800903aa001c1c58009800e002400b868b0dce0064007801303b100662f18017800e0abc0118016801f) (ReplayFast.packedGroup 1 0x28123000e000421681c703790006003800d0d160e340038009001a000c34586e70002003c0ec4001800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h64 h100 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z1557,Z2850,Z3996⟩,⟨Z579,(R u37 (R Z1888 u5 5) 37),(R (R Z3259 u123 123) u125 125),(R Z4106 u100 100)⟩,⟨(R u26 Z882 26),Z2262,Z3572,(R u26 Z882 26)⟩,⟨Z1182,(R (R Z2646 u113 113) u123 123),Z3879,Z1182⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1585,(R u57 Z2925 57),Z4045⟩,⟨(R u14 (R u10 Z657 10) 14),(R u101 Z1938 101),Z3308,Z4125⟩,⟨Z950,(R u14 Z2344 14),Z3666,Z950⟩,⟨Z1217,(R u52 Z2664 52),(R Z3915 u100 100),Z1217⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3012 57),(R Z4067 u100 100)⟩,⟨(R u71 Z740 71),Z2034,Z3331,Z4142⟩,⟨Z1023,Z2420,Z3759,Z1023⟩,⟨Z1341,Z2767,Z3934,Z1341⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1672 1) 37),Z3158,(R Z4086 u42 42)⟩,⟨Z802,(R (R Z2217 u105 105) u123 123),Z3446,Z4159⟩,⟨Z1124,Z2486,Z3853,Z1124⟩,⟨Z1428,Z2794,(R Z3956 u12 12),Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1562,Z2863,Z4007⟩,⟨(R Z595 u74 74),(R u101 Z1895 101),Z3292,(R Z4110 u100 100)⟩,⟨Z903,(R u37 Z2278 37),Z3589,Z903⟩,⟨Z1193,(R u52 Z2651 52),Z3883,Z1193⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1590,(R u122 (R u121 Z2973 121) 122),Z4049⟩,⟨Z705,(R u37 (R u7 Z1962 7) 37),Z3312,Z4130⟩,⟨Z969,Z2366,Z3696,Z969⟩,⟨Z1222,Z2700,(R Z3921 u42 42),Z1222⟩⟩,⟨⟨(R u71 Z331 71),Z1634,Z3024,Z4072⟩,⟨(R u71 Z751 71),(R Z2059 u100 100),Z3341,Z4146⟩,⟨Z1051,Z2435,Z3778,Z1051⟩,⟨(R Z1365 u28 28),Z2772,(R Z3943 u12 12),(R Z1365 u28 28)⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u101 (R u65 Z1698 65) 101),(R (R Z3183 u30 30) u58 58),Z4090⟩,⟨(R u1 Z817 1),(R (R Z2222 u105 105) u123 123),Z3467,Z4163⟩,⟨(R u7 Z1135 7),Z2541,Z3860,(R u7 Z1135 7)⟩,⟨Z1438,Z2804,Z3982,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1566,(R Z2907 u116 116),Z4034⟩,⟨Z599,(R u101 (R Z1904 u69 69) 101),Z3297,(R Z4114 u42 42)⟩,⟨(R Z916 u90 90),(R u37 Z2291 37),Z3613,(R Z916 u90 90)⟩,⟨Z1200,(R u52 Z2656 52),(R Z3896 u12 12),Z1200⟩⟩,⟨⟨Z184,Z1595,(R u122 (R u121 Z2978 121) 122),Z4055⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1988 71) 101),Z3319,(R Z4134 u42 42)⟩,⟨Z999,Z2385,Z3719,Z999⟩,⟨Z1226,(R u101 Z2729 101),Z3925,Z1226⟩⟩,⟨⟨(R u7 Z337 7),Z1647,(R u57 Z3106 57),Z4076⟩,⟨(R u14 Z772 14),Z2170,Z3385,Z4150⟩,⟨(R Z1075 u69 69),(R Z2459 u64 64),Z3820,(R Z1075 u69 69)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2781,(R (R Z3948 u12 12) u100 100),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z520,(R Z1760 u100 100),(R Z3232 u64 64),Z4096⟩,⟨(R u65 Z849 65),Z2231,Z3524,(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),Z2594,Z3866,(R u7 Z1148 7)⟩,⟨(R Z1470 u30 30),Z2824,(R Z3987 u100 100),(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1581,(R Z2911 u116 116),(R Z4041 u42 42)⟩,⟨Z637,Z1931,Z3301,Z4119⟩,⟨Z932,Z2332,Z3619,Z932⟩,⟨Z1210,(R u52 Z2660 52),Z3908,Z1210⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1604,(R u57 Z3002 57),Z4060⟩,⟨Z728,Z2011,Z3324,(R Z4138 u42 42)⟩,⟨(R Z1018 u116 116),Z2408,Z3753,(R Z1018 u116 116)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2758,Z3930,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z363 71),Z1655,(R u57 Z3116 57),(R Z4080 u100 100)⟩,⟨Z790,Z2193,Z3424,Z4154⟩,⟨(R Z1101 u30 30),Z2472,Z3825,(R Z1101 u30 30)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2790,(R Z3952 u12 12),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z529,(R Z1814 u100 100),(R Z3236 u64 64),Z4101⟩,⟨(R u26 Z869 26),Z2253,Z3564,(R u26 Z869 26)⟩,⟨(R u71 Z1167 71),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3875,(R u71 Z1167 71)⟩,⟨(R (R Z1551 u78 78) u90 90),Z2837,Z3992,(R (R Z1551 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1558,Z2858,Z3997⟩,⟨Z581,(R u101 Z1889 101),(R (R Z3260 u123 123) u125 125),(R Z4107 u100 100)⟩,⟨Z891,Z2265,Z3574,Z891⟩,⟨Z1184,(R u52 Z2648 52),Z3880,Z1184⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1586,(R u57 Z2926 57),Z4046⟩,⟨(R u14 (R u10 Z659 10) 14),(R u101 Z1939 101),Z3309,Z4126⟩,⟨Z952,(R u14 Z2345 14),Z3668,Z952⟩,⟨Z1219,(R u52 Z2665 52),(R Z3916 u100 100),Z1219⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3013 57),Z4069⟩,⟨(R u71 Z745 71),Z2051,Z3333,Z4143⟩,⟨Z1028,Z2427,Z3760,Z1028⟩,⟨(R Z1362 u28 28),Z2768,Z3936,(R Z1362 u28 28)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u1 Z1677 1) 37),(R (R Z3179 u58 58) u64 64),Z4087⟩,⟨Z803,(R Z2218 u105 105),Z3449,Z4160⟩,⟨Z1125,Z2487,Z3854,Z1125⟩,⟨Z1429,Z2795,(R Z3957 u12 12),Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1563,(R u52 Z2866 52),(R Z4008 u42 42)⟩,⟨(R Z596 u74 74),(R u101 Z1896 101),Z3293,(R Z4111 u100 100)⟩,⟨Z906,(R u37 Z2281 37),Z3591,Z906⟩,⟨Z1196,(R u52 Z2652 52),Z3884,Z1196⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1591,(R u122 (R u121 Z2974 121) 122),Z4050⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1971 7) 37),Z3313,Z4131⟩,⟨Z970,(R Z2380 u78 78),Z3701,Z970⟩,⟨Z1223,(R u37 Z2703 37),(R Z3922 u42 42),Z1223⟩⟩,⟨⟨(R u71 Z332 71),Z1636,Z3052,Z4073⟩,⟨Z758,(R u57 Z2076 57),Z3372,Z4147⟩,⟨Z1054,Z2439,Z3789,Z1054⟩,⟨Z1367,Z2773,(R Z3945 u12 12),Z1367⟩⟩,⟨⟨Z493,Z1712,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4091⟩,⟨(R u1 Z821 1),Z2223,Z3501,Z4165⟩,⟨(R u7 Z1137 7),(R u52 Z2554 52),Z3861,(R u7 Z1137 7)⟩,⟨Z1439,Z2806,Z3983,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1568,(R Z2908 u116 116),Z4037⟩,⟨(R u14 Z602 14),(R u37 Z1907 37),Z3298,(R Z4115 u42 42)⟩,⟨Z917,(R u101 Z2304 101),Z3614,Z917⟩,⟨Z1202,(R u52 Z2657 52),Z3900,Z1202⟩⟩,⟨⟨(R u14 Z261 14),Z1597,(R u122 (R u121 Z2980 121) 122),(R Z4056 u42 42)⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1997 71) 101),Z3320,(R Z4135 u42 42)⟩,⟨Z1002,Z2388,Z3722,Z1002⟩,⟨Z1227,(R (R Z2748 u113 113) u125 125),Z3926,Z1227⟩⟩,⟨⟨(R u7 Z342 7),Z1651,(R u57 Z3110 57),Z4077⟩,⟨(R u14 Z773 14),Z2177,Z3386,Z4151⟩,⟨Z1076,(R Z2460 u64 64),Z3821,Z1076⟩,⟨(R (R Z1390 u89 89) u123 123),Z2783,(R Z3949 u12 12),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z522,(R Z1761 u100 100),(R Z3233 u64 64),Z4097⟩,⟨(R (R Z859 u89 89) u113 113),Z2240,Z3534,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1149 7),(R u52 Z2601 52),Z3868,(R u7 Z1149 7)⟩,⟨(R Z1472 u30 30),Z2829,Z3989,(R Z1472 u30 30)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1582,(R u57 Z2919 57),Z4042⟩,⟨(R (R Z649 u69 69) u78 78),(R u101 Z1932 101),Z3304,Z4120⟩,⟨Z940,(R u14 Z2333 14),Z3620,Z940⟩,⟨Z1212,(R u52 Z2661 52),Z3910,Z1212⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1605,(R u57 Z3003 57),Z4062⟩,⟨(R u71 Z733 71),Z2022,Z3325,(R Z4139 u42 42)⟩,⟨(R Z1020 u116 116),Z2411,Z3755,(R Z1020 u116 116)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2762,Z3931,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u71 Z365 71),Z1657,(R u57 Z3117 57),Z4082⟩,⟨Z791,Z2195,Z3425,Z4155⟩,⟨Z1106,Z2482,Z3830,Z1106⟩,⟨Z1425,Z2791,(R Z3953 u12 12),Z1425⟩⟩,⟨⟨Z535,(R u52 Z1824 52),Z3246,(R Z4103 u100 100)⟩,⟨(R u26 Z873 26),Z2255,Z3566,(R u26 Z873 26)⟩,⟨(R u71 Z1172 71),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3876,(R u71 Z1172 71)⟩,⟨Z1553,Z2839,Z3993,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1559,Z2859,Z3998⟩,⟨Z590,(R u101 Z1891 101),(R Z3262 u123 123),(R Z4108 u100 100)⟩,⟨Z894,Z2268,Z3575,Z894⟩,⟨Z1187,(R u52 Z2649 52),Z3881,Z1187⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1588,(R u57 Z2927 57),Z4047⟩,⟨(R u14 (R u10 Z665 10) 14),(R u101 Z1941 101),Z3310,Z4127⟩,⟨Z958,(R u14 Z2349 14),Z3670,Z958⟩,⟨Z1220,(R u52 Z2666 52),Z3918,Z1220⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1630 u30 30) u64 64),(R u57 Z3014 57),(R Z4070 u42 42)⟩,⟨(R u71 Z748 71),Z2053,Z3337,Z4144⟩,⟨Z1032,Z2430,Z3762,Z1032⟩,⟨(R Z1363 u28 28),Z2770,Z3937,(R Z1363 u28 28)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4088⟩,⟨Z804,(R (R Z2219 u105 105) u123 123),Z3456,Z4161⟩,⟨Z1129,(R u57 Z2493 57),Z3858,Z1129⟩,⟨Z1430,Z2796,(R Z3958 u12 12),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1564,(R u52 Z2872 52),Z4011⟩,⟨Z597,(R u101 Z1898 101),Z3295,(R Z4112 u100 100)⟩,⟨(R Z912 u90 90),(R u37 Z2285 37),Z3593,(R Z912 u90 90)⟩,⟨Z1197,(R u52 Z2653 52),Z3885,Z1197⟩⟩,⟨⟨Z179,Z1592,(R u122 (R u121 Z2975 121) 122),Z4052⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1973 7) 37),Z3314,(R Z4132 u42 42)⟩,⟨Z971,Z2382,Z3703,Z971⟩,⟨Z1224,(R u37 Z2710 37),Z3923,Z1224⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1641,(R (R (R Z3075 u28 28) u58 58) u64 64),Z4074⟩,⟨(R u14 Z761 14),(R (R Z2086 u9 9) u42 42),Z3382,Z4148⟩,⟨Z1058,(R Z2456 u64 64),Z3813,Z1058⟩,⟨Z1384,Z2776,(R Z3946 u12 12),Z1384⟩⟩,⟨⟨Z512,Z1724,Z3199,Z4092⟩,⟨(R u1 Z823 1),Z2228,Z3505,Z4166⟩,⟨(R u7 Z1139 7),(R Z2566 u58 58),Z3863,(R u7 Z1139 7)⟩,⟨Z1440,Z2811,Z3984,Z1440⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1569,Z2909,(R Z4038 u100 100)⟩,⟨(R u14 Z609 14),(R u37 Z1909 37),Z3299,Z4117⟩,⟨Z922,(R u101 Z2317 101),Z3615,Z922⟩,⟨Z1205,(R u52 Z2658 52),Z3905,Z1205⟩⟩,⟨⟨(R u14 Z267 14),Z1598,(R u57 Z3000 57),Z4057⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1999 71) 101),Z3321,(R Z4136 u42 42)⟩,⟨Z1004,Z2392,Z3724,Z1004⟩,⟨Z1228,Z2753,Z3927,Z1228⟩⟩,⟨⟨(R u7 Z344 7),Z1653,(R u57 Z3111 57),Z4078⟩,⟨(R u14 Z774 14),Z2183,Z3388,Z4152⟩,⟨Z1080,(R Z2461 u64 64),Z3823,Z1080⟩,⟨(R (R Z1391 u89 89) u123 123),Z2784,(R Z3950 u12 12),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z525,Z1773,(R Z3234 u64 64),Z4098⟩,⟨Z864,Z2250,Z3545,Z864⟩,⟨(R u71 Z1163 71),Z2607,Z3873,(R u71 Z1163 71)⟩,⟨(R (R Z1495 u89 89) u125 125),Z2833,(R Z3990 u42 42),(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z1583,(R u57 Z2922 57),Z4043⟩,⟨(R u14 (R u10 Z653 10) 14),(R u101 Z1933 101),Z3305,Z4121⟩,⟨Z945,(R u14 Z2339 14),Z3663,Z945⟩,⟨Z1213,(R u52 Z2662 52),Z3912,Z1213⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1606,(R u57 Z3010 57),Z4063⟩,⟨(R u71 Z736 71),Z2028,Z3327,Z4140⟩,⟨(R Z1021 u116 116),Z2414,Z3756,(R Z1021 u116 116)⟩,⟨(R u57 Z1248 57),Z2764,Z3932,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z366 71),Z1658,(R u57 Z3118 57),Z4084⟩,⟨Z794,Z2205,Z3427,Z4156⟩,⟨Z1120,Z2483,Z3833,Z1120⟩,⟨Z1426,Z2792,(R Z3954 u12 12),Z1426⟩⟩,⟨⟨Z545,(R u52 Z1830 52),Z3247,(R Z4104 u100 100)⟩,⟨(R u26 Z875 26),Z2256,Z3569,(R u26 Z875 26)⟩,⟨(R u71 Z1174 71),(R (R Z2643 u113 113) u116 116),Z3877,(R u71 Z1174 71)⟩,⟨Z1554,Z2841,Z3994,Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1560,(R u52 Z2860 52),(R Z4005 u100 100)⟩,⟨(R Z593 u74 74),(R u101 Z1892 101),(R (R Z3263 u123 123) u125 125),(R Z4109 u100 100)⟩,⟨Z902,(R Z2270 u100 100),Z3579,Z902⟩,⟨Z1191,(R u52 Z2650 52),Z3882,Z1191⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1589,(R (R u57 Z2929 57) u58 58),Z4048⟩,⟨(R (R u14 Z676 14) u30 30),Z1958,Z3311,Z4129⟩,⟨Z961,Z2356,Z3675,Z961⟩,⟨Z1221,(R u52 Z2667 52),Z3920,Z1221⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3015 57),Z4071⟩,⟨(R u71 Z749 71),Z2057,Z3339,Z4145⟩,⟨(R Z1046 u5 5),Z2432,Z3763,(R Z1046 u5 5)⟩,⟨(R Z1364 u28 28),Z2771,(R Z3940 u12 12),(R Z1364 u28 28)⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4089⟩,⟨(R u1 Z814 1),(R (R Z2220 u105 105) u123 123),Z3458,Z4162⟩,⟨(R u7 Z1132 7),(R u57 Z2497 57),Z3859,(R u7 Z1132 7)⟩,⟨Z1437,Z2799,(R Z3959 u12 12),Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1565,(R Z2906 u116 116),Z4014⟩,⟨(R Z598 u74 74),(R u101 Z1901 101),Z3296,(R Z4113 u100 100)⟩,⟨(R Z915 u90 90),(R u37 Z2287 37),Z3596,(R Z915 u90 90)⟩,⟨Z1199,(R u52 Z2655 52),Z3886,Z1199⟩⟩,⟨⟨Z181,Z1594,(R u122 (R u121 Z2977 121) 122),(R Z4053 u100 100)⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1974 7) 37),Z3316,(R Z4133 u42 42)⟩,⟨(R u52 Z977 52),Z2383,Z3716,(R u52 Z977 52)⟩,⟨Z1225,(R u37 Z2716 37),Z3924,Z1225⟩⟩,⟨⟨Z334,Z1642,(R (R Z3103 u116 116) u123 123),Z4075⟩,⟨Z768,(R (R Z2165 u74 74) u105 105),Z3384,Z4149⟩,⟨(R Z1072 u69 69),(R Z2458 u64 64),Z3816,(R Z1072 u69 69)⟩,⟨(R Z1388 u89 89),Z2780,(R Z3947 u12 12),(R Z1388 u89 89)⟩⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R Z1759 u100 100),Z3211,Z4095⟩,⟨(R u65 Z840 65),Z2229,Z3506,Z4167⟩,⟨(R u7 Z1145 7),(R (R Z2590 u113 113) u116 116),Z3864,(R u7 Z1145 7)⟩,⟨(R Z1469 u30 30),Z2817,Z3986,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1580,(R Z2910 u116 116),Z4040⟩,⟨(R (R Z625 u5 5) u9 9),(R u37 Z1913 37),Z3300,Z4118⟩,⟨Z926,Z2329,Z3616,Z926⟩,⟨Z1209,(R u52 Z2659 52),Z3906,Z1209⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1600,(R u57 Z3001 57),Z4059⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),Z3322,(R Z4137 u42 42)⟩,⟨Z1017,Z2404,Z3752,Z1017⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2755,Z3928,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z361 71),Z1654,(R u57 Z3112 57),(R Z4079 u100 100)⟩,⟨Z778,Z2191,Z3390,Z4153⟩,⟨Z1088,Z2463,Z3824,Z1088⟩,⟨(R Z1392 u123 123),Z2788,(R (R Z3951 u12 12) u42 42),(R Z1392 u123 123)⟩⟩,⟨⟨Z526,(R Z1813 u100 100),(R Z3235 u64 64),Z4100⟩,⟨(R u26 Z866 26),Z2252,Z3563,(R u26 Z866 26)⟩,⟨(R u71 Z1165 71),Z2620,Z3874,(R u71 Z1165 71)⟩,⟨Z1528,Z2834,Z3991,Z1528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1584,(R u57 Z2924 57),Z4044⟩,⟨(R u14 Z656 14),(R u101 Z1934 101),Z3307,Z4123⟩,⟨Z948,Z2343,Z3665,Z948⟩,⟨Z1215,(R u52 Z2663 52),Z3913,Z1215⟩⟩,⟨⟨(R u71 Z319 71),Z1614,(R u57 Z3011 57),Z4066⟩,⟨(R u71 Z739 71),Z2029,Z3328,Z4141⟩,⟨(R Z1022 u116 116),Z2418,Z3758,(R Z1022 u116 116)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2766,Z3933,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z1659,(R u57 Z3124 57),(R Z4085 u42 42)⟩,⟨Z801,Z2214,Z3430,Z4157⟩,⟨Z1123,Z2484,Z3837,Z1123⟩,⟨Z1427,Z2793,(R Z3955 u12 12),Z1427⟩⟩,⟨⟨Z577,(R u52 Z1832 52),(R (R Z3258 u123 123) u125 125),(R (R Z4105 u42 42) u100 100)⟩,⟨(R u26 Z879 26),Z2259,Z3570,(R u26 Z879 26)⟩,⟨(R u71 Z1175 71),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3878,(R u71 Z1175 71)⟩,⟨Z1556,Z2843,Z3995,Z1556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
