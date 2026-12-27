import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 139652204838996) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 104465886920854) (lf 121510330736797) (lf 3522841)) (node (lf 46731190509573) (lf 140200551833759) (lf 62129454227529) (lf 3506533)) (node (lf 2080595991) (lf 8560262142083443753096) (lf 110621361578709332299202606) (lf 125354526933016)) (node (lf 32438747504683) (lf 1761367) (lf 8523604031) (lf 131953878499386))) (node (node (node (lf 9740205138888510980100) (lf 136354743648356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1126003273486385306) (lf 123710025162911) (lf 3359035)) (node (lf 100615985504407) (lf 11806208975238511067168) (lf 16712016101) (lf 3424633)) (node (lf 53328528793625) (lf 5167947789) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 90673421238059478307651596) (lf 136903762043081) (lf 17114734817) (lf 139650862661696))) (node (node (lf 647215) (lf 12685107357) (lf 1876069) (lf 3424585)) (node (lf 119307280490633) (lf 117111747322053) (lf 68727060930667) (lf 3408255)) (node (lf 123705863905425) (lf 1958095) (lf 1040439) (lf 123156845821996)) (node (lf 16040583343) (lf 9150593986187708924056) (lf 1135043461647171776) (lf 123158724870216))) (node (node (lf 11879456909) (lf 35738356211759) (lf 128108608413863) (lf 3162463)) (node (lf 981886983952629915) (lf 57729259970569) (lf 132507057823949) (lf 16107044871)) (node (lf 10847144912193109417990) (lf 1744981) (lf 16846250171) (lf 125356540198966)) (node (lf 16174817457) (lf 53332555767885) (lf 3178765) (lf 15436734566)))) (node (node (node (node (lf 4630585349) (lf 131955757547606) (lf 4630585349) (lf 4630585349)) (lf 66524816023577) (lf 8265136760400524181660) (lf 3522845)) (node (lf 14295441557) (lf 1581121) (lf 136904835916005) (lf 3211631)) (node (lf 6375596055) (lf 12175328519692063703106) (lf 140203907735783) (lf 138548666662936)) (node (lf 58827831877675) (lf 999917878962176198) (lf 17114816703) (lf 12885450816))) (node (node (node (lf 109961364504713) (lf 136354877866086) (lf 109961364504713) (lf 109961364504713)) (lf 35738222026781) (lf 1843297) (lf 3375425)) (node (lf 14429905047) (lf 12953559217) (lf 16175145161) (lf 3539321)) (node (lf 53330676293661) (lf 14832738501) (lf 16174948529) (lf 136349911810076)) (node (lf 130304812916909) (lf 136904298930389) (lf 16980582625) (lf 14362001475))) (node (node (lf 1695889) (lf 12953559213) (lf 1603340847750348836) (lf 3244363)) (node (lf 972865490711134344) (lf 116561924391109) (lf 68727060930661) (lf 10469212167)) (node (lf 1306066984232058915) (lf 62128917192777) (lf 2039929) (lf 136350985551916)) (node (lf 62126769446959) (lf 6376087579) (lf 3252619) (lf 136352864600136))) (node (node (lf 14027202705) (lf 69823350956063) (lf 1071984270166999206) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 12101532530700077006856) (lf 139104127590573) (lf 85772107743256)) (node (lf 126456052433063) (lf 186922681532436) (lf 208915598770268) (lf 138550679928886)) (node (lf 12617810068) (lf 53332555702301) (lf 3211535) (lf 16644694136)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125359358771296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 34638576050203) (lf 69825498701915) (lf 3309861)) (node (lf 14295441557) (lf 35738356228129) (lf 132506789404873) (lf 3441009)) (node (lf 12819095707) (lf 1794255) (lf 9372026984762365821102) (lf 102265050841116)) (node (lf 1417261) (lf 999917328870719638) (lf 1148555359906676926) (lf 116561118134336))) (node (node (node (lf 9887797112474236461060) (lf 138554572243056) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 68723570860061) (lf 1585320401457250336) (lf 3506497)) (node (lf 31338296188949) (lf 46734412161093) (lf 16040960235) (lf 3391869)) (node (lf 53330676293649) (lf 14832738445) (lf 1859795) (lf 102266124582956)) (node (lf 4228243499) (lf 136903762026649) (lf 16980385985) (lf 16107044931))) (node (node (lf 113261375897744) (lf 16980091053) (lf 128108474179749) (lf 3391829)) (node (lf 50031738724379) (lf 98531217821735768159698950) (lf 68726792429645) (lf 12885426183)) (node (lf 1315075282931302404) (lf 114912724066449) (lf 16712007896) (lf 105565330604086)) (node (lf 62126769446929) (lf 16846151899) (lf 3416479) (lf 14228774996))) (node (node (lf 1728661) (lf 106115691372719) (lf 1908841) (lf 3440993)) (node (lf 121508719763613) (lf 128106595147913) (lf 9298226494919463764140) (lf 105563317338136)) (node (lf 15637733513) (lf 121510599237829) (lf 1711436585126035516) (lf 109963645616186)) (node (lf 12617810068) (lf 123709890978005) (lf 3195157) (lf 17047347326)))) (node (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 105016045559979) (lf 105785658228184424395685918) (lf 3522861)) (node (lf 47832447000599) (lf 96716463925156082222497824) (lf 15638257865) (lf 3539313)) (node (lf 14966841503) (lf 1679437) (lf 62129454063665) (lf 10469629980)) (node (lf 59927477755949) (lf 119311441764505) (lf 17114833089) (lf 126456722931776))) (node (node (node (lf 112711552966797) (lf 139654889193596) (lf 112711552966797) (lf 112711552966797)) (lf 68723570745373) (lf 15504023779) (lf 3195205)) (node (lf 10330428896601853558792) (lf 55531042086981) (lf 16040943787) (lf 3506557)) (node (lf 123705863954585) (lf 909391) (lf 991319) (lf 11543371820)) (node (lf 12819226795) (lf 136903761928345) (lf 16175079617) (lf 13422420040))) (node (node (lf 3288473609) (lf 35738356244535) (lf 1062975421309026468) (lf 3539285)) (node (lf 12550643867) (lf 126458200178887) (lf 132507057873125) (lf 14362001415)) (node (lf 15369347237) (lf 1745107) (lf 16980598971) (lf 13893025846)) (node (lf 16174686383) (lf 53332555817045) (lf 3547567) (lf 15034081376))) (node (node (lf 1220629) (lf 140200551866551) (lf 66528037642343) (lf 3539297)) (node (lf 8117414157133615939732) (lf 7969930299079227113608) (lf 62129856929839) (lf 13892780056)) (node (lf 127554490237064) (lf 990910679573217428) (lf 16980484285) (lf 117660227125306)) (node (lf 104465886920854) (lf 123709890928845) (lf 3408153) (lf 126458065109076))))) (node (node (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (lf 35737953558553) (lf 139103053717661) (lf 3195163)) (node (lf 1243039678521843716) (lf 7084410014100092207262) (lf 66527500738633) (lf 3539301)) (node (lf 4228112411) (lf 647245) (lf 110621361574202983892762670) (lf 126454038577176)) (node (lf 58827026571307) (lf 1540282755446259734) (lf 69826438225983) (lf 136351925076026))) (node (node (node (lf 10268844169) (lf 138553766936676) (lf 10268844169) (lf 10268844169)) (lf 1126004372998013082) (lf 140202699612375) (lf 3195197)) (node (lf 118208171548823) (lf 11806208974138999439392) (lf 15638241481) (lf 3449251)) (node (lf 53330676293663) (lf 100344827939109294114897932) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 90673421238057828838834188) (lf 119311441666201) (lf 17114734785) (lf 13422362691))) (node (node (lf 9961593105864873607174) (lf 16980091067) (lf 1603340847951945796) (lf 3457353)) (node (lf 720660063086346376) (lf 125907840344261) (lf 62129722712109) (lf 3473791)) (node (lf 8265006124671624773776) (lf 1712209) (lf 843863) (lf 125355869110316)) (node (lf 1450033) (lf 1794139) (lf 3187075) (lf 125357748158536))) (node (node (lf 10805715081) (lf 35738356211743) (lf 131407143526599) (lf 3211615)) (node (lf 1286173) (lf 12101532530700077023300) (lf 139104396091565) (lf 16643981319)) (node (lf 12282355879) (lf 51132995510293) (lf 16846119099) (lf 126456051843126)) (node (lf 16174686353) (lf 68725987057749) (lf 3195149) (lf 16107044943)))) (node (node (node (node (lf 2483134469) (lf 136353804124246) (lf 2483134469) (lf 2483134469)) (lf 1405189058732695606) (lf 9298167940976811278492) (lf 3359011)) (node (lf 1286293) (lf 35738356260921) (lf 128108608659657) (lf 3285391)) (node (lf 6375858207) (lf 1695949) (lf 132507192058031) (lf 139648178307096)) (node (lf 58827831894059) (lf 999917878962176150) (lf 17114718431) (lf 109964048269376))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 68723839311931) (lf 1585320401457348688) (lf 3408193)) (node (lf 118209782210711) (lf 565315) (lf 16712016073) (lf 3187075)) (node (lf 35736342700049) (lf 15906480325) (lf 8892402629997261095088) (lf 138548935098396)) (node (lf 8707709976289488437388) (lf 123709622493337) (lf 16980582593) (lf 15033172035))) (node (node (lf 1433759) (lf 12953559197) (lf 13134568226422339960868) (lf 3342667)) (node (lf 972865490711117960) (lf 125358017413317) (lf 62129722662957) (lf 11543085063)) (node (lf 1351717) (lf 53331750363153) (lf 8121032761) (lf 138550008840236)) (node (lf 35737416605713) (lf 1558297154291458074) (lf 3293443) (lf 138551887888456))) (node (node (lf 7674638256168252833928) (lf 96114251522628260181950494) (lf 1044962122311188646) (lf 3342687)) (node (lf 103914654638235) (lf 119310502125765) (lf 130307497500845) (lf 94568200896536)) (node (lf 11879637157) (lf 1531274456545656852) (lf 208915598770236) (lf 139650191573046)) (node (lf 1540260) (lf 68725987057693) (lf 3244303) (lf 16912449615)))) (node (node (node (node (lf 73735) (lf 126458870415456) (lf 73735) (lf 73735)) (lf 1414164371881812010) (lf 69825498701911) (lf 3326247)) (node (lf 14295474325) (lf 35738356162593) (lf 16175145191) (lf 3457393)) (node (lf 14966579355) (lf 1925327) (lf 9372022478413690945710) (lf 105563585773596)) (node (lf 26941055131661) (lf 123709622509781) (lf 17114833145) (lf 117660629778496))) (node (node (node (lf 9887797121270329483268) (lf 139654083887216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35738221912093) (lf 1585320401323032608) (lf 3522881)) (node (lf 31337759285257) (lf 55530505183301) (lf 15906726115) (lf 3416479)) (node (lf 88521357631641) (lf 663631) (lf 16779067602) (lf 105564659515436)) (node (lf 91277957943850287122169894) (lf 136904298930377) (lf 16712081633) (lf 16643981379))) (node (node (lf 1187857) (lf 16980091037) (lf 1062977070778040516) (lf 3424597)) (node (lf 1270064576834289691) (lf 127008023060679) (lf 68726792429613) (lf 13422362631)) (node (lf 1417381) (lf 132505178546321) (lf 17114833147) (lf 12214362166)) (node (lf 11216124826914795126800) (lf 14967070875) (lf 3449251) (lf 14362001487))) (node (node (lf 1269911) (lf 106115691372703) (lf 62129454243941) (lf 3473761)) (node (lf 121508719730829) (lf 119311039013061) (lf 1957999) (lf 10201096216)) (node (lf 15637815461) (lf 119311307415701) (lf 1711436585126035516) (lf 12482895930)) (node (lf 1499191) (lf 139103053766869) (lf 3227925) (lf 117661971955796)))) (node (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 138001528627387) (lf 105785658223678075989245982) (lf 3457327)) (node (lf 10256777044239291965446) (lf 11806208975238779568176) (lf 136905372803301) (lf 3252619)) (node (lf 1318945) (lf 5436448837) (lf 13577312605488510992464) (lf 13892812828)) (node (lf 59926672416781) (lf 123709622509769) (lf 17114800369) (lf 131954281152576))) (node (node (lf 253969) (lf 11658900734477227884572) (lf 15772459235) (lf 3227973)) (node (lf 10330428900450345598984) (lf 55531042021381) (lf 15772442795) (lf 3539325)) (node (lf 88521223381137) (lf 1712335) (lf 991287) (lf 13892943916)) (node (lf 16040452267) (lf 8265118743802991411352) (lf 1144052860462170336) (lf 13893173320))) (node (node (lf 5435957257) (lf 35738356244527) (lf 1062977070777794724) (lf 3359063)) (node (lf 14698127515) (lf 1646665) (lf 132507057873069) (lf 15033171975)) (node (lf 1368103) (lf 14698602707) (lf 17114816747) (lf 116560447045686)) (node (lf 11879686289) (lf 68725987057755) (lf 3178761) (lf 15301640271))) (node (node (lf 15944596496389) (lf 140200551866543) (lf 62129454243913) (lf 3391845)) (node (lf 8117414157133615939724) (lf 8560226109437932765320) (lf 69826572574823) (lf 116558433779736)) (node (lf 127555161342088) (lf 972894631594852500) (lf 16980353213) (lf 123157785346106)) (node (lf 12752183462) (lf 123709890928797) (lf 3424537) (lf 131955623329876))))) (node (node (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (lf 66524816023607) (lf 139103053652125) (lf 3391773)) (node (lf 10537345173) (lf 9371810785588751483038) (lf 66528037642313) (lf 3359083)) (node (lf 6375596059) (lf 745551) (lf 132507192090855) (lf 131951596797976)) (node (lf 32438613270563) (lf 119311441748119) (lf 1720444884026638398) (lf 138550948364346))) (node (node (node (lf 13490069641) (lf 139653278580836) (lf 13490069641) (lf 13490069641)) (lf 1548349) (lf 8265145767599913156766) (lf 3277119)) (node (lf 118209782161559) (lf 106115691421873) (lf 136905372803273) (lf 3473785)) (node (lf 35736342732825) (lf 14027432133) (lf 16175194349) (lf 126454307012636)) (node (lf 90673421238059478307602444) (lf 136903762043033) (lf 17114603713) (lf 1695811))) (node (node (lf 1302673) (lf 103916399599773) (lf 1603340847951945764) (lf 3162443)) (node (lf 972865490711134356) (lf 125908377215173) (lf 59930565189677) (lf 3506559)) (node (lf 8265006124671624741008) (lf 53331750395977) (lf 843831) (lf 126455380754476)) (node (lf 35737416622125) (lf 6376104027) (lf 3195139) (lf 126457259802696))) (node (node (lf 11879456905) (lf 69823350956087) (lf 127008828350631) (lf 3244383)) (node (lf 85837127663781805736280084) (lf 12101424440460528091144) (lf 132507057627309) (lf 16912449543)) (node (lf 15503581351) (lf 186923151433796) (lf 9372081034554964132026) (lf 131953610063926)) (node (lf 8855301943827497320592) (lf 53332555767837) (lf 3326221) (lf 16107823216)))) (node (node (node (node (lf 4630618117) (lf 138552827412566) (lf 4630618117) (lf 4630618117)) (lf 1405189058262908952) (lf 1826911) (lf 3424547)) (node (lf 1745045) (lf 35738356260913) (lf 15638257893) (lf 3342703)) (node (lf 10805829783) (lf 1794253) (lf 140203773485287) (lf 94568469331996)) (node (lf 102816082665643) (lf 972895731106496662) (lf 17114718399) (lf 12885549120))) (node (node (node (lf 24740957888517) (lf 139653412798566) (lf 24740957888517) (lf 24740957888517)) (lf 33539064438813) (lf 1585320401457348640) (lf 3440961)) (node (lf 1253401) (lf 581699) (lf 1925227) (lf 3219847)) (node (lf 53328528744465) (lf 13758931085) (lf 2056419) (lf 139648446742556)) (node (lf 3288719403) (lf 136903762026697) (lf 16980517089) (lf 15301640259))) (node (node (lf 1695903) (lf 16980123837) (lf 125909316706469) (lf 3457357)) (node (lf 1269787) (lf 1630279) (lf 68727060930637) (lf 12214255623)) (node (lf 55528357404707) (lf 62128917192721) (lf 206716307046456) (lf 139649520484396)) (node (lf 62126769446957) (lf 14967087323) (lf 3326211) (lf 139651399532616))) (node (node (lf 1237141) (lf 106115691405495) (lf 1071984270166769830) (lf 3375457)) (node (lf 103914386186381) (lf 128107668906183) (lf 139104127393965) (lf 100065759117336)) (node (lf 11208532105) (lf 119311307530437) (lf 208915598639164) (lf 105565599039546)) (node (lf 1540244) (lf 68725718556749) (lf 3260687) (lf 16913129596)))) (node (node (node (node (lf 188423) (lf 131956428636256) (lf 188423) (lf 188423)) (lf 1414164371881811994) (lf 53332690001951) (lf 3391789)) (node (lf 1237015) (lf 35738222010417) (lf 136904835915977) (lf 3482023)) (node (lf 12819095703) (lf 1925339) (lf 1974385) (lf 10469531676)) (node (lf 26941055082509) (lf 119311441764553) (lf 17114833137) (lf 123158187999296))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311917) (lf 15101321377) (lf 3547567)) (node (lf 10330320810210796666888) (lf 55531042054213) (lf 16040943843) (lf 3441021)) (node (lf 123705863954589) (lf 647239) (lf 1040505) (lf 11543273516)) (node (lf 12819243183) (lf 123709622395033) (lf 16712081601) (lf 16912449603))) (node (node (lf 1140957193) (lf 9298023808194401632412) (lf 1062977070778040484) (lf 3473749)) (node (lf 10671595675) (lf 117661570236615) (lf 59930162339885) (lf 1695751)) (node (lf 15369347237) (lf 14430150867) (lf 16980599019) (lf 109963377180726)) (node (lf 11879702701) (lf 9224371956933029675162) (lf 3514795) (lf 14362992726))) (node (node (lf 1728663) (lf 140200686117047) (lf 66527500755045) (lf 3490145)) (node (lf 6936696433977169445004) (lf 128107668906181) (lf 62129856929895) (lf 109961363914776)) (node (lf 96768164659336) (lf 121510330671253) (lf 16980599021) (lf 13893058618)) (node (lf 4228325431) (lf 121510733455517) (lf 3277079) (lf 123159530176596)))) (node (node (node (node (lf 40133852209157) (lf 126459138850916) (lf 40133852209157) (lf 40133852209157)) (lf 1126004373065261226) (lf 123710025195735) (lf 3178801)) (node (lf 12282175639) (lf 11806208975238779568160) (lf 16175145189) (lf 3375481)) (node (lf 18144022470681) (lf 5436448781) (lf 13577312605488510992432) (lf 116558702215196)) (node (lf 90671650296583557193433100) (lf 136904298930391) (lf 17114800353) (lf 136352327729216))) (node (node (lf 647185) (lf 12953559227) (lf 15772475619) (lf 3227975)) (node (lf 10330428900450345582600) (lf 97926090784102505085681668) (lf 1941613) (lf 3359103)) (node (lf 123705863938193) (lf 1695943) (lf 1040487) (lf 116559775957036)) (node (lf 12819226791) (lf 9150593986187843240088) (lf 1144052859925168320) (lf 116561655005256))) (node (node (lf 5436219409) (lf 35738356244511) (lf 1892455) (lf 3490139)) (node (lf 120409073885339) (lf 57729796874309) (lf 139104127639781) (lf 15301640199)) (node (lf 30239724199971) (lf 1761491) (lf 17114816731) (lf 117659958689846)) (node (lf 16174686381) (lf 53332555816989) (lf 3211529) (lf 15302516836))) (node (node (lf 46731190542357) (lf 140200551866527) (lf 66527500755017) (lf 3424613)) (node (lf 8117414155484147122316) (lf 8560262138234951729288) (lf 62129856897071) (lf 117657945423896)) (node (lf 127555161325704) (lf 990909030104334484) (lf 1139548160517701820) (lf 125356808634426)) (node (lf 12752183446) (lf 123709890863261) (lf 3473689) (lf 136353669906516))))) (node (node (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 66524279136281) (lf 9298167940976811344076) (lf 3440925)) (node (lf 1253525) (lf 9371810785588483047582) (lf 132506789404901) (lf 3457387)) (node (lf 4228112407) (lf 876623) (lf 140203907735787) (lf 136349643374616)) (node (lf 58826892337187) (lf 119311441649815) (lf 17114816751) (lf 139650460008506))) (node (node (node (lf 13490135177) (lf 131956831289446) (lf 13490135177) (lf 13490135177)) (lf 35738222026797) (lf 9371954918371161129118) (lf 3350935)) (node (lf 12282224791) (lf 12953575613) (lf 16712081641) (lf 3506553)) (node (lf 53328528777241) (lf 14832771277) (lf 16175177905) (lf 131951865233436)) (node (lf 130303739125925) (lf 123709622493385) (lf 16980582641) (lf 14227767363))) (node (node (lf 1433745) (lf 139100906021021) (lf 1603338648727093284) (lf 3195211)) (node (lf 972861642219094152) (lf 125908377247941) (lf 68726792478765) (lf 10200743943)) (node (lf 2885984291) (lf 62128917192781) (lf 712759) (lf 131952938975276)) (node (lf 62125695688749) (lf 6241869851) (lf 3227907) (lf 131954818023496))) (node (node (lf 11879587985) (lf 69823350956079) (lf 1071984270166999238) (lf 3277151)) (node (lf 85837127663781805736280076) (lf 12101532530700077023240) (lf 139104127590605) (lf 17046683655)) (node (lf 15503646887) (lf 186923151433748) (lf 2072701) (lf 136351656640566)) (node (lf 12684927125) (lf 68725987057741) (lf 3162383) (lf 16643981391)))) (node (node (node (node (lf 4630814725) (lf 139652339056726) (lf 4630814725) (lf 4630814725)) (lf 1531963) (lf 53332690034775) (lf 3457315)) (node (lf 10537345173) (lf 35738356260897) (lf 136905372803303) (lf 3408241)) (node (lf 12819112095) (lf 1925325) (lf 8855513644349823500462) (lf 100066027552796)) (node (lf 128654538801323) (lf 999917878962077846) (lf 17114587327) (lf 13893107776))) (node (node (node (lf 42334217805837) (lf 136355548954736) (lf 42334217805837) (lf 42334217805837)) (lf 68723570860077) (lf 12986944728738600452128) (lf 3473729)) (node (lf 18143619751945) (lf 1613893) (lf 1630363545496281130) (lf 3375485)) (node (lf 53330676293657) (lf 15906611405) (lf 2056403) (lf 100067101294636)) (node (lf 4228259887) (lf 119311307448473) (lf 16980517057) (lf 15435874371))) (node (node (lf 1695919) (lf 12684992669) (lf 130307766132933) (lf 3178833)) (node (lf 32437673631771) (lf 56630687899719) (lf 68727060930605) (lf 12482723847)) (node (lf 55528357404677) (lf 101553901283135817486237712) (lf 16712016089) (lf 102266795671606)) (node (lf 62125695672337) (lf 14832853203) (lf 3350935) (lf 14227767375))) (node (node (lf 1269909) (lf 140200686117051) (lf 1071983720075411622) (lf 3408225)) (node (lf 121508719730843) (lf 119310502125705) (lf 9298240007368015970476) (lf 102264782405656)) (node (lf 15637733541) (lf 117112149942421) (lf 1711436585126035516) (lf 12482797626)) (node (lf 1343636) (lf 68725718556701) (lf 3326223) (lf 17046683727)))) (node (node (node (node (lf 319495) (lf 136354475212896) (lf 319495) (lf 319495)) (lf 1414163272302936090) (lf 69825498701855) (lf 3457325)) (node (lf 30238650343447) (lf 35737953509409) (lf 16712016103) (lf 3506545)) (node (lf 14966579351) (lf 128657491869900) (lf 62129856913457) (lf 109961632350236)) (node (lf 59926672416805) (lf 136903762043093) (lf 17114833121) (lf 125357211287616))) (node (node (node (lf 112710479126669) (lf 139654620758136) (lf 112710479126669) (lf 112710479126669)) (lf 68723839311901) (lf 15101304993) (lf 3178821)) (node (lf 10330428900450345598996) (lf 55530236715013) (lf 16846282987) (lf 3473789)) (node (lf 106113677910169) (lf 778319) (lf 991335) (lf 109962706092076)) (node (lf 11745452199) (lf 136904298930329) (lf 16711950529) (lf 17046683715))) (node (node (lf 5435957261) (lf 1564735) (lf 1044961022799544484) (lf 3490133)) (node (lf 102815008792731) (lf 126457663258823) (lf 68726792233005) (lf 14227767303)) (node (lf 1876133) (lf 14698586323) (lf 16980599003) (lf 12214460470)) (node (lf 12953460911) (lf 1810525) (lf 3522821) (lf 15033172047))) (node (node (lf 115459056910484) (lf 105015911309487) (lf 57731273498697) (lf 3514795)) (node (lf 8117288054694580748428) (lf 119310502109321) (lf 69826572574827) (lf 10201194520)) (node (lf 127555161342116) (lf 990910679573217476) (lf 16980598973) (lf 116560715481146)) (node (lf 105015642742935) (lf 139103053766813) (lf 3326231) (lf 125358553464916)))) (node (node (node (node (lf 40133852274697) (lf 131956697071716) (lf 40133852274697) (lf 40133852274697)) (lf 1126004373065261210) (lf 140202833862871) (lf 3211577)) (node (lf 14429659287) (lf 11806208975238779502624) (lf 136904835899593) (lf 3408249)) (node (lf 35736342749209) (lf 6241755205) (lf 13577312605488510795824) (lf 117658213859356)) (node (lf 90673421238059478307651620) (lf 123709622509721) (lf 17114800321) (lf 138551351017536))) (node (node (lf 647199) (lf 12685107373) (lf 128658297356515) (lf 3342663)) (node (lf 119307817394327) (lf 97926681079912863791333380) (lf 62129722712165) (lf 3383707)) (node (lf 106113677861009) (lf 1827023) (lf 1040471) (lf 117659287601196)) (node (lf 16040452263) (lf 9150593986187843141784) (lf 1144050660901912768) (lf 117661166649416))) (node (node (lf 10805715085) (lf 69823350956091) (lf 7449927751) (lf 3539291)) (node (lf 14698373275) (lf 44535120437257) (lf 139104127639725) (lf 15435874311)) (node (lf 56628540137507) (lf 1794259) (lf 17114816699) (lf 123157516910646)) (node (lf 12953460881) (lf 68725718605909) (lf 3227913) (lf 15435874383))) (node (node (lf 46730922074117) (lf 140200551833775) (lf 66528037642341) (lf 3457381)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 69826572574767) (lf 123155503644696)) (node (lf 1400875) (lf 990910679573102740) (lf 2089087) (lf 126456320278586)) (node (lf 12282282134) (lf 139103053717709) (lf 3490073) (lf 138552693194836))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11d409289db1066073433d49d992e217444dbc14b112525c62a989d1136e1e822e8c55311761f342e8847112e117462a988bb0f9a17444ec883293b7154c45d87cd13b312a44b849d582ce07ea4b8c53912e2203a435c1290cf721ac2a645d18aa6153434f85d10cf6111426589d493af022c39649d5925e1d324e8c55313a21dac2d589d38a7620da4e8c24d0aa607b403681ff02ce20b42d589cf8a6e20da4e6c06d03d922ee2bb85531176239441249cb890e11524e4c8cf086522ee2a988bb0906120441b85a7106527062d4881a935f15dc0f648bb935e052c45d4869869204bc17482a110d219024d7c577056a26bc2e8866f0aa6270441b855312aa20ec2d585a70b521cb438587a11066206c09283e5138f0d2421949c580f207ba4e1c9550e5927062a989bf8a6e14ec29c882d0ed626f640789bb82ce26e605481fe936f0824102870b0ed6224c41d89550ab2155c29781e7013a07f403b811101c126d60a581ee8c93192418449b3824a0a724d8c53b0ed526be33d8446912f150c4074651912e19424d6c93d0e59265e2aa85530a5a119c23585a7132d26ae25589a9877215424d3c2b50902112a4d2c25704b207f43b549a3825e02da4d0c3a50aa1267e15a836a933b14dc41649718a5a14dc29d882d12e21daa4cdc52d094611524ccc0a503f9265e0df8510932b123422a45ff8a9a02dc35386770bfd0a660ff81fb012a095c05b8299111f21a42fd41398272223a4c9c0a503fd264621c82d3091611aa4c7c1cd099e262a4c6c48d02ed262e12c856b131321ec14d4987825e2616468856a8cb71afc32d4983847a07aa4c0c04304d617b4345862492ff215c2b5497d811a0df24bdc439058a122c22b441d883a0d6c1c4497984ca0a6a4bbc35706ed25d625b853292e70764028447d92e611f439349738a9a11c423f8479090a1c8c3928717087214e429d871f0e1e25c6169896f82ce11aa23ec54d08fa1c5c23885350a6e14e429d872d0e4a1c7c387850912db0b4c0b3846c88fb1534238848308fa1c8c39284390a6a14ec396870f0a1225ae0b384688c8b027c1c545c38b861914184496983a2259e1a6852292cb0b6424c82d48227044c1e9842692c709642b6887b053d258635a86538d46194a4afc3d706f925760de817a92b713ec28d495982ae1c02323c6470611255e0a9808b03e12556129893c92a708fc10f4951844e1e124a7c819046a1d024a6c25303d9252e129883a9293194412b85d10c560a7a4a3c2a30c5617443288368928b095c132821f0ab2157c41c4943811e07b24a0c225107524fe13c81fc927b022c0f6493b8aaa155c18b43c787920f1c217493987c610ca49bc26d03f924d60b180508d67056427484548c0b1acc302493382a607740be4931850207f2497c15311ed24b6128883a9257157c111492985a60e32435c86b0545249e269856a924b095c1114923834a185c2b549218d2a1ada48fc2c508ad242e0a982491215247612481ea923719fc34a8654922b058c48a4919836a245e0878050922b09c40fc46098bb2182230bc6b70d2a185a489c1d700a12446347890f8d6619ea486c26f043d242e04381e89213174433784328ba710cc2e98670920f08dc2b9490590d60a82301c6ad0c05240e31586158d661852480c08d11d523fe42e883091fb10cc462c8c50ca12206440867a91f7054c0f748f9893e154247bc25103d523d6440860491e7054c3a148f18cf61744347852291df079c41d48ed87720ebc3fe48eb86b201da33ec6a30cf923a62cb879491cf0934472c15703d5238e12688aa91c3174c329836a91bf1fd4400859d0ff923761dc83a31015227626e889c91b702440f648d989fa13d446bc043061217a4356864691ab0fec1bc48d382ae1f0a468c87b0545233e31886758cee19d2466c54f08a20dea465c3b10aa1232621688c78d622316359866e91870d541c648c190f21a3a45fc157117b02340f748bb8aee07aa45cc559048622de0f6806f043d22d604e81fc916709340f648b189421542457c3e5025210b235ec6bf0d7922b611288ab811a07b2454c4bb087d229e35186a0914b0d6429948a38872123423448a1882610b244fc16703f611ac236843d0382144244ec4e7062d226e1ab853291330d541c448978d6617e2044c08906b20de244ac1571127021c0f7489187de15b2447c14100a122361f783669117006c05d45db808600842f386ab0bb5222604981f08c7f0d741c845ef8c7e173e02185cf0bdd221e1f5842c8caf0e943df45d58baa195a442c12f10fd220e43d829c91031acc315487f853a21f62b6887b8c5621e635986b090ef055c0f7435f86be14ca43ac3d500e60e42439c43f0a6521c603681fe90df02740ff486d853a21ae35088698d4618b2433c0e901ca00b406785c98002010c2e286ad0bd1171e00085c90b8d219634a867e8c671764319486387e60ffc18b48618d66194242fc2c908a52176126883a8b9b0c2432580010b9e173242dc22503d52166112856a90af1ac4359869e90ab010c0e985e70d561872429c24910a3054c0f5484f827a04d4028484d8926059c0bd484b8ee21df43bb8849856a0d92423c34707d210ca422c3dd081e10b2421c76308f21d92420c2c506ed20fe41f881d08f2207a41fc47f08ea209a41ec76108fe1d9241dc08703d9) (q (ReplayFast.packedGroup 6 0x1c9255cc12f07c610cc1b2831b069d2ade3be89910ee103fe07f8109085917de2fb866a956b08c44484ab38d921c5446b4ab182b22472557c6e70f6e235a556c6e10f62235a555c12b05452aa6393824f0e8d2a9e390824f0e812a9612582490e192a8e0458720954307b40f5815901161c3254fc333066e10aa54ec2ab06c91eb619983390a35122e21c848b08a91b763ed87ad0dba235a54dc35b0a65298e09289d08c6f047c14e441b8a02298c20d46358c6e18d41684a9984ea07ea54bc7ed062d2a56097829c9527049433d44e389c613b43f28316952302540fe4a8f825e19ea546c121020e17fa545c22902520a72544c015002602ea543c24d04a61c4a542c5990b62206a474c8e90f4116b654188330b5a206a541c5970b2a2052540c3330672148253fc25104a61c3253ec333066e10c253dc7ef0b321e3253cc34707c210aa18fc367063e0da253bc11f04ba0a7253ac4e90af929ce08f8109016d29c61b482bb0b8929a61d98a6894df07b4536c08b0e5529ae0fd81ff054e2732532c49514c929a624a855094cf127c532c3a10aa1298e25f844494c30f641b34a5f8a7e202a52ec55509ba15f252dc1a5033e00c40c485c30bc12966525881294af0e1c0ff40fb80de03ea055c0ab07192956341844694a704bc092872094a31d6418b4a4f90c2292a055c0ab084e0e22526c6750d2d292e03e83e506cd285e21c848908a906fe233846b037e14424fac4390c1a183c2918521097a13cc2298467055e0b3417149658822105c46b492b93ea0e420a4c185029124362d585930f411afe26589a68d5b0e3c1c6858b0a62119a355c4950f7d1a8e174836386c610ca2f7c5ab0b521e5219ac3350bde006234dc1cd0a451a16342870d044e1c4234ac48908721a4e22b84550d0f0cac1644685845208cc39846778a1a119a334c3eb02520392330c1c90982235a32fc5cf0cd519762b183d48c9b10ec299464784f224aa197c32f06560df2321c56301be087a313c55f12190b6619e896485af0cf416c42d5867a0b52156c33d05ad006619a82ad0031184e31386128bef189c2fb45e58c4e1792000c669000117ce34d85f28c7b1a6c31e46418d5a191a2e2c6ad0b8918e635686388c471ab431145f18d5a17c22f1c6ad0bc5010e35580428c6b1aac33040118c6a004230cc6350c31179e35185e68c371a8c32045eb8cee17aa305c6950c150c8e34a832283671a540d945d78d2a175a307c6950d25183634a8642895f1afc25741498d7e0522257c685095d182e34384ae8797197c1e545eb8cba0f2a191c64d064506ce30d81b28293182c0a445e78c1a05222ebc60f0291010e2f380428b9717ac02140118bae0042000c5cb0001219e11688668b9300542e449638456258a2e9c4850ba526be11989ae931f08d44c745db8026176a281c4a9142d140623a844482c30ce42804017802e05821a7c333069d0afe15582be88370ce428142d1866e106a15ec2ab057900860098020803300641684419866e106204dc0150135291613c8a44949306dc0b4450f8682143a213c33f084d14461a08510884b0cfc21245138682144a50dc1bb1435044e19f8112948f0b4c23342fd85a60bf22f6c5ed008529162af859094870bec3dd4a4181321de22e2c5c50001188635f86209233019c48c4a3f815207f251ec0ab03f928ee4f2856c947302941c7485790ae15a2345c15508b5028e0518421071d17b634585ec946f14d44d84a35865e101a519c5390a761d72518c77b0f0e104c3bc4a2f86820cf4236493583fa07ec0508934945b02740614a2b84e207ea514c16303f50f3e1e783cd0711267629a899c84e309cc13880509227077c4894a2784fe0a04028454b8a961112512c47f08891a8635086a314471ad42b64a2189a6133c40f4a1f8872119a50ec1671321283e21c8a0e943712e40c74a1981b203e250bc1e3142b00940bd463b8d3618ea509c58d03f52846013817a8bbf1a6c2ef4a0f8a12119a506c38d071e0d6c2134a0b905a15143b54909901e151c3b546b192121ac2504c37d06fe0d541df464b87d615b2184c64b0611281e046837a940b090449e4a03847e07c2500c551094a16f24ffc0bb111e0a8a4fec4bd0af927ee1aa839506f1245e0ff81fd037a245a4bfc47f099225fc2a641f983f205b40f749f993da25842b649f7845615aa4fac53108dd174e1a4854d0ba61a824f9c67f088927c648d844293df09040f542fd804e0bf24f6c3e306cd172604b85c8931708ac4c549eb856a110a4f4c24f03d5279e2b889e592c20d9a4f1c34913c1276625384a113b220ca4f0c56b13bf230429149d9899220924bec127086524862b4867f924219fa49dc4c90ad517ee35185fa90c7154c3f885550aee2004431893b0a5e0b1c4be4601811a0de22ecc5d90c0127460e682090cf517a62f48042935f08240e6886a934b14e4407499b84a625c604981ec91770d3c2e8c0430c9e1aac2f345778aa627443d085590f0e174441b89af12aa01e439685770b4e16a411481eb1066206c0a983e502521d340368367039a269432c8633053d17462a987f1127622ec3e689710ba220924b8c4e702ae266a2e8c55312e217440a589d9136227760ff89db80da07ba4ecc55313b21c2c4b885d1029627443d0853b0ed6059c4aa81eb11ee20b439682250e9a) (ReplayFast.packedGroup 6 0x13243be499786f20f5c2b6496583de07b40a58225088a253633f8572918b052c45e48698ad6099444146c3812207ba351c2af088505c60b880c88d230e943ba85b70b3e2c9c235468b846a0a6a339c349086119b6036838c8c7b233c218446b871e283408c8a3c84030804345877e8787292c462842c86db0b5c1d082ac840308042c985a70b561db41b68771092a15441dc86ef040618f43a782ef02ce05ec0fd81ff036a0454142436d8b561db42d3859304022cb42a782db0aea18f43778775132e0db43be83c3125a1cc21b6c4390a9e164c2d38467037e12c4235845306da14ca1e1c5a70f0212041e1463d8eea080c587457585aa0e1c1d286ef04061d3c274c16703fd11ae21c830f09ba217a1e1c5a70f0216ac3b681cd0b521dec1a485930996148c34886970cea0f0c3bb82b515810f0e3bd83b1072e1bbc518812f08610d8e02185e100610ba614281fc84d327340ff42018b261e1c2d387810b561db42d4877b166e0ba41e1820106c609a420b812308d62a44218446b8cda19e435e86330b0a145c150420185d22cdc2a785a90b561db42d385930f0e1e043bd834708d628c41d283a1072e1bbc3b88777025e120423d83e10efa1dfc219843909d219e410087310c660734150446b8b521dec2d38781068e2cdc2d5876d08d629e42188777025e2c7a235c2e9166e153c2d385930f0e1e042ba8777072e0eb43b882d5090211ec3be877f087219cc23545758cde218459b85a90b4e1e043bd8b11063e1dc403c83b90dde292c4a6871087870ba459b854f0b5216ac3b685a70b261e1c3c0877b0786104454885750cde14fc430877907420e5c3b88777090211ec1ec877d0efe0d9421c8b0b055e114a2bac431085604bc1ec8b2086c72cdc2c987870d460ba459b854f0b5216ac3b685a70b261e1c3c0877b0692120423d877d0efe10e41b184f70aea13a439881cd0a7e1de41d282010dde04bc31e44e989d227d231ec2a115fe147a2bac4bd0986285c0aa873086c71dfc3be84390ef60d2416d87870d9e1dbc3b986490c8218f43618a3108260e941cb80190dde1ddc097820106c6259427f81c910d215d43174363825e0d240e8801f054218b431885fb0c3619d405e836305c9080612b82650e9e059c100838708d51b0e3be84390d9e1dcc36185e90262074421886790c6619cc150846b04ae099416a874f070e0802361c77d04ce13fc0e485850d8615d6307851f097a055c50b42e9966e153c2d485ab0eda169c2c987870f021dec2ba82e9025e1bbc1d28b1c96230f841588a79118a0d92174c2e915230d24351c6a30ee10ba621886710c360ba427984fb0efe19cc234846d08720b343be86a30ee20b541718397056a1dda351c3a1163919ce0b3860d8a821d3a174c4310cf219cc30786710c36176433686bd0b0a148412b826503861d3c306801b05d21dc41dc86ef152202ea174c2e90b061ddc1cb8b1c8c1b05ec0b38b328b070abc15a860d0ef915d659b854f0b52164c51883a1072e1dc43bb8583055e0ad43be868b0efe10e42298b0b0aea2a6a345c5930a7a1e1a306c5210a36073425e868b0e61160e2d4877b0b4e1e042c98787166e28c41d08771072e1ddc2d5876d074a1bbc097854f0b0614f43b9876f0d9e1a8c1a4841708261dfc306862f0ce610cc1f08869066a2594171861b0d22148428d81cd097a12fc398877d13eb055450b486984ce0724150460d8c1a183c171852103920cd2351c349082e104c27d84ff09ee0cd44b283e1056210cc58882e28b070d2409781d1003e1a8c29084fb0b061dfc15088690c5e0ad44fa877c8d471a6434886970bb2186c33a86a301792cde2c985510f0e2cd624b8b338a7a1dfa598c35506ed2cbe2a08786965b125c2a84b2b887a14ca594c3f306f12c9e25582ac964b24bc398451d89961472591c86106cd23f61a4807d024e0f9447e4b218eee2c7e1d886ee9237110c48d8364963b14fc3bc4b1b8ef2125c58cc5430efd194609283670ca202da58bc361109529361f2834902522932531c68514c52c561aa85329627049c05b437388b60dcc2a84a4d886629342914b118c1a19ca587c89f0e9d2c361bc832905952c2e3ba889c9613098c091829c95bf08ac56f4b0789561542582c1cd099e2c0e14f8b018a462bfe307862e93cb01f41f789e515692bf60e684cf053e2bee43d856a95f32b343994af7872e22620dbc1b7031d2bd606c821e92e7078c4b94ae9892e20ac574859d0a7a20e2579c153047e07aa578c22510a12bbe07280e9020600cc576c5e30bd12bae31e864895d301f440c812707ca129c25584a110621f2c411834911fb23f44cf4ae7858a115c298837a91a323442b94ae584961c42571c56b11821472570c5fb0ce12b7e1128237127a1c4256ec8650d6e15aa56dc56b1182146a470c07d07de238455a4ad98d6a194c1f1853f06ce292c396807915af092c0f640b98ca202e256acaa7154607b2569cabf0ad91a1e50b868708ad2a865528aa095a324f43864acf87c623842b44acd849e24f2565cab5118e2b1a564c34d025a24e208ec0cf023a0392563c349024e24e246cc5230a3a0d341a388d895870f8c2b486b50cfa2b0a562c3e3069215a4174861b0d692b0e0f5814b08892b0633e8442910b0f8c44248e191c21ad255fc6b5157b194c1b24abb8116))) (q (q (ReplayFast.packedGroup 6 0x2c7c0908b370ef20ac43a78b410eda2c842fc80bd025e1dec2ce8b2e96430cd43b882010f0a243c5a2877b073a15444fa8b2096832c7c09082010f0a16dc3bd8b41017a17e45a2c86113d92d0658f8b35824e2cf438840b981722b3c100878513da16dc3bd4acf959e2c7a090c77702421dec2ce860c88570ea42154121885204843b68b35166e1de259ac397158215442cf8497055a2cd2090c429163e04bc560877102421de4434c3971681048658f82010f0a2b7c097812105621d3c367876f0ee6026405d85f90bf621e43168671053a09943c3859b0f020744339856b081e1982425c1d10cc31334330412190d21dec4258b370ef20e843b883970eee0ac43a78b1f012e048405d85fb0ce208043c283e3167210cc20b83490f0e2d0e2cd878090972c7c434877b02422cdc3bc82b10e9e025c100878511622d043bb83e3017617e4583886110952d063bd82010f0a2b042a88497094e0ab43c08b350b062c5e2cf8b1690d32cdc3bc8b41073a16dc2d9859d0eda1e043c382b10e9e08043c288b115be1df4264886896832c7c08f85b70ed92cfe1ed83e70c812cf6125893c8d5b0b4c3564b3b825e2ce61f1842c8ba32ae420a85d0966f0ac42a3874e966b0d541cb8af7118619b408b8379079a109a599c2010f0a1ddc4428b1e91ab024c46a4b2380fe1712590c47109421df44f58445118a1dda4fac2010f0a129c25089f50f0118363c382b10c192c7e37782b10e9e151c2a287790efe2c761d28b2c96370f6c2b6495b90c20d92460c5691182256a58cc29b05462c24130813111ad2c5e56f876c962312242a84b0f882a103c46b4b0b87d6277e4ef857293e30ad424082db099211041b083e313e2212a567c07900fa2b5c3884ac5855e0df2560c4ab13f1299e260856a946319842b549f9875a1542464c3e313f113fe464856c859f0d2423d895a856308043c284ff0eda167c15883810b6e28c43bd85b50f020b3c3778a67158215a42b583eb07c6089438889710eed2b0635c8ad90cea1ddc04681ed04961c44550c127110d299e1008785099e13243988ab10ef913fe27f8a6703fd29e61f78a3a89ff13fc533c1670efe150c15844ff859e1bbc158838109fe0a240fd80a70a4218fc58c488191020a7a31fc49708d914862c681c1050913fe100878515be1dd416b82d505b2059c5348b0705de07ec0ff817b02f21dec1d68257022a070c0a98157025e1ddc4b9829f0e6228841f184218c5621e42b942b1859e1bbc10087850ef20ac43c085b50b661db43bd8adf025e108427f84a70aa20e5c3bb83e30ada1ae433a842d081a14842bac0a90c7d14862ba836c89ff08043c282b10f02166c3c385b50eda0b3c37785b30ef604bc56f877909fe0e5c3bb851787c622142b686b90cea160421644ff85622b043c0442185621e043bc83a1094a1542158c42105621dda059c4c9056a120456780b3158910863bc84210eda167c3c3839708572cd42a842b18ef20ac419a877088232c8c33742b18ef210843b685b70ef6167c3c382b1044a10ac3be84110386128429e8b0a885708043c284c909022b0a208c77908421db42db877b069208043c283e308221df4264848113be15a2208c77908421db42db877b069208043c283e3082215a435b860f0a46147c2508516882310843b682010f0a133c5588730856308043c2877908421db42db877b07c6167c3c382cf0dde1b3c3b787730ada1adc35c860f0cea2b2415883350ee20d24219842b09ee0484208877d0942299c25e84cd0982133c46b873109fe05542908a1708f61dfa533c4f70efa278428f851788f613cc3bf843912d513de264848113c10cd61d08b0685631de4210876d04021e142db877b07c6167c3c3856d0d6a19f40e182b10efa2ccc10087850992125c0b3855102ee0e840a589a70ee10ac60e182cf0dde1de4210876d04021e142db877b07c6167c3c3856d0d7219d456486b70c1e1ad430d86cf0ede1dcc2508a670ee20d245638433085604842088a7915422c3c29e84f70a2e0cd446b82b105c52c3e28d847b16171dfc0b3815702ed2a860e38aa094f308043c284bd099e1cc40aa853d142e1dfa210c42114f21a443bd4a79884208043c28adf059e1bbc2a8812f04021e141d083970ee21ddc1a483e312722836337896f90f215b2348c39d0aa11086100878515be0b3c377854f08421e1c2ce877b025e125c2c1c47104021e1425584a10ee20ab43be84c90b061ddc44c8355081a19cc337890f10f2110c2b982af07ae0dda2c1c4c9069227ac49c86750d0110862a7857f04020a2428a85bd095602a421044618ad619fc4f5442185121082167c2cf0b6e16741db8551095629e4167859d0d210b3e23083a50ef20b3c3b6859f0d210b3e10087850ef611841d88777074a1de41dc82d50a9e2b7c506859b0f021dc41a483e30ada1ad435b861b0ca6183c58b8365059e0b842c184f30a86287c3bf42cf86920b3c3bf843912dd0b3e23d82cf05cd28363bc86918a7e1e1a230c7750aa22c2c052849708c21e042cd84a5055a11aa230c5511616118424b82010a2a16f459380a5141a0e3a230c0a50eea167c235869108c207fa585cb1b0aa1231e2b488c708552b0625385509523123c2a84a798ef20294210ca79071e10840fe81ff037a0a1253cc497055928362c781fc93eb) (ReplayFast.packedGroup 6 0x2d8e2e28187095d06660cc87411022134c0f6807915460fbc5b1419983322db45b8cb1f03d92dbe0dc818e96db0a543998b6b84722da60f6808b0e2506662cf81ed00f227b4464819916cf1d3411c89d696cb20043f9871d0e7a104c09383eb047213fa0ccc6530d6a0f8c29f856d0ad2066439f4b638472279a1e1c41307ca049c1e14b61901a2d7e2a38768962f2cf43954a5794ae1c2c58b859b0e092c5e1538a570e162c5c2cf86f096bb13245ab4b5b8a821bb25abc47308892c5e0e681530dd523de29f86fc8823104421642a7854e0cd437e88f70b3e2c9a47bc2a7160e0ecc37f83ad0df62c5c38286f1052a073437581ef11ee01e45a9c8c90e112cde37e8b278a7e1c2a58bc2a70b361c2c52bc53f066a1bf2153c2a7158212ac0e1817714ae15441d98b3716922c5c2cd85a71002206c3d08b2710712c5e3cd87e51066080c58b87649693167c2da8832966f12ac0e1855107660cd41538ac102ee2d245a98b57166e2cd45acc7950b6a205259bcb370f3d2d5e3c88b558b6a1fea5a9c2030a7e1d740b38b518a7a201a5a7caa303dd2d3653681ee9693169c597c53f10110a9e2558515165e15fc1538b33066a23dc5a48b4b8a7e1e4a5a4c1cd156f14fc39f42a7965e2b042d58b37066a16dc0f581ef04920a9c03681fd0a8215fc55b84cf0e5d2cde2d58335141d2cbe2558b2f166e16ac41c8ac110022d1e0f58b43849608f43968b4193ca020a59bc5150f4207343a681eb04a22cce2a883b30b792cbe25581c302ee295c2ce85930b3e2b045978b330f221e543cf8b3583d607bc1128b1e96670a5410181cd162e1d6c3af87690e5e2bcc04189e511921c3c03c824f03d12c5e0b18a27162d2cbe3e8878f0fda1f64593c29503de2c7e03c88c8962f2a6c0284ab78eba1d7c3b4875b07c62b642b44a9b814e07f2330c08d0eb515be0e880e50ade03443304a6b8e5e07343b24a698956009c0be4a57895627c6012817c92eb05dc03281788a230fac27f41c183f607042c681ff00ea27c44ba851093e310f40fd858d0a2121a60b38a570c7d1b160b381fb04ae07fc08a84970aa228bc03680a9013a07bc0f68a6b02ae054c112896d12d605ec4cb863f113e13cc29085b30b4e21a438987950f421e7c3c984130d8a16124cbc2ef05a921a624b816703fe28bc04e80a914d607ec03681ef02a607b44b6896b02f608940ab814b022a154413b824300a2009416a889f0b660eec43489f10e16206c412874d10721f3409383eb09a625944cb857293e327c4507c53f101927c629f880510061bf439f87bf09a604bc1f5892712ca265e35a86b90cfa19d422482dd08651b1636086c510f219d44cb89270ada0fac3a049978e02204440281270826221a4b6c59304f209524b5c16703f607fc08a8973036a01b40f680a9092e227c14282d5048629a42de489d8e360c5a434c4a70b361df62a8872d072e1dc629f871e8edf1fa444e46b18f0e08c439646498aba2a6a116c22d042918364f989268be7032c08680c68be3141421e8a4683c307840bb448781061e0c23885370a7214ec29a877f0ef21d3c3c383db0f02142424384390efa120c4b68770890f11c44b543db82ce020c3c1848508fe2ada158c22512ad08062438a0e81070ac43a78b1f0106080c306876c81731ac42b9408385621d3c2a082010f0a1e1c58b878701061e1c2cf876c810727c43b9876f0d9e08043c282b10e9e17cc05c8059163e04bc0e1801b01060f6c130826303a617a435d86b90bc6182433a859b0f020734398815313d205f438884ab07d61dc4074801d108e00ca1edc2010f0a2c7c097842905621d3c14e85470c561de45a288690eed020e05c8005163e04bc2f9805905621d3c367877307b61aec35c86330cea2c2414e82610bd2176c041843306922d0a041c5f101720014100878507c60fac041461d86aa0e5c1bc43db80f208043c282b10e9e19243bb85470ef20d541cb899683a7098413185cf008618742b683db07ce28c418481d313eb131c2b54649840229043c245f384021e14593862b10f216743bd85f314821dda2f9c2010f0a16743bd8b1f025e2c9c31886750c5a17ec315887901720ac43a7876f0ee60d844fa8397075a1de43b88099003a02dc5a1812f14ce0d243398433081e0fac1f386490be6020a4fac59d0ef61544100878508e2129c4fa84ab0f0227841a48770964f2c7c21589f18b3a1dea215c12f054502e610087850c1a1db456f80b9166e1de42158b2f0eed10ae05c859d08561e1a2c1c497164d02e610087850c1a1db456f80b9163e0ac43a7877b025e0a8c31685fb13e208043c2860d0eda1dec58f812f15be02e45678777072e2ccc24b84a70b061e02599c2010f0a2c7c05c860d0eda2b7c3bd8acf0eee2c861cb8550959f04bc151862b10f229061f1856c93e3290405d460d8b3e1832090c3a1005102e6100878513e22b7c3b6822502422b3c05c87790b6e0cd43bd877107c62c844cf88e50ef92c8658f812104021e144f88adf0eda16dc3bd8acf0cb2176459a80bc81730484100878513e22b7c3b68acf163e0ac43a78099017127c659b877902420cd45908079159e1db4597877b13e221dc3be49f184021e143b8836105621d3c4f88b330f0209942cd8786965f0cd43b882010f0a0e742a888b108e227d4230877c9643)) (q (ReplayFast.packedGroup 6 0x6d612986c516a102c610180570332130c2c980b10bfa1da45dc8a9d025e164c144851503222eec0a5815710462e9c0f68225177a0904041865514fa038c0c887b50fd61fb409784ab0512059c5c281c103fe07ec23681b51232079404a807304ae0b34029806101ee0a7c1eb86290c560d9c1b2865b0c2a01fc15c8383081e296a32ac6590caa18cc432829f16ae095c5dfc9d510552ef639586c5149620ac32a886516ad2e9e045806d0e5607f41198257174d2ee626185930bfa080c3b4828900ae2ee40c884cb1046055c5ddc1eb03de022c4b6c06d12da07f25dcc4c30b2617f41018769153b1d2c0a981eb049e1b1453ec543105517f6058820300ae06642fe8a7d09922a743a18157166929f653e8237176d29f60cc8057040602c42fe8a7d044a2ed656f8b4195e62b4253ec19901620f8c09785730d761ad435c86330ca619d414f83651272095c157834314fa2a760a98b3494fb066402b8203095602c42fe83350e5e2cd40fd816702da0b5c17d45fd87c604bc2678235176e15cc35a86b90ca619f433a8a9d13da0d945648a7d12722cec03c807f0636103c2fe808303de052c0ab8b41175b09040f64b418e1e1b143928b570e4517f61f18235099e15cc35d861914b6052c59a40b18986164c2ce82030512015c28a8199175a1d7c3ec8819044a2d040c884cf176e1c842fe8bb50d76204c3198167170a07fc0fd81b512320794045807304ae018414f80f701620f5c51d4bb780fa0fbc4f34bb58bfa1ad433e8bb1169e2ece0a5815716ae20425d8c07d14f12d063a08aa715e62d022fec56d0ad60fbc2678ad48987080c14480570a2a066425584c30bfa2eb45838b330766094c3af86c5175f14f44094bad960e0ecc3af81eb03da052c0ab8153154620443a080e3024a08cc03684cb0d8a07f44098257129322045ab45fd903617461d98b0689870a2402b8515033212ac16d812f0a7e2dcc59984c303d607b40a9874d011601b439681fd149608cc4a444c38fde04bc112824304a60944041872d0d8a1d3403e83e5105a2e9c12b825d04b607f404a84c30c0e18142fd86530cde02d41b5843300121742261c7ef01ca03a40688211005600bc0168aaf0bb613d4261860b0bfa02d25d3c12f053e293e527862a974b24f43624b8b8ab2090c10f4a5792aa1c3a133c93d0e1d015e1338057057714fc5bf405784ce066415d8bab14ae1c1437087e31066167456088150ff604bc1f18b350296055c0a9881f00ae1d1a5b6c06d03f9295e15d8bab04ce06642d9859b0e16206c5608801166a0f8c09786e70fde052c0ab8153104a1d3402bc4d3046a15cc35d86b50d7218cc30c86530cea0a7c0d2819f13da292c1b28b39086606c402b807f057210541b14417844a24f215dc53f04cd0a5611a892684cf0cd40cc84ab0dfa2db4404831d0b66169c5608803101a1fcc09783e304ce20140ab81eb03de089403c856d168a1ad431585f90ca60a7c1b58257055e07f422d80950a4e02d400d817c84cf0cd440485a7101a16cc40183e30b36203c5b6812f0fa60b6c14a81eb03de089403c856d09fe2d1435a84170c5617e43378653053e10cc1b5825704ce0aec0fe8095016a174602d85da863b080c153c3350eb90a560a9814b05b62b0419a880316da1fcc39f86d90fa604bc11a83e309a6249c27f89230d761ae420b86330cea0a7c219826700ae0c7445d419989560b6c1538a5703322b042a8815702a60cd41d98b8b0ba2200c5b688090fe6201439f86d90fa60a5414b85a70b3607140e5880d101e249c1f184ff0d6a1ae420b86530cea2ae22e8c1570ba2207c2cd853f1049174625585510766054c56081c305b62e9429f8b7f052a0a5c5d585d10b36150c5d34ab98086193c55c45d18e9a1fbc373880109a607140e583e30ae61ad435c86530cea174459c4bab9752169c2cd8838975320c42c98832974f2e144134ba5902a166c29f881a9717066419a82a702a6070c28a8b8517162e6c5c685430f26073439f4ba3973e07345d0c90d0f3d2e7e3a585930e992e763c881cd0e792e6e2cf85ab1723283c41c4b8b8386066428a8b85095615441d98335054e054c0ab8ac102962e2c2cf8b91104a2e6629f88049723167c0e18515170a12ac2a883b3066a2b045c88b93172f20045cac53f0fe52e4e49083e307de1c845518ad69723167c4168b8f8a7e201a5c5cb8917162e363cc81cd0e892e2e264847316ba1a0433e85d50d6a2e2c3c8879507c627b403c89649717132414a81cd0ae61d041f1873c97131e5c0e68742924313244908b5c970f132456e8b5c945705ec0128a2a970b12ac2a8816702f60bbc5c1c1c108d92e065c085b50b5620c25c0c79b0b4e1e7a5bfcb490f422df62cd879a96f716cc2db879a96f3209c2da879896db1e4c2da88088333295c0cc8b6d04062b043ad4b6d83320a9c0a984ab14ae2db45608b778f2216ac3ff4b6d8ace2db42ce85b30b6e2cca5b6c551075a0e843c887f50b3e2cf45b2419989561544153815314ae0ecc1d0819916da080c53585a70ed12db65b085ab0f2614fc48645ef8bde20620ccc15302ae06645b68b770ebe080c3ca824b047a2d043904b7782a62b6429f8b730b3629ac5bac5470ea129ae1018a6a96e71e84101876a95b30f8c112859f15b215b25b6c75d04061e4c2cf8541101d) (ReplayFast.packedGroup 6 0x1d6c101879091a704bc1a48b02913710fc44d47ad905615143b44661844a187e03c81ec852f25344f540b380ae164c2cf859b0b3a02cc37a87090de21c1437f82970e02055c30f88650dd1187e2c7834907d604a45068432852f163c02b86f50692120426482970df602e4374809303da093c37584f7839a13da2c7cadf046a2bcc37540b987d604a405c429786920f8c4ef8573052e1ae433a89388b130dec1bc82af07ae0e164a6844285172c341bd40b38516015c05983850b1207bc24b84a108e2164c2c7808d0ffe2ba45a6458f855a07bc0f5861f0b1e08942ce8af3049e020c33088110e462b2c04687f68cc31674264866110261c94334c34914251986264856b0d6a19f42ce859f13d619a41a48a130e26294c3304669811a1fd2330c4c90ad61ad433e844305660aac4f586b70c1e1eb435c8675069225a456d8a130ce613d427e871d0d9210345878af70e3d187e0f7807903d608942ce859f0f721e2c36987a30f821f143e1812f0992163c0c88af3049e020c38b864b07d61aec35a86b70c1219f4307866901d20474221896901a20c8400688d900660724576458f83de07ac2cf886512d9162624b84a10b3a167c2c9857f029605bc0a981ff03f6095c03681ed044a234a1c2c497094211c42ce859b0afe2eac40a87c7103e0e140b7815303fe1d1c03684d30b1225941f187fa870b15fc5d584a10b36207c24b88270b3a20540f7885b011a1fec1f186f3144502ce1458497094216742cd859f0b2615fc0598b7f04061d92059c9db00ae1b444f080b30406216c3af89f30ec102ce02b86d10f2a1e5c1a484c903d60894509871301661e4404981ee851716742cd859f0b26015c1c2858f0da2276c14586610f2a07bc03c808d0f22187c3378ac710ca1c4a330c2030ebe0d240f780790cc204bc49c8b450cdd27ce26483490406284c3878865811607ba145c0570da2052c0ab815313e6080c535886505161d7c3b08a7d869213da4f9c7970e66132424089e313e615aa509c12707d602e24f0c15302ae052c02b86d113c21e643cb87331246278e1128b6a93c3080c535875f0ec21d8c1a484c9090223c45ae49db8ed2080c3cf492382962e1a490ca050e252196101875f0ec21cbc1a4812f090208d458246d18f16080c3aa458f8aa216742cf85930afe24840a5815702a6163c0ff81fb04ae219405481ed05aa089436888d391a62e8c3cf87cb103220ac4118b9f025e0a7c1a4847b09962c022c7c59d02ce0db449183bb01520d740fe858f0721248e2c98167072e22ac11289231056257e2a1880c9247059c0a98157029616742cf88d39246234c5c387c49247248c4088743103a2e241a484cf129311ec4f0492389922e1c2408813171a278a490c55110ca07ba0f2c17712ea079248cc16304fe07ea432c59d011a01c4036808b077607f4362858f06da0e421c2c5510b3a166c2bf805717562dfc40a82030eca0e1440f815703de01e404683bb0ff62d143378b3b081a02a41ae808b07221b141b643858b3615441c287fb072e0b5440486d10a86209a2c4c59b0f8e209c23b857f175611040fd808d06b216240f7853302a610fc3a3830f09a60b2c4af8964870b166c3e3859d102a15fc5bf8bab06c20eec1c2882702ce284c434438587c6166c22e86f30d6a19c459d840d070a2b7c2b646f388ee0ad4329867d133e111c03c89b48da3166c0b38b82870b157c13c8a4503f607f40b183850a1e12d4299461f87c6218443c899f06d615a43cb82af097a133c22d81550e65185e267856a8bfb0abc2f7c34300360bea208c16708d208360fd81ff036b045429040b1814e24c202bc33501621bf402b8b26833304a41f2841080af0cd405886fd00ae066456086fb0b3a164c37f8709036a151c376420b938a27b20dac54903e6083430f820b036a24f2105c3e30d8a1c0c59a814b02ae248438041b5844a0f8c37986c7049e09043758083099e15c459a86bb0d6a052c30c86531246067c1b2800d030a1712058c057033212ac2a480b110ca07cc2a8820b15820ecc30f81b5121a17bc2cf8919107117be3c486d117421e443ca83e312920894464807900fa2c8c0f787130296055c0a982410f2e1ccc04184c9030a15c430b819e836b02c419a8b4b01622194255855107662b0419a85ab036a089412586c50bde2e545078ad916a117be3fa85ef17621c820dac4ab10ca15fc2a883b300ae0cd40f588e50296054c49e86c5173606d42fe8813172620422fec53f07c617f44034865816221944ed8ba10b3e16ac41c49db90ca02c419a8ac1123225ae5ba8792929307ac0a98733127a2dc411c87129233167c2db880110362d0c5a3815316e22d9c0f64865866a0c762a0853f0eb906d61d68b650fe902c602b8335040602c40da8ac1160e1d6c1d987f5025e2b0418e85430ff119560ab89da898713cc28f431d95821f44144851502ce1b145c281fb159a25ac49e82570e7a164c1128afd0ffd06d656087f28163015c19a819901620c7458383b3100604bc2618225036a203432a81670d8a07ec127825715fa1cfa32ac335160e0ecc401812f098606d440683e3044a201c2fe81ef00f22d14315829f04ae2db22fec14b02ae248440241b58b2606d440744c383da07ac0a5815702a6201439f806d127a132c0fe871f0d8a095c1198949100d)))) (q (q (ReplayFast.packedGroup 6 0x14d43f44ad78fd22ebc3f24a8b82a607a2271c14b03d111be19e83410a5a11ba26dc09315ad080625e87e50622080427184db17121fa442882250ad61aec31984a70b6a1e3c2cd87f10b661f64188831306162bcc1278775113a097c29f8a8b0faa26840894a43855e290a5c4c7e504d22e245d54bbb809e05a25dcc45d02d109a629b853b04d1149e0e588d684d31f840b3875884031f9413487e90a4e1f7419e85350fe208045d5452786260c2c220852709e12ebe2498bab8a6e1f82293c5950a6a1fc2134c2690fca149c2d387ec8a4f0c4c185856709e2129c5d3804f0a4e05a25d3c33d0682287a293c59b0fe20cf419f85750a7e1f52134c7e506260c2c13484f102ae0c4c18584f1093a149a5d1c20905352e6e12b8259160a1642293c52702ed2e4e32081c5039617a25c8c20515f509a63f28b890fc209a42a2875884d315e41344a45948a1d625c4c493145d2bee57d8978970b124c0b38a2e91e312041a488f09707164c3f84b75964227e416a4b71953a099c0284b6f87660e7416a4b6d846a0f8c4684b6b904220bc264883496cf13242254b65874a0ee416a4b5b8dce167436d4b598f4216743ca4b51906e2d1e40b85a1105d2d0e412859b103d215e42b854c964f0f8c1b5429789a60a5a26cc4d908a919161ae86448beb17b42fa809a89a313441f385729627023c5d6465d894a27e2272c3550cda0a2a26dc4e509b62a5a06ec0dd0cb92c3e01180c28ca301f43284a638322298a57ec23515f91bce24b86f2960b157c2ad855d144515be114856e9463074451841d3851a074a46cca8111b1298e0718a6295db0aac5764b01866e2c3a4f1c23513c502e611b80b8955f1fbc5574aad8fc62ab2559c71915652a16118864a8c87158c3214a6b88ee27aa0ecc0ad03b1272e21c89ca94572dec5ac45f1892217c2271c4df09c523a654288e88cef10f433b4a238eea0c5a50cc7e9062d1e0e0418782848b091450c49e180f201f40f6824b0e5919461f7865093b70b141bd496d81322c4a4a6c7f1062d24e63fe835510151b4623b84448c87037c18a864316de08820efc1df13e109b613681fa8d0f1a1c0ef81d704ed0bb61c882ed07151a1e0b384991455144e43c856889c310e423381bf061e12c442f427784e228f4028426782c609dc0fd420d82962d720ecc0570166044c0ec80b316e6082e2a0875083b307645b986d10406083413385bd129a295c2708a23090224bc535872f099608cc10544e183d615e450b851284cf1b442d489db10b6099c51184e112720ea4588851289c312841b084e10a2714f44f044e188721a1a133c203090213242b5853d0d6a1d8c33e84970aa20ea44f58938841b080c0ec814b02ae054c5118a6b0e5e12042658267041625342d489db124e2e1c35a87630cfa125c4d38551075224e2105c20303b22dcc21488d30b7a097c52b8083149a090c455893883b31d94101879a822702cc02b84a70b6a169c2d9820b02261b445b989db129a144c49c81d9144625b4112893d03d608340a9823704721cca0ecc4a702ae138458081d892db0f8c2b688a58d6a159632988488a272c8429f896c841b1c3c10187128227044c10585b30b6a129c05980570aa20eec2d38b9105aa129c2d985a7011a07bc0f6815702a608942898241041a1594186835707ea0b2c1be45658aca0f5c5828b27025e229427f841316a122963e688250e9a22944164b278f161e5c39988a50f312c163e088110e82204c452c4d3113711dc4b2456591362c142b288a4960b0c3c165899f86b20df244dc531087e0df418782ca841b059c106846c8a27129c362825506b2226c4cf837d05960c3c19583250a25267e4cf840a91370c542b1889a933f0c3c19783270a2710fc299821b03f6058c0b585130a55044e25380b31642044c40080a903fe059c360c53d0ff1044e2d380b3022620e435ec0a903fe059c174c53d1055044e10585b30b6a02cc02b82e90f42206c1ae80a903fe059c1568575081a044c59d80770cde01e45a242e985d2161612b8a3e85d3015c17480a903fe059c29e87c485d316cc2da80b30b0a0ba41f78721154607b412084b786ba02a40ff81fd00ee058c088828485d3169c2d985850a2a2d6402b80b30b6a0ba44a784a70ada1abc35e84b709e61bcc5d742e9894e24cc0ee815315e605dc01481630152011417445858b6a0f8c2c286c110c221e42b6822507c607ac0f6815702a601e44cf8797046a1d0a2c2c5b3094e14540598057096e13cc379835d01520ab41c8840d022601dc29e807916f2066455d44b7894e02cc02b8585081a12dc37982ad0ae92b1e4ba8ac690d307bc42d8bb1157512de4dd89b902c6144c25b84b506ba14ca379c8690aa10d2e1a581310865082e58280b30e16169c38485b50de2015c2c784a70aa2169c38485b30dfe1bd429f86fd072e1bec1f1856d0d6a194c379820a961b01e44f646f382ae1c0405486f303fe059c3814b0581662c0e5ad870a89c3129c2a88157142e10e429284e108ae119c16a8397059107660be81d902f12c062538029008e05a44ba4267844a08cc1334aed85660adc2e64ad98f1e1be41018758958f00a40bc41d983b205a254ec1ff022a07ea511c79704061d82506c543101127ce49181ee93c31e64101876292db1e4c101875c929b1d7c10187949273) (q (ReplayFast.packedGroup 6 0x9643c14a998046014253cc26103920a6a522c13b00a1290e2cd859d102928be28d884c944f15743f44a2380a211bc51e434188de0d02505c64d0fd127ce21285909213282c21ac53d0a821d8a105c20b0f410e3e18e890882e30edc4e080a5066a1544156838f086a05c44c949c182ce264a4d0cb4b0f411f463e889798a7a2e3a4b9c70b0a7a1c0a49ac167153124ae249850908d9245e51b88369227042c4c0491187ee1014528445989ba1162460c89d0a6e227e29c8806913b202c2a18828912f095c2c8484f8ab61932420c37905d60df23f8c4390a650ffe1ff83168fdb1fb440f84830f8d1fb6242847f0f85051e1b0814704c90c2e2ad85070b2104362ae87e908ad03e61c4866d0cee108c185837880bf03e407e810d00be05123f4c2c7062d1f862af85328fbb02cc3e847d989561f323eac7bb16b11f4644b882c82ab10e40aa84568f7716dc2cf881a8f4b1e944e088388f4b164c3c7c59d10311dd640085930ffd1d660e6842a8e771d542a387be8e371d8437cc54710091b564098543100518f6097863d05391a1e2a3880885cb0b4c33b40af815e0b9230ec4bd099e285c0aa874084df0d54137400180022dc2308c0010d0d1606000891284ef000413b446b800211aa28dc00112e50c5e000831684e30004138446f8002289a1a0c00112690cfe00089168273000409c433d8002227a028c00100a10cee000884e8627151c406431187e60c2e1ff8a1885931204154c4c915b50a0e458881c84df0e5442040dd86b60372134c4ff0ada160444142658ffe1cac20083f5152d051e20183f307fe2272026c80d0c3a1ffa007c829094e209a000c0010fd2013429e85410fc22b5c3ac400180021fb452285350a762f040a387750fe21d6423886f90b321e3c104800f0a99091e1238af48403125c465404f94d6244428d404d80022e0c3f640098012176a007c2010f1e00043f6892f0e7607343548633041e089c026800f0fe2165c3ec8129025e1c6c4a586f8809b013c026857f0a7a0a144ea87e082f3081412c829a801f00043f6800f053d05a609789d0809304c40e882a2801f095c12f89a10fe1000602487f1001e1fa4000878f067e0d0413485370a761f843ac846f1445054611e883a828f09a429b85390a761f843ea8759014a24aa090c359051501260078b888053055c432400f809214f4014822500021e3c007822f10a21cea060c34908f60f8c46040498fc200043c7859f0fe22b5c2a08758805300a43ee820109920cf419d83410092052c06087e10c7e125c0b6856b0d6a19f422284490902290a060c14b00521f745c38200809300a43ee8201099200043c7804908e2125c25587e10f7603043f884fb15b60d242db87d8818300042cf878e809300043c7859f0fe2154402481eb03de0aa40be853f018204843ea402980021e3c164859f0fc214f43f8400f84de1fc2000c20112f200a43ee84c90ad61aec319820100021cec0e689790fa21d6414482650622021c56c400192f205a43f487d10eb20a2419e804f009a0cfc1a08af3050600043f0849708ce14b4189400192f21f443ac8af30eea096401487dd040213242b586af0c42084c35a867d03221e9436a847316ba110c0078147000218440a8416992f20c2a014c2890ace080428a804f009a012419f834113e612844bc87d104ca055c2a8816915e60a0c5178179018200a459982f70b2214b422b4a2f85922eea0b4c2c90942080428a804f02d207924bcc97915bd27ce3f48a2f0eea27cc3ac87d112f308d44bc4a2f84560c2a4f9c53b0fd125e6579873a862325e414d8b9b0fe10c2e3e88bc284cb0c2c132804d0fa2013c14482830eb20cfc1a08311062716442a087f0862308043e887590a761fa419e83410a5a07bc0a58b870fc2125c233426584ca0c2e43b87dc84cb08040f78a2f040213242b586bb0c661f443ac831106260c2c0f68af304821cec44e81cd04ca1fc45cd8afd053604a410287d90b3a1fa2132c201039a13243e887590512099457d8b9115fa2b643f48129092e15441db87d88fa327cc3ee815703de0c44189830b10ca227403c808d14f21f424eec15713b928be49187e093e708044f98a2f0fc22e1c29e814b0fe214dc3f4808d0fa2167459a87d8945f27cc0b3887093e70804264856b0d6a19f44f98a2f0fc127ce4f98200945f059c5178471160b26d42224ad782ce125c51744cd899a15ca511c2750b2109be18983110616288c19f8341160a09bc2c84a45867e0d0429a853b148a1fc2495c33d067e0d0449549fd87ae27f24d0c33f0682154c2c848cd8122232c0f783591199258615a84c90fcb0d941b9c9610ad10b262448ba684031f9456b82010b6a1e3a100c2c90fba2b5c10087e506760d041b984a70a56070c0ee85a70b361cec3f687f1046a134c57d8759170a14f43f0437395ae1f942538ad70fca166c3f881130a7e26843ea42c98fca2b5c1a0833b0402126c2da878f0b661f642d387ed0a56070c18581dd0e7608d45e3815705921be421581ef0c5601e41b98b450fa12f1e3f28ad70402126c18581130593055c22d89a911960b2256bcad717821fa25e2c09d018d2f0e29d875897370cfc185834117352f0629b8269145e1f825dec15314052ebe12181ec8d87052c361445186fa0de422882f505952eae1f186a09713) (ReplayFast.packedGroup 6 0x1bec383858f0a7a2cb4381458f872e23da235c57f0a7a15042358b59094b20a44dd876688d7150429f80a30afe11ac43485a7119d11ae2a0853f014615fc43488cf08d616cc5c287090dfe2cdc2c783e3148228ec35a80790ca607bc424895888d725cc3e883a50aa216cc25282ad08d5233e3828c3f101121a6581876712120e3c3b283a51521040608085f4814714d405146ab92aa1ca22efc6650bbe0082153c53d105106f60e683f6814706f4051810f8a821d9a051c10f014614fc2a08a57054e16a409287550ebe292c1f28b88837b043c2bf8289037a14f45ac882902ce21c45d784b68a4f0e6c15641bd821e028c2bf853d037a16a429389550d8a294c4098725125e0cd41f287450f8a08cc478452793821f420dec25704be2fb2087c5150a6a15042bf8289021e24241c78767092e1a442de410f8a6a14f42bf810f02e32d644dd8828821f14542bf82891816145429e80a30afe0a2417487d1066a1f1460c881d10d216f2051c6ab0a6a15042bf80a312120e3c58e87668147028c35585350a7e15fc0878b59178e272461b8999073e23744a081cd04ae205c17887c8821f1aac2bf80a30a6a14fc29e8b9b0f06097c29340a38d5614d42a0853d0afe06f435585410a2a15fc14480a30ed224241c7810f14ca1d843aa84c909020ad4221867d0d6a22446118c2681471aac28a857f051205c405146ab8a6a15042bf86ed12e61c1c4e08c3c8a4f2e6c35581cd125a149a355c7830b52252c6208c3f100e200c46786ab17e127064aa86c4919f08a4178c3e50252233a051cb85014506f65ac882913821d9a0b8cb1302e2242458e838e82e31b143e8817117bd043e60885bc81471f444cc80a513260e940de8551050a16f408780a305e20322620c771187f0e945e34c3d8a6a150428a857f05121bb44b987071817302c2de4bf1901626a43df4b3792e62cdc3838a650de92f3e2468bce9393252c3944527970a1d12096c1c50259004603d801080ab04c44e440138026015217ec49905f904b611a852680230adc008405b825a016a027c47b009d2dbe2d98b6e97df29fc5f84117872e045a02ac05517dd302e2d98c0a85fb0e8c17e47dd8fba23025ebc3a517ad2f8621c8be085ff009417f4b0f846e192a0aac48d02a904fe09f8b0e81470e7c0514c3b84922a2a61cc32d059530de496874887b70f6c3bf4c35824a01f405b4c3390462d360ab8b4c943b208c50e87ca83ab07540284c3193721cfa4f4c15313d126260e6898918192fe60a98bf8984330843a2486996de20ac0ab8868958f12840ab8ac6985f12cc21f4c2d959a1cba615c2b50902110a601c11f180530a60a98b4c984f132456f856a98332ed460c8c258296303a155c2ab0885308e589870e98431c940ac824f157607a252ac87b11210046016814f003a004452a49f18952146c4f8816302ed035605380d500ed27c6254851b13e2014260fc24115e930762a1880a98332ed40f780791831303e2408c0e983721e44484c1989920ad42b586b50ca60da260bc755040a1f2260ac2050ed1304e497873e8a3b073428e4c11876e2c42607c2b509922b745b34c0d846a185a448c23711212dbe0b38b2d16de070431f4c0b892e2cb45b7833c98130f7c2b64c07811e07ba45ac25711692f0e1218bc2980b20440ab8b4e980704ac2f44c0181c62a8a5ffc9cd03f92ff633a89c691eb04bc03e83e511e92fee3848209106927a64f4870e97f3022c5014bf781161ca22fac0150be92ed61128235046e2ed25fac05702261f1a500c3a114010e2e1ae80a907152fa630285f88fcb0ad43f24405880a2fa25f9c92f0e81020e12b825f1172020a02dc62d0c6217ec33a805b017927260e8834d13920a825f8c92f15a12fbe001836291eb08cc15188f501c900264e3800887ef24bc3a440dd87ee03725f6c08317d707f40368bae97d3139c2be46038c0617a2293c9f50a4d0f861f0834708652f9e0b381e496332c2458c4b93846e2e44047872c96332e4c58c4be5847e20ea5f1c14b08952ca643b881088b310ec22c435786ae2ca25f0c48d08ad21b60f7815705150fce436847c822f2f7419a8af7118622c408b8427061a0fcc598c2cb16612f7e1d28551094e16f25eec5830aa11a6e24084cb06921a6a5edc717066a1c7a5ecc05d086523c60e688cf938e233c14f46bf8996073447886be97af0d7404f85510b060e325eac12904660a725e9c129046e0a7243fc12907d621fa5e8c74b04561cc2143c495135106e60dc828680b7016c21943ff87e60ffa5e7c4390d6521fe11b887e850f043c143493186ba24c259fc9f50ada2cfc2f442f185e20ab25e6cbc5004e2f2e048812183de055c0904bc5810e2f1217fc4a905fd2f262a1879285ff0d4c17f446b814a11aa5e3c087018d2f0e11f874a9783090c0f540c7814a031606380c500c60cfa5ddc5a710712916011813b018504ce0998a44974f104c288c129046e14425cdc2431075256e15a895a972308940f64b898ca619c44e34b8582ce21ba270c48909c12e0e2a8848f0b79145e097851696e315545954b5d8a7e1efa3b8c7710e592d6652f88369263036403b40a1814224c25a5c55f15e904de09f813700a1018603080f6966b20e42a08768965f2cbc41942e985d220e2599c81b0a7e200a57dc09f018d2b660068aee95af))) (q (q (ReplayFast.packedGroup 6 0x2eda002c625000e0a8c31588790c2e00120d1c8b704821cb4390859d0e51001600382a30c5621e40028a4104ae12940d1860b116d001e0038625035e072c0e68005041e129420c84ad94821aec35c85d90cea2a244898b388833068c12b860b043e01bc0d181ec87bf2bd439440078c4a06bc0e581cd000a129413183df032e151c35c86750d6a194c35d85d90346001c5448b390b9e19ac168861f14c1065e604819706c7135c2b941a384821cb4393859b0e51005e00b8808800f1ae412b860b137627e42f085cf043e19ac06684190bd6230c2f382570c1627e410e85e113761aec00382570c1627e410e817f0d6a194c35d86190b86052c0d1832186420d92003c17f0b9e18642ec8191061212b40db800700f201fc1b184e287bf098c31281af0396073400284a507be0fb40cb86b707c6182c4dd84c68c17157c2f3c81b106616cc41b44c78b9e1a341f683df07c6095c4fc85e1043a0c24461817f098d001e0bf80ad016e02f400981a30296001c2e485db029a0b6c2e18837158e20922e1c1f1154616745fb44c78c1615140b04197839607344fa8aaf155a040c096859b0dc5040e2cd87b2802f166c40540058c4a129400281af002d001631284a5000a005e151862b10f215ac2b684cf12b10016312820f04ae12940e681cb0a76297c35786bb0d6a1ae42ec86190ca6229c33a8a8908fa260412085370206041c08585eb017602dc59d800500f2295c2f0801707da135c1b283211121005e52b821d02fe170c2638197118617342f38613002d170e52b821d02fe170c25781610d12178c5074a5f8ada25661f1895894af157c5d6872c92b315ac2698a570e5a25644124a5789a6295c2d0872112b2204252bca2112b21c9a2f0c7ab0f6e16843d845c38b861784507c031112127e6120872d0e4e16843904891843a05fc271c4e30345189610784a5015a2704312889113df2bcc4e4c74d01661d22448c9c1183618ac44881af054522464e0801590fa194400a83ef00fa224435d86b50bb2182432980bd01d20dac02c800306422bba312c2090c4a06bc43eca55054518961048651020e0fbc252853b04d621f4151426b87de01f4135862512de17e454480bd00b217b22f5c3df0bd50c7e153831f11ad270618e8b4093772d6c371497996961ca24a8cb4b0e1d13361f684cc92671cbc4ea8744920708cc3a5822915e61e122abc5550aae0c5a379c02500d518f6579874a8ba32f442c7c23512a1107620e8a508a2f12a428b455993aa1fe228bc0271265129629a808288d71164188438f8ab2090c2be41718946055c0468ae6822f08fc4554083810615040b8408381060cd42bf838f022e2e944bc44638856240c0cf441185820c5a174c5310c01045e04183350106045c58385a7075a163a08bc117010612ac4fc808308d602b402b83350821045e08b80830afe0a2450783a117060ba2208c117044a11ac5ca857f0a2e2cca19ec5470fe50c76120823f0e19045e2e88083822e020c29e8541094906d62fa8181042505c60b88766822f020c52f410f869218f2041c1b5021e15fc2d48117036a22fc08785a70afe2cbc08781b5010611ac467878316ba16a418e82d50afe24bc2088497067910465cc8ab70902089c26581cd0a7a234c40941b5821e10440ab89c90b4e2f040da853d0d2a1fe2208c083021e11ac2bf8289138227242d389bb13de06d429e87f911ee125c379833d08c610420dac2890146295c29e88270de627540da84e893df0a245798baf13de1fdc3fa87fb0e7a022c2408b9d09961c7411988d293df028c52b808b0a7a1b1441349c9821e169c2c749c18b52043a4ddc7bd01461f1a1bbc52f0aaa155c1bb49738126094c0f840838106043a4acc15713dd230e26b84c7061122262b0864c854f0f7c51d425f82a622f20b8c57f0a7a05c2087c25f021e097c44489bb054d222612f8a5e8d7b28fc405430d8482222212fc25f0afe283c35e8b3484bf097c45f830c84d30a240ec425f92e60c3423580ad0afe0a2425089590fea055c09785bd10b6044c134878304be0a7431685fb11ca07bc045807904aa230c05e4269815a044c0ab885b0fea04bc0f582410e3a0fac13449598a820a244e4853d094202b42bf82890aa216f41dd811313822562548c2350e5d25ce18689730b6623dc52bc0a30a821d924b9c57f09422dbc34887d08d83275440944e5811a21b2186c6c109ca0c341cb8bdc89cb139418e4909848225c2461c01b1265139636084e50afe0a240558b6f055a0e5c05488c289cb1b0416a853d171e0a2427489d50d8a059c08a89710c7e090429043cd811a0482055c39701562e0c156430d872e1392055c39706aa2bdc055830d079a2cc2360c90908d602b429e85410d820eec4b987f913761d6a4b9c5410a7a25cc41589bb0ed125ce2a0853d12e620744dd876092e715041448973139307643af89c1976a145a4b9c0a30a7a02b45da895907c6145c56982b517e925664dd8812921316cc484460d89a61832484c53d0b1e0e74360c551165a1fe4051800e8b1f15fc5cb80a3165d136621d84d886ef1fa41bb446b8d82043c2c786c10afe11ac1008908925b009c145446b88d61b0447bc5410eb5233e0468bae8d8311ac2bf858f0d821ff45e6839916b11b06235858f0d8221a61d88bcc8d832e14360458f88d6) (ReplayFast.packedGroup 6 0x292a1fec53b0ebd0fb612b82430a762542161c257171601cc06688170ece1f9c1308263058601f41f2800986c6181c30285fb0ca618ac33780bd06d6012400442c38e522fdc49840d38076001401b86e50fd61da440c826104c604bc1618bc304821d640e6872b0c6201f41f288f50cea016c21683c90c06034a161c0051032095c10f80cd140a2bcc395874b039a23d201dc00504ae167401d8597106a14dc5df403b800a165c3b4859d0075055612b8155058628fc404436387ca0392161c0050b0a0b0a1a8c5950f09055600284a502aa2ea43b2831f8a7620ba0aac59b02a90b0e2ca880c85231d3c122c53b0f05055600281550b2a1da20aac0050a76165441a403b8a7620d201bc5530abe1e1200ac7d30489001612b84a5000a00543c3825b04ba09643b58037083220da01bc4a50f0e08ac1b080ad03f6138c1fe89d50fa1005600a82570bd600dc00a820902aa156c2ae852d007608ac12d825d04b225fc52887570ea61b343b085e105861cbc2a6815909d611c422a403b8b86005201bc015000a095c01b803b0f022054115825b04ba09645d583630ec900ee01b801504ae0a4401d825b04ba0fb201dc037052207cc00a80050d9e1dcc3bd8adf00750a4600a820902aa14b400284d7045609643af812f07c62eac29b8a410a9a1d8c35a86b908e21424329867506ca10cc16e8a33148e1d5201bc01504ae00dc2d0860a820714e44044037800a16843c082590ec900560aa8257002a00143c1825d04b608ac2ad855d0ace0d8414480ad13aa24640fd81fd02b60254039831f147e0b5c44e80b30b36194420e81ed03de040c0a5815302de05b40ab82550aa2029c18b83bb00a20b6c1a882fb00a600dc19480f702360a441f184ff12de17e405d89a300fe0cdc2ed429190262e1c40841038456129408188150dc21f8c09783e3052215b220ec07915462d142fc89a2863f095c00a84a5000a1e0c115831f13aa1674414841d13ca2fdc0f7441d8296055c5c38820863f16742148b5085231abc35d86330bb20a8c05d80b700b201e403f85cb10aa07bc2e3814b02910056002878304b200543b34155800a095c252831f02aa1e1c12c829082ab0c7c12b85eb02a90fb6115851506c61aa434f863310f230242b683e307da1f5c3d58ab50db6107456a4363841215341b18a41025e0f8c2f386bb0d6a1ae427f85d90ca619d419b8a8906ca10cc18d82dd00ba22ea305c537095917ae51f85e58a920a4a256c9d5104d00ee0978209094a179c0d785e5007612b22f3c209159d17961f1812f041212944c0896f0c5619bc5ec842a87b711e41ed450d947e1de20aac31f0a92159c12b828902aa143411582590ebe04bc1f1853709fe1d8c20685910a121702286c5c3063d055618f81551465107610489f5025a2aac46b4155863e082412b841f0b4216442e1822b04b6097412c87570ea61b343b2897f0ec2178439782c302aa1532161c2090d521a7c31988791812299c26688d714622aaa0aac7651086121428681550eaa0b0c1cd82d3083917861158209039a133c2b586bb0c660a8c09280308b87001426bc53b0e9d0c7e00282570f06096c12e8259063e12943b5883703f61e0c1158361015a135c271c81b025e0f8c2b684ff0d6a1ae4329867508660d0c27188c906ca01e415781ef13aa05bc0b682d70aa20bec1dd44e390360f8c3f786e70ace0a241c08a010f9a0d2c2e7866b05a2298403c84b689af129441b83fd101e1dac4ea84c78a8620b21fec4a50d2216cc41984a50fb2128460c88248643166c3b2431f800a1e0c12c8257063e005418f81fd012a1e0c2ce8321147e09a4056822b0166054c32881ef163e1c82190c31f03fa16742b38289147e09a412a89cc84d307f44ea8075014e21942998157087e0c5425a89f2802b096c12c859d045609a43ab875f025e0f8c2b686bb0c66166c1518765039a1cbc00a89e8863f1d9c184ca3f0527275446041a18a361bca018c22b0ad61ad432986bb0c3204ac60185e303620684018800a836306240c28b23063d001612b8005094a1fbc0d18719046e2ec20d1c241169500e60378a8a800f01cc49f4005800a08d411b89c0800b095c2528005023604940978007063a00e40d18257094a001408d8125025e001c01c831d043e0c8403981b1127e1c3a0d8c039063a2bd2003c00704ae12940d8855f0a760a4620c876a8363001c0028291052604bc095811f024a083c252832107fa09044fc87150d9211f426789810d521a7c0d8861910f230244fa80fb06110ff6002812504ae12941fe81a2883327544ce43fd84ae08740bf8007000a0a44149812b024a0ff4529871508fa1aa434f85a10c3221e43938c0913ea03ec26783098612179400543fd84ae2bd21b1c5370d810c8629d8006848b1ea436c88d681f70fb41b14039863a157c2b0856310361d34396894d07fa00e407d824483472bd4396403187da0c82003c005025e04942528257000e068a005c1a1033e002c018426b80fa2322081c7b702061ec2002c0ad094a095c00282091762065a0dbc0730445066e25c81b6832f001c45b82410e5a02cc39441078412080c1348766800f157c4eb8a56800b001443e8005041e12940d780070a761944083826a800f18940d7800507de12940038197020e1942003c3ef00fa1aec30480e90336)) (q (ReplayFast.packedGroup 6 0x1dea161c72904821e0c12787490dc61ecc3f38bf703de055c41084d3000a15ac35786bb0d6a18843198653053a0a6c53b812b0363071460181b10425091e1238835051f14ec3b44247848e0a3c148c53b0e1d0a3e148824f0b420a3a148c15507f90a3e002853b0e5e26243b2428d8e6226243c0425b910615aa123c7290482093c3a480050f0622142528767131e2d42122c545105108ee5378211000a24f438a86c90e3211f4354869f0c6621e414e829b023e036c428870c842324f439441a7853a0a6c08f812c83370014354869f0c6621e414d8a77025905560028884825b13346048a3081f71d240e68b5081b703ec604812c802720d45a28816800b0014252801302aa0026114823304761e1a002c009094a004c0cd815501c6001408386c5098d00160aa819b094a0014009883904ae1e942d38ba901b6069c3c3825104b21d343b5875903fa18b404a85fb1869069e0098257094a036c3c3825917fe1daa06dc1550012129400280131072095c5c58beb019a1dac04c80da8337002400984a50a7220da0aac013094a00144e188388013129400280131072066c2bc857704ae00240aa822904661e1c3a6821d034e2f020aac4a5002626b2004c4a5000a004c41c880f04ae05543d285a71752084451f83e500fa04bc2528005002620e43f7825705122dcc3b5825904c2098c1228b8b019a0022108c4a5000a004c41c819b0af226b20cdc013094a203c12b8a3f000a1294009883904ae066c112876b04b21e1c108872d046608ee579874c842315dc57a419b802612944078257147e129400281550f4a04bc00988390b4e2ea42bb87ef04ae0a245b9876b04b20984131824517160e3c06683d703361cb403e80088337091c41c4155802605542528585101d055600984a5122d0396092807d01c9016602c85da8137165c212401f8ce6007c0aa4013815a00140098037020e082412b85930073275441485430d7900de0598bfa802700dc04d80130b26066c12b8539044a1ca411482330f0600e43a4419b882e004a04dc211002600dc04d871f0466304a04dc257147e0844009809b04520964387409b8422129412b8005002600dc2cb8577051e0894148809b0ef61c443b986cf0e9e121c03e826104c615341a8869f0d4e1a943c088610cea183c53088af04b6055204dc257002600dc10882911466095c0098037094a165c108829103361534354869f0d4e1764430867504761d7c387807d186a22bc5468a61013617dc168423b802600dc2528257000a165c108828d05222e2c0cd8225051e15dc2ca854d0d52176434f88610d4e19d416183cb0d4a183c5408a8904c2098c1ed825b0bd2173c311866b047601f44578a6105a10f6e3a0803980722e2a1e5c54d0d4a183c1468a81051e1aa42ec8a890d4e19d434f890f094a15dc11282330e1e1c84130826304b6173c346806f03e2052c0ab87230996106c28e42c39506292c393419b84ae12942bb8b8b044a0874238829308f2121423f82c300721cdc3a2819b0e850b0e0c882330e4a1c5c391819b85a6264421c819b08cd0a4e29d83da852308943c18b8b0b261ca411980390e9108460098037044a0844113825904ae304c51f89570e5d084612b829104221432148c2110521096e1a6896913fa10ca108c257002608945a541bb8e5608cc31e419d845230a20aac65f05a100ee12c8768806f00140098225006e240c395403781c629ba009c03b002614e401b40dd897206ec2874037806e095c1c08593052500de12b80370b26165c3b3881704b21e0c5c58243019a25e406dc12f00fa30d45f48362806f02641614013807614e400287eb0dca00ec1c08257106a03740fe809501b615742ad8037152e096c18c859b1062055409780130e5601f461a83e50bf217ec30288610c5a03a41b5875900922b62009c12f04ba096c12b81fd012a00143da87eb0dca038c566874b0eb20734315862d0c6627fc30a85fb0026268c03c807f03de052c0ce8189042206142e683d9081e0f2a0aac0050f1d036e002883504ae07f403980950fd61b942cd88310f1e04bc0aa878504b6036c002883504ae1e3c214826882ab001412b8a0512a61cac3a58c35111e1d6206ec00516bd036e395807d186a0f942fc85fb0c0a2184316867101d20dac3ac8049108e2b6201dc03b04b2095c06e80db0eba164c2f2880a81b7037401d825704b2096c0aa83ed04ae28fc28a84a50aee165c3af8757025e036c387807d08321cbc20e84d790862f3c41e441d80fa04bc435854d0bfe074435481010c120d8a20cc515039a27444a38843107a0abc0ab8be081b7165c3af812f0a2a036c1eb89110ba61d5417289d118590b9623882e51085036e12985970ebe04bc2be841d08322944211835b01b60f5220cc51514ba137c20c441d8a2a10142768419907a274439743ed84ae096451f83db8b2a1d920aac59702aa0b0c2c981bd102e10ac31685fb03fa02544aa8c350e510b0e2c9876682ab28fc190876681bb00ec12c8257000a203451f876881a7108c06e403b82aa001401d87850ef21e0c2cb877b025e09143a783db125e2744398403b800a095c01d85851172203201dc005007620345198593101500ee0aa803b04ae034c12182c31696294a161c15501a6095c2c98b8b019a00ec16183ed00fa0ff41b186070ca6) (ReplayFast.packedGroup 6 0x8a439540b5846e08ac3884007800600c405a872b04661d2c0038031016a0a3c01040b5800608dc11a870d016a001e13c800712a502d600182370e1e14ec010405b81fe17d2019ca910ed100860108593006501560a586be8067008400180310e5208cc1fb4031882e000a015c279117100860108003005617440ce87828057000c50281ba80432ed4001400d92b619ba001c005094a02b40068003041220dc089805710660084497874d039a255439687cd0b520bc440d4021894a00340018209106e02b40898107051220e46058021104a22c42de839d0fb9008600684a50006082441b80ad0226015c3e68c191065000e00684a50006008429c89bd1339008600684a51362000a00cc4c91855000e252800d0032206c0158833006220e44e1812f000a0a74318867507c218b42fd862b10c2181431484a5001a1edc3f7807d07ca0d8c07488af017a29cc02a89c706d60f2400180210bb617742f186390c8200cc15f84c5030613e42574031801a0a242b385bc8033003425288370032203c2a3876b16de1f4200cc429001a12940158833106e1edc3f786e70f4a00641ce8b070d2222c459687cd13b22094535882c805712940068837094a00342d9881b02aa2eea00cc0050d0619f431986b5034d004e13c8a3e801b02b400680b30032016c00680e30d8a02d400680130056006416b859307ca0014092807d00620d840568ae9053a1544315862d0c620eec43085fb0cea0dac05e85fd086502d600680050032049401580310b26206202dc0050032049403e802b002600c4006805b0b2604943b4880d12da223c14e405b8ebe151c40140138026003419a802b001a00640928005094a164c14e803100b620643188ba907ca2ff202dc7c102aa1f2a022c5f910c200e603e888c8057167400640138b36003600c807d024a00140068209008a0a7429b85390a7618ac3168a4f10c217ec4538369186a02f42a6809508e20b84009802b09d2204a015c597105620343e5839b0d59004e3b485970ebd003600c807d024a00142528361015a1f9c08081f30026016c40b83e502121654497882f139206f4478829f0f9218a4315862d0c62188430288610bf619d407280e906d622bc2198105079200ac00682af068600e413c846f0f06009405a8381077a0c0416c82f8816b06d416885df016904260808013015a00dc4f2878304f20c2202dc0ad0032004c2cb8037094a10a45a884a5015a27945db8783099e27ba009c10100fa0494002829d0c5618b43188861002617ec33a882f0212205c1468c35017a211c1f2805b012a271c1b5829d0c56181407480030c521ecc3718021125e177449f81ff0e9218e42e2878302b60afc0a6814882130014092829d0c56165c60d8834820301f40928005094a041c3b3829d0c5618b4318860510c217ec33a8013105e04042cb8817186a02f445783e512da016c1b1810901d2271c1b583c905a200342ef40138b2a1684009428d902e01f40028835002618ac5e9423b8a7220320d6c39105da0ab20cfc2b508ee0e12096c0fb0ecd040609280050202049400280311069047e29d8764820314ec018876881f7151c4054053855a014a022c125000a00c652a829c803302b400c80b30032041c1048005094a0d8414480ad0e521b8c3f386ab127a00dc12789c90062170440b8515025e0f8c27f856d081a1aec35a86b90c66194c33a829f0866072c0e28343147601e40f78157008a20844058abd082a0ad455c4031815a006410486ab006e1ca449e82410f06129412789c90f661f9c371800508522d4407d8afd099e00c2022c919144601141ae80a9071601dc1e080eb01da0682018c11f0ad61aec30c8bf703de00c40a58181033d014e1ad842310e9006600c800500a6040452983f30b261ca2095c59b0e4d04064aa801880a7165c00cc1ad0e5600640808acd0e9608ec3c287b50dca166c41881cd025a206409787590c5618bc30a8861121e183c12382db169a208c53684cb03de052c5ab819f1056061409584e902ce27542ee8095053211bc4ff807f00a60082123c7cb0d3630ca00cc1ad0202167440c812f0ed21ed43f5800506c2166c418829d0c5618b4318890f0c3619d42a383e1101a0cd43e58349138e0f643d6845d048e208c24082b513d60b8c25f8aeb0031091e2a3880d066a055c34a423b8abe09e460f41b184f207ea0d6c1ad025a055439041ad835a04020cdca21039a066a0d6c005127a22142ce8aa70b3620540e684cf03370a6c43d8858825b1674080412b964629c2080c23b048e04ac002872b106a09043c2824f0e9614e440681011062073414d862d114e14dc2a6882b090a11fc50e410192322034511804500a6146c2d08819025e1fac0f9829d0c5218b431085fb0a6e084c10a882b03020404445884c82570014161819b0e2a1b2438c847d0d3a1aa434f86210c6621e414e829b023e04ac09680db063a1c4442a81ad0425066e1618539049e0904161800506a20a340cd8989036220220cdc28915521cd439c86cb033625fc29b854d0e8624643a2847102ae2f9a0d8c005051a262437087e30f6224645118053036215ac0148a2086a305541a885a1100624645118053154e055436d87d70f5606c42b584d3180906c600286af0d761ad431086330ca60a7414d8a7703610d4612081550b42))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc05687c9138e211c1eb83dd003a01e450482c70a66193421c80531431007633981cd017a29cc00f801d05a2098433286630b8e19040ae818709f206ca01bc0fb08e208cc3ac86310cea18bc307862d0bf618ac48781cd024a000c3fe87b30dc60d5401b882109961a6c3e48499072a20a4021809701bf01e4351837a812f049405b404386aa11c404a8097035a236420683dd085900de246824480571654417400f800a00dc0078043013200ac3a582330eb218bc307862d0bf6000c3ff876915821f2c34d88230942055c590880d138a25b2015c23707d6034c397823707d6034c39c87350d96000c39e812f15821cdc4e386790cde18cc43c802b17a5034e26784210eb10266001871d0e561c3411a84cf039a1d64317860f15821c5c1a4869b0a46147c391847108f613cc5ba8a1f0e49010e021878f013216743a04099899e0262021c59d0e41003e01b800f0b3620c2007c037001e166c3a3400f806e290c021800f06420fac11b812f0afe000c069859b14421fec37087b10fc6207c2b986af0d761ae446886330bb219d40e581c50aa22c242e785e9072e0eb43468a13154220243e38345081e25b406f8b1900f605845b140d38006166c45f87fa801f129c25584a1092e1d943d887e3103e1f1c06f800e808700140954037800a1d243948835006e208402184d3013308cc092805a808720d401b88210e92134c002872904661d9c4178b4707d615cc35d86b90c6619d45e9825704b21e0c2af8043105214242c88059881a2a82021c767000a1d2441a803710422d1c39484d307d608cc2b986bb0c662f4c12c8783024a23440e281cb0dc61f9c58480430c9e095c2e586b90cea1ad433e85d9038620bc3d9800308ba034c06f80ff013225b405d807b00b103fe2af882f127214cc07f85910a0e10fa07fc40d0b1610bc1a1834f0a560c6425984f081bf134c1f582330ae61ad433e86bb0bb2049446881c5039611dc36880110172110c0a682df0b9202ea069c7b30dc611c42548443088a1f2415b814d0b8d00de00287490e5220d43b38157006e12f4267882f1396091201bc7490466049401b805b839a261201bc1570e9208cc092876700061ff4417849d168e0fac2b986bb0d7218cc33a8bd304ae09643c1842d081a1364004859114361494111845b01be1fa2004c52d021900164aa8009006e1d2c2cd874700521d0c26480370e96000c002800900521d0c39e859d0e8204bc2cd874703e6024c4b88bb503de21640a586bb0c662e1c14e8257126500de00480370052166c51088310996208a026c7ff09a61fda01bc009000a00dc560859b005201342af85d101a604bc071809312e207bc0a5805b0eb218ac31788790c1e15ac123405b903e1f1c02d86bb0d6a18cc33e829d0da2095c25640d38b3a206452181cd0ad61aec35a86330cfa1a2c12b86c101262ecc0f740b58eb22bfc34d404d8012001401b859b009a04bc2ce8ac101c62424049897106b221b42e8839704d2095c14e862b0c5e21e4307805b10b2091a02dc859106101360028009006e00a42ce8819129e290c2ce859b1582024c49e835910da066c1cb825704d100863e58021105500de00480030ffe166c0048003046a0a243fd8b9d0b3a261c3fa40098012000c4cd87fc80430d2423d852280131d240028835046a000c3fe88ab012607bc1ac81571042134c010855d0ab6286420080088043035400187fd0a6600241eb83fb08020fd40778571102e0c5c47586bb025e12d40548633053a109444b40099042052c1be82af15ba1122002c955000a002401080330e5e1da41908031899e07344c3402180120084002402b885601240e94021825e0084015874b140a166c56f829d0e8e18ac43c893b00521d0a015c003004204bc01587ff140a024c2cd85d1158220c43e588f10a8e0f5c026402b804204bc11a829d0c5621e4014856b0b362882010c259140a1e0a004c0050e921d9c41a823500061ff40978429015a00843c18259053a18ac43c8009124e2082004c259046a04bc14e8547000624e431588790ffa002430b882e8013055c049849d09b20024299843904890086049823501c60a242af8241061a055c1ef80d911d6208412b805f09a60a741eb8420801314b4297855d08aa0cbc50c4005940a00143c18a430b3a20643af898f0e81001600187fd0ece205c1fd80930a8e202c49c839306f1000e2528005000600c4004872c800f036457a81b9044100160018225094a02b40028209020e001c1148783139a24fa003c0070f0608ac1138bef006d001e13c8196800b0014018800700061a140c8802b04520082015c0030d0a06445924005800e00ac0024021925e1c32002c02101a600140928290800b034c0038021000a02d428a810100b60a8431688a70a76135c2a6405b8042001c06980b502022ef403c85150392074407f853b0eae1c3c26b83e50a9a17fc29c86a70cea016a07fc02101fe0ff2080c0050006039411981cd120a11f207fc597000d034e003802101a604bc2cb83fc81a72fe405a84a5000e000c11285770042001428a80ff054218b4453853b0a9a28cc41e848501a610143aa82e514a103fe0e680e58a761cba05ac00705260082003c003000e157c2e880b50f0a067400140b58006001c2af85d100060ac405a4007800600c400380b50f0a) (q (ReplayFast.packedGroup 6 0x2da20adc15b0f36166c105415b8f36169c12a82bb0f26166c04584b682ab05843c8809102b60d640ae879f02c21e4446687970afe2dfc26481550d6a19f44658471076202441bd82af136e2d9a0aec1610f2202440ae4161912a26ac3cb808702c2060c2d4879e83071e5c3c5808702c225045bd89b5181d05863c582b50f2a056c0ae879f07c60d9432986b502aa13245be415d8b26056e4d0820b074a031a0aac56b044a05545f2876d0462250c38941558e66159c11c806716261c4a0a4c4cf047215ca0a2c5610a6504ce29c86fc8257134c3f2410f825208cc151410d83f6140c237410980fa25b2082c0831002000c3854101874a22c207fc23707d61a840808191041208dc07f842b035e0fac097854d161e144435d86b9066e042c2ec8675151210cc02e851910a90406104823701fe10ac0d783eb0a6a04bc08081cb0a7214ec58785110d5e1aec19b810b0c4217643048a890bda260433382d10792085c0c980e68203095c29b853b126503fe31580f990f22c3a079c0830e9216ac399400d82520f9400689c681df0ec4560828a81db0e5451940eb851602de1cc8a3280d714ec37640618f2e1e7c4938732801f01cc06140058126003c4cf809303de003c002844d06b202da002c09303de003c0758ac1012607bc0f68253001e136c07782c1123200141ac80d506f21144028839505ee0e9c179806102ce05ac07f806b01da23ac08081f7062e0c2c2e0406183fe05ec039806081df024c0f7800f01d730e41658325000a03e205bc37d109e289c29940678ba21e7c399822f0ed9003e1ac897101de10041fa83fb012602dc06a831711d6156c03180a90a6603fc25a8591001e0dc41658b0700cd02de20083f5109e0c5a033c09312e203bc1fd840309b60a2c06a88eb123202a402882d705fe1702007c28101260d64237837d06f6019c00780a911d603bc0f6400f812607b420083f5062e0d641fd809303de052c031840304ae136c2bf822501de23ac04e83bf016e003c3cf8b7f0f2e2e1c3cc400f816615241278225001e1c24375819b0e09019e049835906fa0fec201837b09b600141d685c106a625c407981a080c7156c59540058126136c0f6891903de0894129824f01d603c4099833b06b2052c1bc837d055e23ac06a8005015205141df806700c60bd4160817b03ee059c07f85c102020c2c18b41018aba0f5207fc42507a20c5443940058a920eb42cd80b301fe001437a87090dfe1bac3808705069213da07fc79f0f161e6c3998797099e24ec240867f089503e607b807303fa07fc237816b02da01aa05bc59b077d02661ac8a0b059500ce0ab849d02f90026009804302021cbc019853714661d8c1aa80b70eaa00242d0839311aa1d9438781cd090a2a4a004c549051217043af849301321534241876102ae10e426c80090a6502de1aa839509320b4c33b83890cda108c1bd83790652294204cc6a90c662a5421581c5039604bc3ab86cd0ea61a7c35388790cea026407f874e8133095c3ab86cd0afe083c4c0810b110e068c387404d84c618da014c261038a1a2a009c04300061cf4080875b01321fd405b804300061ffc11a80f900261ddc542856b0e3a00a40264099800604043ad80990085040629d804281ff29dc59f40f980061aec3198a9504ae14dc2ac4099813202de29c87f28133107c054838b0aea13a429340978a761d6a021c0430b26003e007825f0009007e2c18af6801f003c03c88fb0009003e00187ff0086001400187a70dae1f3c2bf859b02a62bcc3fd885b0f06007c3ad8acd0e3a237c1f5800f024a095c12e81fd012a02dc2fc85fb0c0a21e4316856f0545007e001833d04b2000c3d386d70f9e0e0419a87bd11be04bc1a4810f053a18a431686310c4217ec33a8215042602f45398433078e0b441f3801f0cc6062c3204043800a000c12f87fc80430234501401d84b2003e542887b17a5001600e800f000a010c0698ac10d8a16742c988bf01f2025c04c859d0b26008436a40f98b36164c2bf883114861c9c3a388270f8e2d0c0468a2101bf0fac44d40d395820e5c1aa84e481331d2c3a187410e6e08dc01bc4c90cd1008611981cd0eb218bc30780371046132c0104037846600da04bc0990e41014e0468964808700742c9800500061c7439e8233003a15fc3ff859b11be1fec01bc3eb01a5007600287490e5208cc092801d101600dc2cb8595102e20bc3ac86310cea211442382330eb218ac30a81cd00061ff43d987e70dc622ac1218783011a07bc0a581571042132c23181a5030a062401685cc806f001400187fd001e0a24455825504ce24fc039864706b2063c25d87e08057059c495401d800a1ca43a48233001e00742cb8595102e20bc3ac862f0c1e16544178597102e000c3fe8749115615ec01583950f921a6c45f882080570d54300401d80061ff414488ab00260952007c00f0b26003c00287490e5200ac3b380fb0ece165c40b803704661d64317860f0c56243c00187fd06aa007441084cb0d361f241ca8097105211cc06f804300a5025e1ca835505a603e2029c2330eb218b42fd80968087000c3fe82330eb218bc307869b0f920e541aa80951252091200ec0030ffa154c0ab801d04de0b14235401d80061ff41aa83810466205c3ac86310cea18b42fd862f024a1d9c3d987e70dc6) (ReplayFast.packedGroup 6 0x294c119867a86632064298843b011a0ffc300837d058a0efa197c20b03650c9640c8a8306310c8640c8599063314d440d430d86b20b42067c091019d0c2e0cd820f08ad06fe2da854f037d0c261ca8388850f1174454400d850e00320c3c1870019018e031800c805700ac00642fd970a003217cc45d185d0bde274800c85eb2cb400642f389c20032178cb7100190bb622e88c085cb228c00642e393aa0032170c61d00190b66517800c85af11743e842d3926a0032168c7f100190b0e17e800c8403080400642c18c220032158c695001907060e0800c855b1b1400642a188ba0db214cca47001906fe0df800c85272994006428d8be20032141c63f001909a6588800c84cf122c0064261942e0032123c97b001909164c6800c82cb0594006421985a6003210bc50b00190856282800c82cf059c006420f89120032105c4930019078e246800c83a3125c00641c9893200320ddc495001906e6248800c836b117452441b388da00320d7c469001906b6233800c834f142400641a588ca00320d1c45d087d068621e800c833710e4006419988ba0b5a0c9c45d0559062e247800c82730f8c4b040dd847a189a06dc37106ea032a067c35500870e641bc400d801a04e4414400d819e066c3cc800d0a92020c41680430ff2000c3818b9b105625042ce881310ee068a067c19b0f321524041882d00861fe400187030b3a204c0068b9b10562c4c39289410abe1f7c3d786df00f223bc0f5823f0e8a036c0678199043210342c8859b01b9036e3a2819b0f3200342a48083105a010c3fc80030e062e6c415859d10262c4c3928807074a166c2a8882708e22e342678a4d13561f12067c12907ca27b40cc896f0cb2194c20a862b0c121ad41b180db019a249414f400d827220a4006804382c2066c3cc8139010620b40c58828801b066c3cc8139010620b4414800d0b2620aa006c7f9027220a40cd8799010620b400187030b3a204c3bf822b03461fe40cd8799001a1c940c98876801b010c3bf819b0f3204e44148083105a000c381859d102608ac2b586b90cea068441383e3001a1d8c0948963138e070c3e2815714d1010e09c882903361e64041882d0b3a204c00687630efe09643ef87af0dbe010c415822b07c615b43578621042a068441384cf09922074610812901a2033c42589628343066c3cc88290106166c4164043827220a40cd8042833b08bc30b419b833620b409c859f1051007e00f8b208337003421a4139801a14ec3b140ab819e085204cc481052d00de1f2897c8067194c055400d806e230401b8829001a28fc13a899c801b1e6404c87f900061c0c019800d102624641a081390046065e0438a2c813300cc0cb80991179065e019800d0b2e204a019c82d094a1e62006c037105214d4416800d0ff200143928799006e20a4019882b013207bc04887030227082407fc0ff10fd0266002815702a622ac1ac8255127e1f8403988a90c8d00ce3cc800d0ff200143928037105224bc2ca85530e8a209c04681ed10ee0d642bd883f0a660de41be89af087e1c0c1878315075e0262006c79900061c0c1a08023006620ac4a585950e4a209c44980030e0600dc4148157178a207400687c50746227a019c79900061c0c1a08023033a00dc21485670b82078c0198113013a24fc12a4033806620741f1823f049e145c3bf87250f8a229455a4113811e065a01bc03703361fe4089819d8f32000c41d87028227066c3fc859f105a044c409803703da2aec01b883b0b5620ac1448b7903361fe401b81eb03da1c0c03681ff126e05bc3bf8551159614fc3e283a1100d066e45580378a9200dc40985b70b3a0682089c59d0b6e16cc41687990146209a01bc225085200dc3fc819d04960934124872510561d141f285b5104e052435a86530226066c3e288c912c201e443b881c82271544583828308e2044a0cdc3b914b21c0a089c2970f8900de2a48037049a010e0cd8798806f15240d28725044a20ac56087c510d21c0c45f881d006e209c2da811300861e620d2c0050496068641680830f3106762a48799010620b411280030e06067441581a1034720741f189ab0b361f1441382b5090213241c241a180062254381419d8f3215240cdc0830b2620b20cbc09d148a0d020c9c093011e1fe400187028087020c021882c8317152438180b38166010a0c3c4391329027e1ae809f071905261f581488307242c3a3416187622f2c1d88b0682bb0ec45e5410987de15a435c807d0baa0daa055c67111410116022810880bf1c4c118826a800f2e04515800700be02ac0aa87910de207b4112824f02b709ac38940ab970228ac0aa805f000e1e44378808b0e262bc4135405f96fe14fc02f400797021ccc4f180ab000e1d42055cb7b0f36166c0aa86f102b61ccc5bf8a2b0b4e2e040ae89090cba1c4c1f58127117e1e5c49386b90cea2284055879282bb0554378815b14562e043c8815d04d603d61208712800f0554378815b0e662dfc5c08a2b000e1e5c49089270d7219d40aa86f104d60fac09387911142017e0698792800f07cc45f879b09362dec2cd81550de2056c51585a717021e4413582bb0e261e4c120808b0c8624c406c805f080e28d4194833108a603d4296800682b7056c3cd85a700ce2e040b08a2a82bb2e040ae8a2a82c322ac0aec79104d6))) (q (q (ReplayFast.packedGroup 6 0x1fbc3ab8005156605e43f583370a220b4c3c641bf872a0ba410c828d079e1042031c3c900c60da41e3406382f21fac1e48307060a0c0c020803f007a0ce4199878d07961fbc1c787e3037e091c29b85390a7600543ab8355000a281c5598063046e0aa43ed406386aa018c0cd8324848f0f2418383050606010401f803d08fe1b741e48479090a091a1e5c53507931f9c1b6833d0f1a020c3f743c1860e0c141818041007e00f429a853907821fba1e3c5350fdd091e12387b8837f0d6c1c981be848f055c123430984320c220bcc3d5078e14dc0bc43c1873a00520bcc3c90fde05e42ca87e2837f0f2c3f3417987b21bdc0df87b90782090c3b9824d0f1a094439c822507921fbc0bc85930fcd05e60e6848515021a6431981790eae059c4c983ca87b30c1c01e8041007e0c0c18281bf0f720f041298ab3049a1e341288739044a04941ec83db0fc612144e843db879216543f743d9878209343c683c90fde02cc3f343c187aa0f0445587ce8783000c1e043d5879229ea1e8c78d00061bda1e4c5350fce020c2d5878c837f0f541e481bf0f9e0f441ab835906f60bc420843d5837e02343e741bf837e1e341e48307060a0c0c020803f007a000c29c86f7013e00521e8c395079714e43e943c9837e1e341e3c7e70106164c3f741bf837e16ac3f343c190761bda0dfc2890a6a29ea033c59f037d01860338060806308d4018404d84060132059c0ad01650efe29e89ce877b10a42de41438852050a1ddc42908150ede2148408876b10a41df43b388520eea1d5c4290b810506214842681bb050406e4135826a03721d4c43701b90e9e1f880dc87270e4c06e439f873e03721cdc39b01b90e861da80dc873b107c06e439187f203721c7c5a101b90e361fd80dc827b04f406e43898b7203721bbc5b301b90dd61d580dc86e70edc06e43718b2e03721b6c5b701b90da62d280dc86c70e7406e435b875203721a9c5a901b90cf62ce80dc865316c406e4319874e0372170c3e3153d09be1d980dc83f32e743fd405d886610b402e8b0083b70bcc5b28268827f070414140dd81ba04fa0eac1db03a903760fc813f0dfe0da406e813f85c2205a06ec3290e4209bc19e877b04620c6440a80dd12fe204206ec13f0f2a2ac406e4319863204fc2d1879486a30924455433d827e1e5406e815313050ca606e813f0f2a300461d413f85c2205c09f81f90dfd04fe00187f504be0376137856705c2205c1a886ff01ba1e5410480030fea04fc18c832904aa22aa18cc2e10632205a194c567000a002209fc3510dfe03743ca813f05c2205c104826f0ace0ca440d81b100110ca61708535102d037606e813f10e20b841fe8816827f04fc170881702ce0ff2076c2af11c1037659e872103de09bc07687f507de1d0411c82e101ba205c0a581571022134c1ad86b50cfa2af428082b50f820ca41fe40ed81da136c39040ed81da09bc3a084d3117e2042076c08d16521d04137823906a61ad433e89b506b2037417088170a021124157837b088a120c3e0832901d9037617088170e8209bc40a84cf06c6052c0ab881101ba0d4c35a867d1449037606e87f5067a1d0206ec26f0e820d4437f80030f2a0db411782390ef61c84170826f0ace036406e85ba86db0d8c40a836d04de0b8440b897f02ae20421b6c363029609bc1708817102a1d042678157102215ac35a867d0a950d8e170881706a21bfc1b18369840e08243af87950a6e0b8440b82e304ea0c621b1c81505c2205c1b1875f06d211e423f88110caa0bda1b4cb4f04de0b8440b88150e82133c45e87f507de215a1b1c2e10a76205a1adc57304dd0d4e2b5826e86a30b8440b81f983f20ff204fc3a3013d0d3e1cc8bca83f321bc0b3813f85c214dc40b40c3813a021c48a813f026e09c40fc80c2867700ac16c802705a90cc61dc88f88653059c281827105c50c9e194832706010c9632487e8833f067c17a42e185c21bfc41d82e10dfe224c11282e10dfe09bc0a5815710220c94198800d0f82080460787f48663055c408826f064a052c1128b86864b15245158a4306750b8619887f500061e541378b3d0e4228ac170881109920d3a170c26f06621fd4001832514561e5459e872102ae0b8418582af02110d3e1f7837300710cc61988325864a14f440d433186620bd219ec26f044a08e44b88720866322fc408826f075a1f0419888ab011a1e54515822503de30ec240814b0c1a1d0219dc08310350cc60568549010602cc40d4325815a15242cf80b30f2909be1378817064a1e5404187a4864b09bc40b85ab1031027e10c809e86430e64063426f87fa09bc163c09d0a6e0bda137c81917e60c94137881108fe0c843ca86ff06760c843ca86ff00061fd44cd881884df0c9428a83210f2a1bfc00187f50a9220640ab82c706620ffc13787c1090a0cf43a0897306771c84529833a867b094453a85530b7d0cee11989d086630c843ca86ff00061fd40ab83251032155422c84dd030e11e419842c782ae0c843ca83250dfe000c3fa854910320b1c23884a3077e0cec2aa845909ba0cc6198837510ed0cee23880030fea20641ff83770662139c2278977062d0cc640c857d071e0944129874114c61c82163c5490dfe000c3fa83310412206422b891f0d66115416387c1077e1d0426e8317090a07341ab80930e42) (ReplayFast.packedGroup 6 0x22ba040c5c7010205e2011cabf1481005e0638017014a0e7c4c9816302ce008c19f805105f204640c98a388047008c06e80c8818f266400b4085802e01de05282f703fe07f40438163018e0e8c0c980c7073e02941ae808500ee15d408883d3028224fc070401790de224c0b3816f002e26a417643418682008c1e8401785fa0e843df8895100a14dc40583cf002d0f4606e8196879f164c465880d0fe604e419e43a181861e4c252880e871314fc396432191ba195c3e442f9804e0e8406442e587de25ba16bc5370a72059c4c988088597072c0e28218847b08f447240f5859608f407a42cb95ca1db2160c19b08a909b6121824d0ed9099e01383af0195037e29a853705a61cb206acb3d0e1d02660b3826c80db0234300837d06320b2a022c045077e0264385806d000620041ac8045158213941cb82d6808b0114068883912aa0ab40b3883704ce0112068c04501321c2c0368003100222ac14480d10296054c0ab81e70e9a20941ac84d3137e20dc56087cd09ca0e5c16a80df1212216435a867d0da2035417181670a420a0a06fc06d137e20dc02280990e16000c40080d106b22b04272835b0f9a055c41281530e9a134c45581e70e5a037c156426793722692068c0990e1601b400188bd100101b63d08b3d0f420114133883901a208f40f6806d126d099e3d0804511c6239c126880103da15dc038806d05ee23a429982f9034615f4187826681a31cb43d086b1064203443ea883681a31cb43c386b1064203441c4883284ef09c4514827681a30f3c3a6819d0d6a19f43578621099e01143738537007a0b8c412825708fe289429c814d101e08b41098443058203440c482e50f990f3e1a88ab118762004412807907de13244f34321879e0c84429874c879f2d2402288370a72203c1df83cb82ce26e2190c04501321c2c0a484cf0d6a19a432987cd064220dc29b82c113490c8604c870b158200e440042d989a615ca022c04510021dac2a3880f01a6245a162c157058a066c22b404581321c2c00187a10ed60b644128157167a260c39687870a7620dc3dd85ab1692011441c8acb0f990b6616c82b50f9a1dac48b804581321c2c00187a10b562cf43ea8057066a20e43968045101d0b6604c870b00061dac16c8839121a274a16cc3210ca61ad43b582d90e5a0f2c04c870b00061e8447087870a7620dc5a48af302921d321e5c0990e16000c3d0836d122d0c8604c870b00061e844f083211072026438580030f420dac1f78b3d0e590c8604c870b00061e8459e872d00fa0dac1f288e885b302643858003167a1e8210ac167153a0b620cfc20b0429026604c88370a6e14e451b81671326203a04cc89310760894190889513561f34400882502a61d340cf87a1049a092c2da88390e5a20cc1f78098833f054c3a688951356067a190c89501220d6419080ef106d0c860488a3706420274407854305ed021604e8085148a035402843c986e622c209ec13d00a1018e03180968677225437d40a181420bdc052833a842b068410a8167035d0f1e117856a878302cc3fe43b78d362bfc14f437f80da0bda142c6fb0a76089e3ad85370a72059c4c987f2802b034400a4169844e05a2133c315076d05660ac8266842f085c0d3828486ef054c0b3820b03ba05da1b1c23713650ce6137836305a90cde048828a82830f4c0a0419f8f9a209419b83390f0e2c4c396819f02ba200219bc8250f9a0a24419848109960cdc1de869b06ee1a3c396890f033e200441d8091076215ec1bf82af17c607ba19bc7cd104a20cc3d28373066e2f2c40043379726309419b437792aa0ef219cc22706ee169c41c84d30ad61ad419c8801094e232a19cc2b507c62af219bc19f180e1cb20cfc233066e20cc0e68481099629343d2837307de067a19bc2b506ee169c1f2883909a60cce55f857286131034183c35506110c161748b14802b00542e64303802a2c62172c01515d9074e00a81d285c3005446b42a5802a296a146c0150c81091e00a85e8843300542e5418b802a17220bcc01510cd018e0b382e48083055c2ab84e710c614f40c3403f82ae23ca01ec1e302ae23941718167054a05da00ac28d0f7205e43f580630f9e062c12387e70a6e0c1c01e8041007e0c0c1828539002a086429d87570a6a1fbc03187cf07360f041b48a3907a10a3612387e700c61f3c18383050606010401f803d051a14d429c83c10fde00541b4878d00061bdc164c39f0c890a3612387e700c61f3c0bc87eb05c219bc43083e3060e0c141818041007e00f419b83330a6e212446386dd097a066c0ab81e308a9091e2a481790fd6018c3e783c903170f8c54f866f10c221e42b6866113d9018e456828d048e1f9c18383050606010401f803d03161b74031819b041e0b243e982d50a7e06b43f783590b0e14ca164c2470fce0aa61cb82f480c7091c3f3806302f21fac18383050606010401f803d066e151429e87570fde00142cf8ab30a221e320c5c28d0f72091c3f382c90fc6062c29e82a883170a343dc82c90fc6091c3f3818b078d0b260bc87eb06720ccc16443c7848e1f9c18383050606010401f803d078e2c8400a43c7848e1f9c29f82a98b361fba0c5c1790fd60ce4199847103160aa43f1432583761542146c24715821f9a123c063060e0c141818041007e00f429a85370a76)) (q (ReplayFast.packedGroup 6 0xb8a0ffc09106ea0d641bd8bcb06f201d41d38410822f214c0324103804614dc4174009822e0022058c0690006233c3fd4069804620bc034853b0eca14d429b82d3106501a63cd825f004620bc1568297023e008c41780050e4e0b5c382820901fe20c403484a5106501a60468023105e01a4054810280d302c417b806903fd0b5e01182c7105d0ab63cd88bf0ff6000c156425f8f36097c41d870500060b5a12fc25f052f1fec3cd800304921c1212fc25f000a09542d680230a6a20ba002c023105e0a5c1248705000a1fec001831e800b0e7c002879a873f0d8412582d6863f2cf43cd42d791561fea002c2490e0a008c41780030ff6001408f42978a6a20ca124c023105e060c16b876483070c7c011c1830f36152412480b30e0a26ac011815d0ff5008e2a4818304921e6c059870513561f1c19e8895052e060c3cd8549049202cc382881f056a25041f1802285772f9403242ad912a1c1214bc1830f3615240418ba883070e7c38288ff073e1c144d582bb055a0e7c3828289167a1c9c3e38183103e040414b42bb873e1c1414482f5074a0a5e15d880883070fbc23b818304720a5a1cfc2ad0a9202b459e839f0e4d0ab65aa83bf0eca0ab459e8726855b034c0718a0d05590efe5aa80d30d0d0e7e417870500062e043cd836d073e194c35a8ab50c961e0c11c83a195e601921cfc70500061e6c525836c831b06340324393810a1d421c4c38900d50c562c985ab06290e2616887070712164c385438985a21c1c25285ab0de10cc61b88329062b1c2c25286f0860b14ec14cc2d10dd906e60dc829885a314dc29c82d085f302345de806485a3059c4dc86fc8563097c032428d918a1112139c92f00c90946128806484e30d2426480b8849320cc041800682b3056403241f780061c020f3c6fd00061fca0f2c38116c22cf42a182ac83ab07542da870483ab14fc37e83350dea04e4380836102ae14fc37e83350b6a1bd40f587050492019426780c10561073e0aa86f0837b08e45db41b187c6144a0d1c4b1035902be0578b2682f30f8c2b441758336083c0d6417387d604a446840df81be1ca41b680df02e61cac394817502f2167c39641798a7a14fc0e88b210e3d05d6391871d02722f6c2cf838882e716ac39440df81be0a420b7c393113105ae26284d5051904c621983c50861048e0918131048d04f617a8834826b04d409e416582ca14ec3a841658a7214dc17b80a90f2505160e78966828300ac3b340f382ca2842072c3eb12f903761aa839306f1026e048826680cb019404d80e4807f00fc0c340a780820b4204dc0650a6e14e40b38c3080eb06840a240658e920374032859f01350196053806500ea0ef4079814101ba019409380a70e960fac3a480750e9a1d1c35c8675138e228439b83350e7d050603280a70e960fac03a83bd0e8e2a142b48783099200fc4c1410d875a0c92079caa515a1026e04d873281c313d457140dd81ba1baa03ac0750e9103763a480dd01c2129c25584a10e8e1cdc3a180f30e9a0cf45cf894102721cf43618b8681e714f406e40e181ba1d2407085930a7a1d32070c0dd01c21ccc06185450e5d03863a580e10e920194041874d0b36232c3a3873d027226ac39b40e1912a1d0a06ec74901ba1d0c1988201007e0ac206ec74901ba003439b40dd8e92080439e8065014e1d2c09c80750e8d01963a4833d06da0192053c7490b2603cc3a6409b8e92020c059874c80eb166c2da80658e9a020c399402b80ca0efc0154065805630740328275147d019606487070f3a000c3fe88bd00ea01943ce8083106e032438381b100061ff4455800502a6055c0f3825513720d6414583b506e101d606487070f3a000c3fe8083106e02340f780b102a60324383879d00061ff44558083106e0014015815703ce0d640348255127e1f8403982870c8d01a61ac80050aa62ebc29981a3062a12d4070890103ee02a404d859080cb0324383879d010620dc48c80030ffa22ac0028065005606c454e8051004a05d40bd815302ae079c12a83590aa614cc0d1830f0af61142032c02b01921c1c0e180750f92029c3ce8083000620dc3fe80dd000a22ac0868919153a07ec3948225105e07540288257024a1d240328069028220842658473011a07bc0a581731372066417d82af1102112a0a0c4a302ae0792053c581014e09cc0fe40a7814e160203ac02b00ea16041398a3d183901d606487070f3a000c3fe80dd153a01d428d882e81bb05ac45e407583862a740ea89dd0f3a020c41b80c90e0e06c400187fd000a22ac12a874903f6095c015847b044a208426581408057032438381670056145406e879d0106000c41b87fd000a0bdc17188ab153a24640d88257044a05e40e181d50e9209542a9830d1042132c03a816f0f9101d60e481e503ce01d41788311108214840d941798f3a020c41b82e308de059c0bc87c9039228520bcc7070f3a000c3fe88ab010620dc0b381b1000a05e412f825482f31c1c3ce80030ffa22ac11282e304ae020c41b892f037a154c3a4830d1042132c0b7c4810283234c1b8411987260c12088c167039207ec13982710b02285206ec16703f6059c13a89b916b100ae4178167137203743ce8083106e00ac08682d481bb202c17182750a7e0112064c085070221bc1768166818f29fc39540a59602) (ReplayFast.packedGroup 6 0x217405140c18642203426780c0815f0bd429e804481471524022808302a9017e02f80450a92020c5bb805f008a0ec42a48083015a073c41d824d0a7a04f202fc0450a92020c0aa805f06d9028616b800480bf011402f856705ae0ef406188f680bf011429e8200807f0cd43e1403d871a000200bc4cf047219a2000c0170e4e00fc06f8000802f005c00085af0e55005e0578729007a11f434f8879007e1c8c00b892700d2017a00bc017115a1c7202fc0af0e5200f423e869f10f200fc3918001124e06aa01ec001015e1ca401e86e901860a4201ec0af0e520004103870f00be1c9c06f85370079017e0578729040e1c3c0008289002e1c744558a870e5605d402f803f0e46134c29b83c702ce082c35a81e10cfa052c2a54099846a0b62000c0af0e5214dc000405f802e0ac438e403f802e22fc38e4009811a0922000c0170e3a1c4c05787290e2a1b244558225007e017c04c82430e560004387820508fa1aa434f84a50c6621e439689f500121ba404681ff10ee2c6c39184d1060500060578729002e1c74455809904861cac01f805f0e4e082c11282e302ce086c000830d0a0625d439187170296120c3064099802e1c74455803f00be1c9c105811f0ace098438782e302ce0bdc0cf8215022a085c0a381af03660ba41c3899680bf1c9c057872903220a4201fc0170e3a22ac38980af0e520264391805f099200fc03481030e2227dc35a81ef114e024423e82090dd100fe02f8567002e1c7445580af0e52047c01f829080bf0264391805f0e2602bc39480170e3a22ac11280c70996073429d870f05c6059c12b80a10c5a2e8c43782d08143005c38e867d0519026600b871d01321cac020830c8133055c00b871d03c60b0445580af0e52159c04c818f048a14ec0b3870e8133055c0f1819b002e1c7422b82c106561454455811f035221dc1b7888880bf005c38e80af0e5211c423f84850e460b1438b403f815e1ca400b871d1156090c39583a1099e1c4c171821b181a0c3435a87230cfa11fc1464017815e1ca411780a1007e005c388805f0e26028c102872d04be1c3a02fc0170e22017c0a886e880bf005c388803f045e02bc3948003040e0264389401785421cac050822f002e098438781790dd20bcc02f417984c20ccc3874017815e1ca414883390e5a005c374800306d21c4a00bc0af0e5214e400b403f86721cb40d881790e26000c37482bb02f21c4c0d880af0e5211f434f887905421cac050822f045627dc49d84bd007d05e61b482a10e5602bc39480a108fa1a7c43c81b1045e05e425e84c9007f00fc39141b186ce000c38981b106720da4396409981321c3a0d8c2a10e5602bc39480a108fa1a7c26781b086cf02bc394847d0d3e21e405082a10e561ba4606871305421cac0508879033a054438840a186ce1c4c00186e9045e1c9c0578729094a1cb4050829085770aec38843678e4e0ce42d1872c867302bc29a8728854302bc394829105422a1c00186e9066708bc17e42a185421c4c2cc872d066615043874333845e0dfc0f642f3807a037a150c00310761ba2130c0af0a761ca2117c0af0a6e1ca20d1c2d7067a09bc1ad833905e505861508550815f068c389854901061cb405986e902c202bc39181a30e2608bc2a480830e5a02cc374871d04c226ac38b426185ae1c9c09c85930e5508be0d187130a92020c19e872c834702bc16b80df0e4d05d607a88aa815f05d41b680af0b561caa057c1750512055c0d1871d015e08bc19941a382ea12842cf877c8203066c134806703460982057c1750b3e1cb416b872702ae0d841f187710a7e15b4080833517b61ad435c86e90692186c3298675138e14f4179830b059a0abc057417589420b5c39385490e26020c39680b30dd204041e489ab1196164c38b82d50e3a1cac1a483e301a208d40e684cf0ae6277c35b847b0c1e130c0ba433381ea07aa16bc51505ae16d400342d78b360b5a117c22f01a10c56042875c852f1c2400187fe84ab1c2437d83e3066508fe37a80030f79056e5dc817a820b11d423f81910009034615880d10a920c7c14b8105062a045c12a815b047d00ce0198366862b0c7c1588549052e041406886fb062a073c38481d50e150a5e18f859f0b260a5c03c82b101a2152411f8225073e02cc0ad8790873f2d4c37d43778ea21d6c00186ec80bf000c02f43518f1616ac3e541f783ee1fda18fc06911250b5e2a480830089056e11282510046056c3cf42d3824e2284570896c81a30cf406842ad8006001c3c5879f0992269c49e86810e26175401c41f783ee1e5a068c54901a20e843c140d18a920d4c068829706da0d4c0aa81cf0f3e2be438989e50a920db40468254852f01a40f740d18106034441c4255820a1e42032cacd00c906461bb80648027064400941f9832207e2127c35100c90086010806480c3064403042499516019211fc85100c9077628b8064835724740324035806a01920d4c19109dd063e0d48064830706440c741538356019208fc19104a9040e11f806481630774032406982a60192011c24f00c90016011882f00d2040c08f8023105e02c441882490e0a040c03480050e4e000c1048125046e1fec0c1876505c62bcc4558257043601941868a2104b502c6011882f00d2040c058811f8f36026408f40b1849202c4382425f84f2)))) (q (q (q (ReplayFast.packedGroup 6 0x33c0d9409d813a0e9c1c883170a6a03d40d983550a6614dc0d0409d80c2027438081131046023405f409d80c2085c1448091018a159c29d876103da0214071809d174e03f612081fc818b208c04880bf8af607b2030c289017e07dc1038217018a07b40e0822504a603f441082d701422b0451081cd0f8604841ad839706920b544a4806081fb031429b853902ce26e4402406d86fa01b406c832d01f9031605f8761051207dc29d882101a61be205fc289040e031441080bf17ae1c6a062c289040e14ec3b080bf83de027443780c502da02fc0cb41c18382208a0fdc25f03f5085e1588216832314dc0c8421781a220840bc80d11042083e14482c703ed035e100826101ad063610082750319081e047809303ed07ae0d3804481af0c7406b821e827714e429d80850ed102fe05f813b067d07a604781e8814f0d140534015802a08b201dc03b0f09073e3f68005104212043e4418d831a0872079c0f3026d070612981ec83770b8c3b440138006004a0d9c539100906763e588230ffe120c15a891a82df063c0b74199805615143b3417d80060b420bbc2d70a2a06a4001879c82eb30543cf416b83b21bc437682050e0d04fe5fd879e823f082c0b3817681eb085c1038316814f13541f4802f05660c8a04ac24702d6110a03fc00702ca1e7203cc1a7065d006e1d18198800f006c00381db160e0f32038c19d029205d2030c2d702ce0b8c13e82450505006e00d800703b60e5c1d682d5003225aa00dc00703b60e5c5e4401985ae059c09f4007800e034400d8071044a0064107819b00c201e4543879f099e02bc35a865302ae04f203cc0610036006403881cf01a2047c3cf81570af2061a030c0190036068c17a40198f2e01c40688007014e2a1c031879f00c21ad433e801900e2029c543879701a2018c03086b90cea001c0e7879f003603d43c581eb15920f8c0dd86b50ca61aec30c86af0cb601e4265822505ae1e2417a82930f2623241b2807f0572151c3a881ef05ee059c04a81c103660b34177838302f6103c0e1814b0549029e3cb801b014e1e2c0be81eb84de0bd20bec1cf00fa01c4112801b04d60f94093879f121a00cc149879280f31e5c03882250036073c03c808b014e1e2c149832504de1e4c13583e5024e00cc5d040a780e2073c003817d04da1e7c1f7896080e3006c0f6837f03da006c0e780d103d61e5c134808b034601c408f80a70f3d07ae0f681eb0296073c0ec875100f2006c17a808b04fe09bc1a982ac84ff006c0e780d1000e23f408f83e50f161e7c149890d05a61e4a0bec007056a23f447083530f3d047e11c826a8037006c19a8bc88037047c29e80070f1611ec06884a102ae1f5448681eb06921e7c11284cf07c602bc4ef86b50386186c0be8adb0036117c173411f8a7a1e2c00387970faa04e45d040e381c6047a0a1c0e3028503de07183ba800303dc00040fd81fa0002011c023000100d601a800081e303c4000413b82760002129c2530001092e12580008117022c000408f811e000206bc0d70001036606c800084fb15fc1de40458b22011213dc369008909e619e804484eb09ec022426184fa011212fc27f008909761408044849b09d402241a7834e0112122c58d0089090613c8044845f168c022422b8b2a0112114c5990089089e2c980448437167c02242178aba0112103c55b008908062af804482e708dc0b940e189820382018c209006102ae11480aa80cb0f940324101841e0402036c35900d907fe2b1835e80bf0cf402f41f98b26017a0f0c01316ed076608381d883b7004c3c841d98ea20764103879c83631f2416b87c6826b04d400040ab84ba02aa0d7c6e305ae1b820d4c70705ae1c12059c7b305ae1ec2037c3710089019603e812701d1004e03287fd0a6e004a031c2410001004e03287fd0026066c03185390a660d743f9406380ca1ff425280450b0e018c009406580261294022854901660cea009c4a5008a0a243fb806500261ff416b87fb03f21dd419e823500de29f43de406f80261ff42528045016626ac37d4013812e01bc0028065094a011429c80850df608242ca8012820721e414a406f8a92019425280450512145403783ab02060814104875b06821bea081c4a5008a004c142406f80de03fe4aa800080df01940e687f708fe129402282330a76089c37d8209151e0dc2032c065063e1bea032c4a5008a0f040d482090fee0194002806f0eee08ac4bf406f81fe129402281030abe087c037824881ff12940228279012d019610484a5008a0e3c07f8064835724f400041a984e61ffa032c0650001067e1c78044831f0e7402241798a761d820aac3c7063d054604f880a81930ee42a380c90ecd051e1158a40817b049c03e81090a260abc2fc866f017a17bc072413d88ae07bc1578079164d04ae14b879e80731d6c01c86ec822b131422240df81061e72049c0930001031e1aa839513b503062cf805e815f0f8c2b940ad85861d72051c3e30255017e16b8005008a017c2a48083015a21740e7405f8146017c0228549010602b40e7836d015e152429f81390642154429e81d0815f14fc06884cb0a9220341d289ab0f960d2409e804f89f6013a051c05f06c20b5c2a48045015e0ee41d2837301a2001405180c703b614fc06040c78f862014411834908260f8c26788c68147) (ReplayFast.packedGroup 6 0x18c1ac804880ab096412d404984020364299821f044209d425d8182804700fc00080210016023c011883b06b2012404d83af01e20de2024c0a102820d3c07d402381ae028405981af106a0504047823503b60f8c04c86af0d6a1ae431086530cea20ec031878304b2084c0c08189014606c4013802312c60124405832115f501261b282b900b9008e08d80cb01920c82005c0d70042000401f84cb039a002c0a080230092024c56088ad03da018c3c180550e121da43e584810242234c1cb8257018a203202ac1cd099627dc35d86b70c66183c34d86f50eaa04bc0f7829f0296095c5c382e28093073426581db06ee04ac11a80af02721aec35a823f0c6619f402b868b04ae022c171820d03dd008e005814101ae0004010803f011e26ac0118b9103b601243e5805503dd012609c875503de248c17e400b81ae00840e6803f099600040f9800b0092017c41a870702d608d44c3405f8126034c56081ed00c61e0c18981f3099627dc4c786b7020e183c34d86f48093002c0498021007e132c06b80011076018c3c18259004620d40aa86b715fa183c08d869b04ce1f22011c09306b203ba005c0d70042073401f84cb0002076c00180230e121c1c3638235015e04e435d823f0c66186402b8a7900920a6c151898b04aa048c12b87830572178c02f817f0015008e01f81db01ae00840e68001011e20ec0318783004620d41f1813912c61f2408d80270196151c1904023972200fc4d589b503e61afc3e58b8705ea0e9439d400984a20022010c27300fe008c00182b103b5007600181db028201a40bc8203003a00843c1402380460c7c384402380fe000401f80750562008a01ac3eb120d008e01e80050142076c06e84bd006a008c241810501f900d60348035016205ac37a89f104ba2a6a058c1dd0322305a01ac20500d20f8c05885371092047c32986ed0d6a2c3c0b6402380d20014058854d0d3e21e40a380f902da008c3778153006a033a07cc54d01f21a7a06ec03d01ba120c082800501fb01ac0ee818c81bb00f403481db07c6001405880a101ba081429b85391236047c3ae82af056a05ac1618c1681bb01cc01e407580fe000401f80750079036e168816a80eb0c1403a85370a7214ec0428315013e1d5203ac27102d901ce0ed83e310ad01be113822b105d016602c804480db0d8403a8265158a111a02fc20100c6087202dc03f08fe0012000c27b000100f6068831f0e0d0006037806d00be046402d876906b222ac0b180010562038c100824101fa14cc1718287036d00061ac803d0126063c09a837d063230e429b800100e60bda02dc07f00da036c104803f00be037411b81250562067c02d41979466096c12b82e280b7134c02d800481bb036c036805f00fe00f40cb809301ba06840cf80048343082401f81cd020618ac345853704ae0b8c519419782f2017a0c7c03d01260de206dc0db02321bb4168806c823314ec036c06f00da09e40a0406d831e036c02f807f007e07cc13c8707106a05ac2698235032e2d444c781cd0f060804036812511a20f5c08c419784f203ea036c063007a024c1ac806c831f063c0688140831f036c02f807f03e609e4383883502d605e40cf8237024a2dac12d82f915ad05e601180930491036e02f837501220d641bc837b125a0ea406d40f58a720c5202fc07f03b6000c01f817900be03d40cb812d047e06840c7839b0716000c03541a180fe017c0ed81970a72079a0cbc00304f21c1a02fc19700bd063629d8754825b08d4269848308c1017e02f82c7146501e616a853700f1017e096805f005504b602f812c82f301fc0ed8003031a05e416881db000601ac0bcc17903b5063603f818d032f063c164418d83b6000c13c831f03ce14e4383417980060344383416d80d2008c0f4416382c607ea03cc16700f1043e06b85390a760e4a028c25d00a103d6198870881af001c3ce40cf8046063406b8050817f18b435a810f17a6072c0e9409d849a0b8a01fc03f0f2e0274410853b0ec202fc126809d0bd6208205fc09d0a6a208204ec0d1013a208c01f8797017e089412580cf01821c041b682d71442207c3348ac10f85033e04e8823007e1e5c125822505ae034451087f7176e030438040bf85ae20ec38080d1013a208c51088ab03da1fdc0de808a813b00fc2d5879680c3022c459403f842e027441082d7103e07340418061046600fc05f8701024a041c151862b10f20b5c40f822704f2052441140bf842e0274410808300c2017c113812905ae207c41183eb02921ae433a89c713561f0a01fc09d00c2085c05f8805010a208416b881f010608cc380822704f2208c5108669007d02fe04e8821042e0b5c40f81cd0106018411980cf017e1c0409282a30c5621e413c8061042e027441082d7103e020c07a40bf813a208416b881f0106018410b805f017e18ac43c80f4819f027441082d7103e020c0308217019e18ac43c816d01ea017a0b6c09d10420b5c40f808300c2085c14481f700ae0d64046828b06b603d60a482271045033e04e8821042e0b5c40f81cd00c208cc05f8701024a0a7c12b80c58a860b8a05fc09d1042085c16b881f039a0184119805f025222d414f409d82f2083c0d984a500c202fc3808125013a085c119808d13f603740898823018a2744115881e818b08ac3f640bf813a)) (q (ReplayFast.packedGroup 6 0x2a007c22f001701fc0058021000200fc007801f002a11fc4d780290dea0e2413887088053073423f84cb025200a410282c70eaa1a6c526869703b619d404889c706b228cc1eb80428053073423f823310d5005600f8001001e15240058021046604a401f80050052005401584830a6e082c0d3802f097a135426984c50dca1ed409f854d10d61aa435381c3038a072c31986750a562f541a184310262042c170402f8a9201dc29b8483046604a4435854d038a072c354869f0d4e1a9431985d9121e21e433a80a717aa0aac01a82570dca1c24171803b0ed208041318045081a10b421883dd0606025408a82b7005d00ae3e581130de900a6007803f004208ac29b8047005200aa023c21505c6058c12e8a98805700fc010800b0466003c00f822b0a92011c0ed809106b200ac60b8175090602dc2c4402b812200ac241854d0d3e243c5824047801600041f28361007e0084007801f04560674096802b8a7601ca00fc001001e00fc2a4800b0042007c28a847f135e00ac1c483aa8057007c28a800f0a9200041d58027003e003c0058021000200fc29b81c90056076c04883af06b20d5c044832705e20c5a015c47f09960f9429d853912360abc04280ac803f0004007800b000a005400f802b03b614dc0d3808d00be08ec089813280570d8429d8078803f007c007402989a604ea00fc027000a14dc024401584560012008c53b06ed003e005802104660004094803f002a003c00884cb039a006c014806303b6007c01a83eb02e61aec35b86330c1e0a7c34d82570dea041c171847300a5007e0e684cb00c6076c11981290e121f2c240869b0692234c34c869704ae18cc33a842b0862041c20682e3003e257a014c02902ba076a014c1cd099600a417a82fd074a017439d402987ca0734265823308e629343e586d30f4600d407089df0d6e1ae41a683470c1e19d428e84fd0a8a1d540528084803714540e787c9106a0d245854011846604a400280a1016606c40a0802b106a134c01a83eb0d761ad435c86330bb219f433a801b035205ac1b180b915420d2c02a802904ae10343c1820103d611dc3688443002200be0a682df031602ea00dc0a1106a134c01a86b50cfa06c400d81db012207bc0a580b9088a0b74224401b89a600d435a83eb0ac9003e00a800b000204a4010803f001e006c26581cd004a076c56081410e0e20d41018172804b0d84001812b0e0e015c5b6401b85b608cc0948005014202cc0d781a902ee0504015883503b2134c01a83eb02e6015405f86bb0d6e1ae40e281cb0f0619f431986090cea08041b1804d04ae086400d81a700b1006e31d801b01ce03a4066807b0446171c0bf814d02be175a00dc02d005e065415e8448801f008400781cd000200fc2658015001608cc09489ab028220d401a81730d7618cc0fa829e801f009c00a800b0042000400284a90036076c47680911076026c04485f301c6050c193851b0402140c17f80f7001e06940ff401b800200fc0108015014220d4269800b006a1ad432986bb0c121abc31083eb028206bc0598129010e01443c18201006200142548027001e14a400d82af06c9003e050802b000a12a4013817b02b600940da80470096088c0a1800e80a308cc4b18259042602ac0e281cb030a02041654015801600841198001007e00540378051044e050438387c9040602d2031c361047e01762408a4c80a30084000800b002a01bc01f82270e0e000c0ed87070282080c11987590c56243c00184cb0a8e24e44058395011a27ec1bd857b06220abc0f882f1029611cc2254015801600841198001025200fc03781cd002a01440ed809103f22ebc0a087c90f0609641db4051802a008403781cd007e132c0058001044e14540e78a4d0f910056010806f0002002c00a81db11da20ec2bd8088802b00fc4d581410f661b8c41d82430f060054018c54702a100560e681290466096414f862f0c1e18ac48786290c42132c5ab8473088605340a7851d057213d400a401b8602006c17d402592ba056a005c0ff0042000401f800b0a9200c4002806900ba00943848297027e018c3e5853b0ed2058c29b805080c704bc24185370a9a1aa434f8633121e01b414e8257037607cc01d806301b22512036c093044a163c0f8814b06b201b2012c4d30a7601d403c8537012615240d3805f011605ac10a82e302c60092045c235053204bc0cb407983b605f41bb4051842a0b8c012c02500a101d62a48075012601e43aa8121076a14dc1e540798a92120c081869f0a9a01de10480da80eb076c096823e80bf0d541ca81b9037e0dea02ec05d0276002a02ec03f0042002c018800500d2023c03a81db06b2017c03b803f0042002c018800500d201d402e81da80ef14ec0054075825a14ec29b8073013e03d2039c75500ee01e2024c09f042a28ca018c03f001615240108001099611fc024806900621c2414b813f025e05a404989d10a9a1e14112869f03e2243c0a5835916ae01b2018c53b00620a62034c16500150126000800b004200fc0878049011e0d6429d805d00bf026c1d7837901e2236a02ec34f01e9012609d81db08fe132c11a8073025a0f8c29c8205070a02143ae853700470abc161875480170084000803f01ae002c00280a1106a050401584d3046a008c0bb81a902d6076c09780550f06) (ReplayFast.packedGroup 5 0x8f4000405382020002028c0c7000101060208000809f0564000404d83c60002025c187000101260cd8000808f0c2c000404590ee0002021c171000100fe42f800080771a4c00040398ede000201ac8e7000100c647280008057115c000401980320afa014c1570001009e25180008047127c0004021912a000200dc8bf000100662208000802b020c06b400180420002005c1df04ed000600084a501ae045c0008535002a000404180d706da006c0008029007e005404180d70046132c01380c100e21adc35c860f0cea002c0158349059e07445ba80190dda039406a402b800214fc29e82a90f7d009e01480150002020c06b8023003600fc018813900161d6c015802705ea0bdc05483b280630004011800b0eaa14fc3df853d079500a600a80010106035c1b680150002020c06b80290a82009c0e885ab16ea00643b44029802a078401480010036005404180d7007e0d2401882f50b56079440683a50e1223f458b4031807e006c265804f000100a600a800101060d44011c0150046009c0864023802a000404180d70052009c060801b007e008c11c893b0d6a194c0888541007100a600a80010106035c1b68001002a008c04180d701820cd42d587ff0e120f0c40640238002020c06b802306da00c2011c0010106035c0118031000200a404180d704960cd401a81110a82035201ac001172a00fc00d847309962b0a018c001010600bc06b40298002020c06b824b14de0004041806101ad009e29e80008047092c45540218a6a000200dc0010a6a006a00fc24b0355006e00282d7002b0504005c5410003000408b800a801f086c1148834800300fc00a800f000a132c00d80290016007c04e80010042008c11c81490d7219d401380310a761bb43348754806314e429d86ed0eba1d6c1848aa0804f06f40354023813a0a3a010c0290016007c04e803f00360054000800f000a016c265813b04720fac29c80230042025c048835901d5008601a80310fe60e8c01381c90042032a01ac091013e1fca011c139070a14ec0118a3280630724133813703ae03ca014c00b003e027400d853b01a9006e00a801f0016000401f800f000a132c01a801b0436050441a87070472052433486b90f9219d45db87fd1542103418380fa803700d401f800f000a132c0058015003e000410d87b30dc6050441a823907d6052435a86b70cfa183c01887fd01220d6401483370f92073c00d83990692029c0a281c71016231c58089b5022900c6000803f003e04e401887c8806b002c10d802f84960842015c0c30eb500a601381c911da099c010c5f30b0203ca00fc5370016086c0cc40158452))) (q (q (ReplayFast.packedGroup 4 0x1c000802a800f000c2a4801504f1000600182d700360044002800d025600040ed80d1005e001c0e6854902520092008c00303a2006c0248551002200c4008800303a2154410d805905ae006c00280d10002005c1f280390e121f2c03e8127138e19bc430836b055e00a4023403981a208e45d881d4802f1ffc3de80170df50046014801080632d940d68067061e12c401f401180060744018400180061524000827906da0052000c00303a2006c0248001001a0042000c00305ae006c002801f000e076c095800301a208d426783e30ae61ad432981d1009200a40004031808e014c17585508007000c0b38871008900ae00d8049009a0046014803a80070044015879d0036000c3fe402b806209ec008803101be0ca4015402f897a133c027402b802200a401588930e0d00ae00880df00aa1e0c0268049005200ac017801b0ffa03b441a40118042006c018853504f60042018c05b008200c4024804b06be00e202dc03100361ff402d879d0007000c010870680b7006c01887fd106a0f8c024804d00aa00a4025802f00561e0c01084bd055e08c4383857100fa1ad43298b26806300c4010801b002100c601a801b00920134014804b004200ac25e82af0062092c29d875b0ed20424376404b8052012a000c13d000101660d1800080ab) (ReplayFast.packedGroup 3 0x3a002c01f001a01543c182310006001410d822f0e0e20bc3e48acb0cd21ff4267824e800b00d4002800304f5001600380c1003e0014384800b0ffe01f41f28127000e0cd410d80331019002e5608006800b0004003802305ae007c1f580d1066a058410d8ac1000a133c29f87f30dfa015c05e4007804200041768007106a002c1474007800e002e01380290015001e0038381003e0b6c02a800d0e0e1d9c3fe8783046201f409383eb156a238427f82a705ca1aec3378609022e00dc032811d063600b42a086350031003629b8000800f023402840038a7a000600185490002001c00a8226800f000c2d580018022)) (q (ReplayFast.packedGroup 2 0x6c00380090255001e003800d0036004c00182270e0d0026002801b03b6003400380130352002411a84cf015e1ad43298b0d008900260048001001a00f4068800700260504001800b032605bc07d4009800a0034068803d000e004c004801d1069002e18c8042800f01fc002c021000609ec002800d0006) (ReplayFast.packedGroup 0 0x4200140018279000200340cc4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h44 h58 h59 h64 h73 h84 h90 h92 h122 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4139,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R Z1392 u92 92) u123 123),Z2373,Z3439⟩,⟨Z458,Z1598,Z2659,Z3782⟩,⟨(R u7 Z716 7),Z1870,Z2831,Z3954⟩,⟨Z1025,Z2170,(R u59 Z3230 59),Z4061⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4155,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1498 u89 89),Z2415,Z3589⟩,⟨Z525,(R Z1631 u64 64),(R u84 Z2688 84),Z3860⟩,⟨Z765,(R u37 Z1912 37),(R Z2884 u64 64),Z3973⟩,⟨Z1100,Z2257,(R u128 Z3298 128),Z4078⟩⟩,⟨⟨(R u7 Z316 7),(R u90 Z1532 90),Z2541,Z3654⟩,⟨Z587,Z1749,Z2755,Z3882⟩,⟨Z802,(R u101 (R u71 Z2000 71) 101),(R u59 (R u57 Z3012 57) 59),Z4010⟩,⟨(R u71 Z1175 71),Z2275,(R u128 Z3316 128),Z4107⟩⟩,⟨⟨(R u71 Z363 71),Z1558,Z2630,Z3750⟩,⟨(R Z649 u69 69),Z1834,Z2791,Z3931⟩,⟨(R Z942 u20 20),Z2117,(R u121 Z3149 121),Z4044⟩,⟨(R u84 Z1226 84),Z2340,Z3372,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1413,Z2377,Z3458⟩,⟨(R u73 Z470 73),Z1606,Z2675,Z3820⟩,⟨(R u7 Z723 7),(R u37 (R Z1888 u5 5) 37),Z2837,Z3958⟩,⟨Z1032,(R Z2217 u123 123),(R u128 Z3241 128),Z4065⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4159,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1503,Z2435,Z3614⟩,⟨(R u73 Z535 73),(R u128 Z1647 128),(R u84 Z2692 84),Z3864⟩,⟨Z774,(R u101 Z1936 101),(R u128 Z2905 128),Z3977⟩,⟨Z1117,Z2261,(R u128 Z3302 128),Z4087⟩⟩,⟨⟨(R u71 Z322 71),(R u90 Z1537 90),(R (R Z2566 u49 49) u58 58),Z3665⟩,⟨(R Z597 u92 92),(R (R Z1760 u66 66) u97 97),Z2764,Z3897⟩,⟨(R (R Z833 u25 25) u49 49),Z2028,Z3052,Z4014⟩,⟨Z1191,(R u37 Z2291 37),Z3322,Z4111⟩⟩,⟨⟨(R u71 Z370 71),Z1563,(R Z2642 u123 123),Z3756⟩,⟨Z678,(R Z1844 u44 44),Z2797,Z3939⟩,⟨(R (R Z969 u67 67) u81 81),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4048⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2344,Z3384,Z4127⟩⟩⟩,⟨⟨⟨⟨Z61,Z4147,Z61,Z61⟩,Z1461,Z2385,Z3495⟩,⟨(R u90 Z482 90),Z1612,Z2679,Z3828⟩,⟨(R u71 Z745 71),(R u101 Z1895 101),Z2856,Z3964⟩,⟨Z1076,(R Z2222 u123 123),(R Z3263 u123 123),Z4070⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4163,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1510,(R (R Z2460 u44 44) u64 64),Z3618⟩,⟨Z558,Z1723,(R u101 Z2729 101),Z3874⟩,⟨Z778,(R u101 Z1940 101),(R u121 Z2942 121),Z4001⟩,⟨(R u7 Z1143 7),Z2265,(R u128 Z3306 128),Z4095⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u90 Z1544 90),Z2583,Z3708⟩,⟨Z609,Z1791,Z2770,Z3909⟩,⟨(R (R Z885 u20 20) u26 26),Z2050,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4035⟩,⟨Z1202,(R u101 Z2316 101),Z3331,Z4115⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1584,Z2647,Z3760⟩,⟨Z694,Z1854,Z2804,Z3945⟩,⟨(R u84 Z1006 84),Z2154,(R (R Z3183 u58 58) u61 61),Z4053⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2356,Z3413,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4151,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1475,Z2407,Z3534⟩,⟨Z503,Z1627,(R u84 Z2683 84),Z3832⟩,⟨(R u71 Z751 71),Z1905,Z2878,Z3969⟩,⟨Z1091,Z2253,(R u128 Z3294 128),Z4074⟩⟩,⟨⟨⟨Z293,Z4167,Z293,Z293⟩,Z1520,(R u121 Z2516 121),Z3633⟩,⟨(R Z570 u44 44),Z1729,(R u101 Z2742 101),Z3878⟩,⟨Z791,(R u37 (R u7 Z1974 7) 37),(R u59 (R u57 Z3002 57) 59),Z4006⟩,⟨(R u71 Z1169 71),Z2269,(R u128 Z3310 128),Z4103⟩⟩,⟨⟨(R u7 Z340 7),Z1554,(R Z2592 u122 122),Z3715⟩,⟨(R u73 Z631 73),(R (R Z1817 u67 67) u97 97),Z2780,Z3923⟩,⟨(R u90 Z908 90),(R u121 (R u73 Z2100 73) 121),(R u121 Z3138 121),Z4040⟩,⟨(R u84 Z1215 84),Z2330,Z3339,Z4119⟩⟩,⟨⟨Z440,Z1592,Z2652,Z3764⟩,⟨Z701,Z1866,Z2810,Z3950⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2166 u122 122),(R u128 Z3199 128),Z4057⟩,⟨(R (R Z1388 u89 89) u92 92),Z2366,Z3433,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1400,Z2374,Z3443⟩,⟨(R (R Z465 u9 9) u26 26),Z1600,Z2661,Z3783⟩,⟨(R u7 Z719 7),(R u37 Z1873 37),Z2832,Z3955⟩,⟨Z1027,(R (R Z2192 u41 41) u44 44),Z3231,Z4062⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4156,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1499 u89 89),Z2420,Z3599⟩,⟨Z526,(R Z1632 u64 64),(R u84 Z2689 84),Z3861⟩,⟨Z768,Z1931,(R Z2885 u64 64),Z3974⟩,⟨Z1101,Z2258,(R u128 Z3299 128),Z4079⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u90 Z1533 90),(R (R Z2562 u49 49) u58 58),Z3656⟩,⟨(R Z593 u92 92),Z1750,Z2757,Z3884⟩,⟨Z808,Z2011,(R u59 (R u57 Z3013 57) 59),Z4011⟩,⟨Z1182,Z2276,Z3318,Z4108⟩⟩,⟨⟨(R u71 Z365 71),Z1559,Z2632,Z3752⟩,⟨Z652,(R Z1839 u44 44),Z2794,Z3933⟩,⟨(R u84 Z948 84),Z2135,(R u121 Z3150 121),Z4045⟩,⟨(R u84 Z1227 84),Z2341,Z3373,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4144,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1416 u20 20) u26 26),Z2379,Z3477⟩,⟨(R u90 (R u73 Z472 73) 90),Z1607,Z2676,Z3823⟩,⟨(R u7 Z725 7),(R u101 Z1889 101),Z2839,Z3959⟩,⟨Z1038,(R Z2219 u123 123),(R u128 Z3245 128),Z4067⟩⟩,⟨⟨⟨Z261,Z4160,Z261,Z261⟩,Z1504,(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨Z538,(R u37 (R u1 Z1666 1) 37),(R u84 Z2693 84),Z3866⟩,⟨Z775,(R u101 Z1937 101),Z2908,Z3978⟩,⟨Z1128,Z2262,(R u128 Z3303 128),Z4089⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1538 90),(R Z2567 u58 58),Z3670⟩,⟨(R Z598 u92 92),(R (R Z1761 u66 66) u97 97),Z2766,Z3901⟩,⟨Z864,Z2029,(R u59 Z3061 59),Z4015⟩,⟨Z1196,(R (R Z2299 u41 41) u61 61),Z3325,Z4112⟩⟩,⟨⟨Z386,Z1579,(R Z2644 u123 123),Z3757⟩,⟨Z681,Z1846,Z2798,Z3941⟩,⟨(R u84 Z997 84),(R (R Z2143 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4049⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2345,Z3385,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4148,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1469 u25 25) u61 61),Z2388,Z3506⟩,⟨(R u90 Z485 90),Z1614,(R u84 Z2680 84),Z3829⟩,⟨(R u71 Z746 71),(R u101 Z1896 101),Z2858,Z3965⟩,⟨Z1079,Z2250,(R u128 Z3291 128),Z4071⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4164,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1514,(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨Z560,Z1724,(R u101 Z2732 101),Z3875⟩,⟨Z785,(R u37 (R u7 Z1962 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4002⟩,⟨Z1151,Z2266,(R u128 Z3307 128),Z4097⟩⟩,⟨⟨Z334,(R u90 Z1545 90),(R Z2588 u122 122),Z3710⟩,⟨(R (R Z625 u5 5) u9 9),Z1799,Z2771,Z3915⟩,⟨(R u90 (R u84 Z901 84) 90),Z2056,(R u121 Z3132 121),Z4036⟩,⟨(R Z1205 u20 20),(R u101 Z2317 101),Z3333,Z4116⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1585,Z2648,Z3761⟩,⟨Z698,Z1855,Z2806,Z3946⟩,⟨(R u84 Z1009 84),Z2158,(R (R Z3184 u58 58) u64 64),Z4054⟩,⟨Z1341,Z2361,Z3415,Z4132⟩⟩⟩,⟨⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1477,Z2408,Z3540⟩,⟨(R Z519 u9 9),(R Z1628 u64 64),Z2684,Z3854⟩,⟨Z758,(R u37 Z1906 37),(R Z2880 u64 64),Z3970⟩,⟨Z1092,Z2254,(R u128 Z3295 128),Z4075⟩⟩,⟨⟨(R u7 Z304 7),(R Z1525 u26 26),(R u121 Z2519 121),Z3635⟩,⟨(R Z571 u44 44),Z1732,(R u101 Z2745 101),Z3879⟩,⟨Z795,(R u101 (R u71 Z1988 71) 101),(R u59 (R u57 Z3003 57) 59),Z4007⟩,⟨(R u71 Z1171 71),Z2271,(R u128 Z3311 128),Z4104⟩⟩,⟨⟨(R u7 Z341 7),Z1555,(R Z2593 u122 122),Z3716⟩,⟨(R u73 Z632 73),Z1818,Z2783,Z3925⟩,⟨Z917,(R u121 Z2102 121),(R u121 Z3142 121),Z4041⟩,⟨(R u84 Z1220 84),Z2332,Z3351,Z4120⟩⟩,⟨⟨Z451,Z1594,Z2653,Z3776⟩,⟨Z702,Z1867,Z2811,Z3951⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2167 u122 122),(R u128 Z3200 128),Z4058⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2368,Z3434,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1401,Z2375,Z3452⟩,⟨(R u73 Z467 73),Z1603,Z2664,Z3801⟩,⟨(R u7 Z720 7),(R u37 Z1879 37),Z2833,Z3956⟩,⟨Z1028,Z2200,(R (R Z3235 u61 61) u64 64),Z4063⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4157,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1500,Z2430,Z3610⟩,⟨Z529,Z1634,Z2690,Z3862⟩,⟨Z770,(R u101 Z1932 101),(R u128 Z2887 128),Z3975⟩,⟨Z1102,Z2259,(R u128 Z3300 128),Z4082⟩⟩,⟨⟨(R u71 Z320 71),Z1534,(R (R Z2563 u49 49) u58 58),Z3661⟩,⟨(R Z595 u92 92),Z1752,Z2760,Z3885⟩,⟨Z809,Z2022,(R u59 (R u57 Z3014 57) 59),Z4012⟩,⟨Z1184,(R u37 Z2278 37),Z3319,Z4109⟩⟩,⟨⟨(R u71 Z366 71),Z1560,Z2636,Z3753⟩,⟨Z675,(R Z1840 u44 44),Z2795,Z3935⟩,⟨(R u84 Z950 84),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3155,Z4046⟩,⟨Z1232,Z2342,Z3380,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4145,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1418 u20 20) u26 26),Z2382,Z3481⟩,⟨(R u90 (R u73 Z476 73) 90),Z1608,(R u84 Z2677 84),Z3825⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),Z2843,Z3961⟩,⟨Z1051,(R Z2220 u123 123),(R u128 Z3246 128),Z4068⟩⟩,⟨⟨⟨Z264,Z4161,Z264,Z264⟩,Z1508,(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),Z2700,Z3868⟩,⟨Z776,(R u101 Z1938 101),(R u121 Z2939 121),Z3979⟩,⟨(R u7 Z1132 7),Z2263,(R u128 Z3304 128),Z4091⟩⟩,⟨⟨(R u71 Z331 71),(R u90 Z1539 90),Z2577,Z3675⟩,⟨Z599,Z1765,Z2767,Z3905⟩,⟨Z871,Z2031,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4016⟩,⟨Z1197,(R u101 Z2304 101),Z3327,Z4113⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1580,(R Z2645 u123 123),Z3758⟩,⟨Z686,Z1852,Z2799,Z3943⟩,⟨(R u84 Z999 84),Z2145,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4050⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2346,Z3386,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4149,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1470 u25 25) u61 61),Z2389,Z3528⟩,⟨Z493,Z1617,Z2681,Z3830⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),Z2859,Z3966⟩,⟨Z1088,Z2251,(R u128 Z3292 128),Z4072⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,Z1515,(R u128 Z2471 128),Z3620⟩,⟨(R Z568 u44 44),Z1726,(R u101 Z2738 101),Z3876⟩,⟨Z788,(R u37 (R u7 Z1971 7) 37),(R u59 (R u57 Z3000 57) 59),Z4003⟩,⟨(R u71 Z1163 71),Z2267,(R u128 Z3308 128),Z4099⟩⟩,⟨⟨(R u7 Z335 7),Z1550,(R Z2589 u122 122),Z3712⟩,⟨(R u73 Z626 73),(R (R Z1813 u67 67) u97 97),Z2772,Z3918⟩,⟨(R u84 Z903 84),(R u121 Z2093 121),(R u121 Z3136 121),Z4038⟩,⟨(R u84 Z1209 84),Z2325,Z3337,Z4117⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1586,Z2649,Z3762⟩,⟨Z699,Z1858,Z2807,Z3948⟩,⟨(R (R u84 Z1017 84) u92 92),Z2161,(R u128 Z3186 128),Z4055⟩,⟨(R u59 Z1348 59),Z2362,Z3427,Z4133⟩⟩⟩,⟨⟨⟨⟨Z156,Z4153,Z156,Z156⟩,(R Z1495 u89 89),Z2409,Z3545⟩,⟨(R u73 Z522 73),(R Z1629 u64 64),(R u84 Z2686 84),Z3858⟩,⟨Z759,(R u37 Z1909 37),(R Z2881 u64 64),Z3971⟩,⟨Z1097,Z2255,(R u128 Z3296 128),Z4076⟩⟩,⟨⟨(R u7 Z306 7),(R u90 Z1527 90),(R u121 Z2525 121),Z3645⟩,⟨(R Z572 u44 44),Z1734,Z2753,Z3880⟩,⟨Z799,(R u101 (R u71 Z1997 71) 101),(R u59 (R u57 Z3010 57) 59),Z4008⟩,⟨(R u71 Z1172 71),Z2272,(R u128 Z3314 128),Z4105⟩⟩,⟨⟨(R u7 Z344 7),Z1556,Z2594,Z3739⟩,⟨Z635,Z1830,Z2784,Z3927⟩,⟨Z928,(R u121 (R u73 Z2106 73) 121),(R u121 Z3143 121),Z4042⟩,⟨(R u84 Z1221 84),Z2333,Z3352,Z4121⟩⟩,⟨⟨Z453,Z1595,Z2655,Z3778⟩,⟨Z703,Z1868,Z2813,Z3952⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2168 u122 122),(R Z3209 u122 122),Z4059⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2370,Z3436,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1404,Z2376,Z3454⟩,⟨(R u90 (R u73 Z469 73) 90),Z1604,Z2674,Z3806⟩,⟨(R u7 Z722 7),(R u37 Z1880 37),Z2834,Z3957⟩,⟨Z1030,Z2205,(R u128 Z3239 128),Z4064⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4158,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1502,Z2432,Z3613⟩,⟨(R u73 Z531 73),(R u128 Z1636 128),(R u84 Z2691 84),Z3863⟩,⟨Z771,(R u101 Z1933 101),(R u128 Z2900 128),Z3976⟩,⟨Z1109,Z2260,(R u128 Z3301 128),Z4085⟩⟩,⟨⟨(R u71 Z321 71),Z1536,(R (R Z2565 u49 49) u58 58),Z3663⟩,⟨(R Z596 u92 92),Z1755,Z2762,Z3895⟩,⟨(R u1 Z817 1),Z2025,(R u59 (R u57 Z3015 57) 59),Z4013⟩,⟨Z1186,(R u37 Z2285 37),Z3321,Z4110⟩⟩,⟨⟨(R u71 Z368 71),Z1562,(R Z2641 u123 123),Z3754⟩,⟨Z676,(R Z1843 u44 44),Z2796,Z3937⟩,⟨(R u84 Z952 84),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3158,Z4047⟩,⟨(R u90 Z1331 90),Z2343,Z3382,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1447,Z2383,Z3483⟩,⟨(R u90 Z478 90),Z1609,Z2678,Z3827⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),Z2855,Z3963⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2221 u123 123),(R u128 Z3247 128),Z4069⟩⟩,⟨⟨⟨Z267,Z4162,Z267,Z267⟩,Z1509,(R Z2459 u64 64),Z3617⟩,⟨Z557,Z1712,(R (R Z2722 u49 49) u61 61),Z3873⟩,⟨Z777,(R u101 Z1939 101),(R u121 Z2940 121),Z4000⟩,⟨(R u7 Z1137 7),Z2264,(R u128 Z3305 128),Z4093⟩⟩,⟨⟨(R u71 Z332 71),(R u90 Z1543 90),Z2579,Z3689⟩,⟨Z602,Z1773,Z2768,Z3907⟩,⟨Z883,Z2034,(R u128 Z3095 128),Z4034⟩,⟨Z1198,(R u101 Z2307 101),Z3328,Z4114⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1583,(R Z2646 u123 123),Z3759⟩,⟨Z688,Z1853,Z2803,Z3944⟩,⟨(R u84 Z1000 84),Z2152,(R (R Z3182 u61 61) u64 64),Z4051⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2348,Z3390,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4150,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1472 u25 25) u61 61),Z2392,Z3531⟩,⟨Z499,Z1623,(R u84 Z2682 84),Z3831⟩,⟨(R u71 Z749 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2866,Z3968⟩,⟨Z1089,Z2252,(R u128 Z3293 128),Z4073⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,Z1516,(R u128 Z2477 128),Z3632⟩,⟨(R Z569 u44 44),Z1728,(R u101 Z2740 101),Z3877⟩,⟨Z790,(R u37 (R u7 Z1973 7) 37),(R u59 (R u57 Z3001 57) 59),Z4005⟩,⟨(R u71 Z1167 71),Z2268,(R u128 Z3309 128),Z4101⟩⟩,⟨⟨(R u7 Z338 7),Z1553,(R Z2591 u122 122),Z3713⟩,⟨Z628,(R (R Z1814 u67 67) u97 97),Z2773,Z3921⟩,⟨(R u90 (R u84 Z905 84) 90),(R u121 Z2096 121),(R u121 Z3137 121),Z4039⟩,⟨(R u84 Z1213 84),Z2329,Z3338,Z4118⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1590,Z2650,Z3763⟩,⟨Z700,Z1859,Z2808,Z3949⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2164 u122 122),(R u128 Z3188 128),Z4056⟩,⟨Z1384,Z2365,Z3430,Z4134⟩⟩⟩,⟨⟨⟨⟨Z159,Z4154,Z159,Z159⟩,(R Z1496 u89 89),Z2414,Z3582⟩,⟨(R u73 Z523 73),(R Z1630 u64 64),Z2687,Z3859⟩,⟨Z764,(R u37 Z1910 37),(R Z2883 u64 64),Z3972⟩,⟨Z1098,Z2256,(R u128 Z3297 128),Z4077⟩⟩,⟨⟨(R u7 Z315 7),(R u90 Z1531 90),(R (R Z2537 u81 81) u97 97),Z3651⟩,⟨Z579,Z1735,Z2754,Z3881⟩,⟨Z801,(R u101 (R u71 Z1999 71) 101),(R u59 (R u57 Z3011 57) 59),Z4009⟩,⟨(R u71 Z1174 71),Z2274,(R u128 Z3315 128),Z4106⟩⟩,⟨⟨(R u71 Z362 71),Z1557,(R u59 Z2611 59),Z3741⟩,⟨(R u73 Z644 73),Z1831,Z2788,Z3929⟩,⟨Z932,(R u121 (R u73 Z2109 73) 121),(R u121 Z3144 121),Z4043⟩,⟨(R u84 Z1225 84),Z2335,Z3353,Z4122⟩⟩,⟨⟨Z455,Z1597,Z2658,Z3780⟩,⟨(R u7 Z710 7),Z1869,Z2815,Z3953⟩,⟨Z1023,(R Z2169 u122 122),Z3211,Z4060⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2372,Z3437,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
