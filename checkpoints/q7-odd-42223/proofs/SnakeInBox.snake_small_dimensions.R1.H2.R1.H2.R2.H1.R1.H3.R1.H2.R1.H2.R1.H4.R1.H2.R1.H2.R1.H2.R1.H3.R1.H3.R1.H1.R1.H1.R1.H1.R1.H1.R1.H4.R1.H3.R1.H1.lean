import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2446505 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2031702) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 15101272217) (lf 3350935)) (node (lf 1433759) (lf 3959873587) (lf 129757741613220) (lf 3187075)) (node (lf 10604478619) (lf 8389042205) (lf 9298240007368016167084) (lf 131951596797976)) (node (lf 55528894275619) (lf 128107132035271) (lf 1974497) (lf 102266795671606))) (node (node (node (lf 13221601413) (lf 138553901154406) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 16980386013) (lf 3244363)) (node (lf 7674638256168252833928) (lf 1396149973036711958) (lf 128108608659625) (lf 10200743943)) (node (lf 990878240020267148) (lf 12819292319) (lf 9372026984762365821102) (lf 126454307012636)) (node (lf 95119098552453) (lf 15705161932) (lf 3227913) (lf 13893058618))) (node (node (lf 40134926082057) (lf 12819243183) (lf 139652943691934) (lf 3440993)) (node (lf 10537312389) (lf 12416639145) (lf 9150666052579047833768) (lf 1695751)) (node (lf 14966579355) (lf 581699) (lf 16712016089) (lf 131952670539816)) (node (lf 56627600613411) (lf 1712335) (lf 3522847) (lf 2031683))) (node (node (lf 86321394720901) (lf 11216124826914795126800) (lf 7181475939) (lf 3539303)) (node (lf 18143619751945) (lf 1531963) (lf 68727060930637) (lf 17046683655)) (node (lf 10805813401) (lf 1630279) (lf 69826438225983) (lf 138550008840236)) (node (lf 8486285992611741450374) (lf 1810629) (lf 3309873) (lf 15301640271)))) (node (node (node (node (lf 10872733828) (lf 126458870415456) (lf 10872733828) (lf 10872733828)) (lf 1400875) (lf 136903761928345) (lf 3227973)) (node (lf 3288473609) (lf 1482805) (lf 1612349146651181094) (lf 3416479)) (node (lf 2214830101) (lf 69823216705591) (lf 62129856929895) (lf 92369446043676)) (node (lf 29139809902597) (lf 7969930299079227113608) (lf 3195139) (lf 13893025846))) (node (node (node (lf 188423) (lf 139654083887216) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 16980353181) (lf 3359063)) (node (lf 29138736029715) (lf 105015777091735) (lf 136904835915977) (lf 11274616839)) (node (lf 4228128799) (lf 105015911309487) (lf 62129722499121) (lf 139648446742556)) (node (lf 125905424130181) (lf 7315628109) (lf 3244303) (lf 126456320278586))) (node (node (lf 92918464454789) (lf 12819226791) (lf 53332690051105) (lf 3539297)) (node (lf 30238247673875) (lf 136901614297257) (lf 109412288176133265261609002) (lf 15033171975)) (node (lf 53328528793629) (lf 55530236715013) (lf 8389615707) (lf 98967589650476)) (node (lf 56628540137507) (lf 1712209) (lf 3227943) (lf 13893173320))) (node (node (lf 112711552966797) (lf 11879702697) (lf 1876069) (lf 3375473)) (node (lf 10330573015638421454856) (lf 12752216234) (lf 132507057873125) (lf 94568200896536)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 1720444884026638398) (lf 12080144436)) (node (lf 22542605918217) (lf 120960776175764) (lf 3506485) (lf 16107044943)))) (node (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 102815948431523) (lf 1810525) (lf 3375433)) (node (lf 82209907429036952849055752) (lf 101167217803412) (lf 130857454854342) (lf 3539325)) (node (lf 121506840682651) (lf 69823216672799) (lf 69826572574767) (lf 102265050841116)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 3326211) (lf 126456051843126))) (node (node (lf 1237127) (lf 1062944631225090188) (lf 69825498701915) (lf 3490135)) (node (lf 10182728842672787832836) (lf 104465954168982) (lf 136904835899593) (lf 12080021511)) (node (lf 4228112407) (lf 1564857) (lf 1657386792661942320) (lf 102265856147496)) (node (lf 125906229436549) (lf 15906611405) (lf 3490065) (lf 139650460008506))) (node (node (lf 92919001391241) (lf 1450033) (lf 53332555735073) (lf 3457381)) (node (lf 47832447000599) (lf 16711622837) (lf 130857723322538) (lf 15435874311)) (node (lf 53328528777233) (lf 125907840344261) (lf 8523833403) (lf 109962706092076)) (node (lf 100616656707747) (lf 53331750363153) (lf 3457321) (lf 126457259802696))) (node (node (lf 253959) (lf 16174686381) (lf 1603340847750594596) (lf 3482023)) (node (lf 6789122479188201341064) (lf 104466155389082) (lf 139104127639725) (lf 10201096216)) (node (lf 11208532131) (lf 44535120453701) (lf 2089209) (lf 12080300084)) (node (lf 1333091880732491784) (lf 12617996333166656798742) (lf 3424567) (lf 16912449615)))) (node (node (node (node (lf 10000343173) (lf 138553766936676) (lf 10000343173) (lf 10000343173)) (lf 129205167055019) (lf 53332555702301) (lf 3490121)) (node (lf 11879456905) (lf 12148048020) (lf 1071984270166769830) (lf 3441023)) (node (lf 720662262378037388) (lf 12819325103) (lf 132507192090855) (lf 13892812828)) (node (lf 99517413499043) (lf 12175328519692063703106) (lf 3482023) (lf 139650191573046))) (node (node (lf 22541666164741) (lf 7449485359) (lf 69825364451415) (lf 3277151)) (node (lf 99516071190661) (lf 12416639157) (lf 136905372803241) (lf 12482723847)) (node (lf 10805829783) (lf 1515681) (lf 1007715) (lf 11274993704)) (node (lf 8412526037914533249156) (lf 663631) (lf 3424537) (lf 15033172035))) (node (node (lf 7379382255801213173892) (lf 62125695672361) (lf 12986944728738332016672) (lf 3408231)) (node (lf 100066162565254) (lf 16711622825) (lf 59930565189677) (lf 2031623)) (node (lf 88521357631641) (lf 15369609413) (lf 16980484317) (lf 125355869110316)) (node (lf 127005875314855) (lf 8855446076609906966672) (lf 3309867) (lf 704591))) (node (node (lf 1187975) (lf 3691421747) (lf 130307766132901) (lf 3424627)) (node (lf 7969822190145161576584) (lf 8389091373) (lf 139104127590573) (lf 10201251864)) (node (lf 1351717) (lf 99135164195684672269221896) (lf 2072817) (lf 131953475846196)) (node (lf 101716705222823) (lf 48934106505241) (lf 3522875) (lf 15033172054))))) (node (node (node (node (node (lf 1106053) (lf 16912449622) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 16711885001) (lf 3547567)) (node (lf 927837191354318982) (lf 3691405347) (lf 1892455) (lf 3219847)) (node (lf 12483543195) (lf 8388976669) (lf 8855504637150434525356) (lf 16644243480)) (node (lf 29140078370853) (lf 128107668906183) (lf 1144052860462170336) (lf 12214362166))) (node (node (node (lf 11074183301) (lf 139653412798566) (lf 11074183301) (lf 11074183301)) (lf 3288703019) (lf 15101304989) (lf 3260747)) (node (lf 1543675923) (lf 1396146124410372118) (lf 136905372803303) (lf 10201653272)) (node (lf 990879889489035404) (lf 17114325175) (lf 1974385) (lf 131951865233436)) (node (lf 125905692598437) (lf 5436448837) (lf 3326221) (lf 12482953274))) (node (node (lf 79791760533807327459983364) (lf 11745452199) (lf 1843297) (lf 3473761)) (node (lf 12147990677) (lf 12416639129) (lf 9150666052578913616040) (lf 1695879)) (node (lf 12819095703) (lf 811075) (lf 16712016057) (lf 16644374568)) (node (lf 30239724216359) (lf 1695943) (lf 3178785) (lf 16912449603))) (node (node (lf 95117487743109) (lf 97318524526761) (lf 6778806307) (lf 3359083)) (node (lf 48929945329673) (lf 4228341787) (lf 68727060930605) (lf 17046757502)) (node (lf 10805813393) (lf 56630687899719) (lf 1720444884832075870) (lf 139649520484396)) (node (lf 8486322024707295297670) (lf 1810581) (lf 3375413) (lf 15302516836)))) (node (node (node (node (lf 1089541) (lf 131956428636256) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 1117015867454455960) (lf 3211591)) (node (lf 5435957257) (lf 3557072917) (lf 1612345298024710182) (lf 3441021)) (node (lf 6241361941) (lf 69823216705583) (lf 69826572574827) (lf 94568469331996)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 3227907) (lf 12214517814))) (node (node (node (lf 319495) (lf 16913465468) (lf 319495) (lf 319495)) (lf 792728653582860428) (lf 139103053652125) (lf 3408215)) (node (lf 15944596496389) (lf 105015642742935) (lf 136904835915945) (lf 11275395112)) (node (lf 6375612447) (lf 140200551866551) (lf 1657386792662171728) (lf 94569274638376)) (node (lf 99517413499013) (lf 15906513101) (lf 3260687) (lf 131953878499386))) (node (node (lf 92919001325701) (lf 16040452263) (lf 53332690018385) (lf 3375461)) (node (lf 47830433718291) (lf 136901614297241) (lf 16040960235) (lf 15033491552)) (node (lf 53328528793625) (lf 11953832472922519257092) (lf 8389615675) (lf 100067101294636)) (node (lf 56628540203047) (lf 53331750395977) (lf 3375401) (lf 13422477384))) (node (node (lf 918820095555379332) (lf 11879686313) (lf 59930162520133) (lf 3408241)) (node (lf 10330573015638421438472) (lf 12752216218) (lf 132507057873069) (lf 98966247473176)) (node (lf 2617548835) (lf 113263121064070) (lf 17114718399) (lf 109963242962996)) (node (lf 1333091880732508196) (lf 1540282755513507910) (lf 3522869) (lf 16107823216)))) (node (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 129204227498147) (lf 68725987057755) (lf 3408201)) (node (lf 9731940489) (lf 12349513892) (lf 130857454854310) (lf 3359103)) (node (lf 86322065875085) (lf 11732412989545260630046) (lf 69826438324327) (lf 10469531676)) (node (lf 95119098552483) (lf 647245) (lf 3350935) (lf 131953610063926))) (node (node (lf 1368199) (lf 1062946280693858444) (lf 69825498701911) (lf 3539287)) (node (lf 86321931657349) (lf 101167352037526) (lf 136904835899561) (lf 12080701492)) (node (lf 6375596055) (lf 1564849) (lf 1657386792527724592) (lf 109962437656616)) (node (lf 6641602578041397330052) (lf 14832738445) (lf 3178773) (lf 13422362691))) (node (node (lf 110511187435657) (lf 62125695688749) (lf 12986944728738600517712) (lf 3506533)) (node (lf 47832447049751) (lf 136901614280873) (lf 1941613) (lf 15436144742)) (node (lf 53328528744465) (lf 15369576645) (lf 2072701) (lf 13892943916)) (node (lf 127004935774371) (lf 62128917192721) (lf 3506473) (lf 131954818023496))) (node (node (lf 647199) (lf 132503030833297) (lf 1603336999258325028) (lf 3539313)) (node (lf 7969714099905612644488) (lf 3959857197) (lf 132507057823949) (lf 109961363914776)) (node (lf 11476967587) (lf 40136939708425) (lf 2089201) (lf 123157382692916)) (node (lf 97318121824421) (lf 1777753) (lf 3473719) (lf 16913129596)))) (node (node (node (node (lf 11074084997) (lf 139653278580836) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 68725987057693) (lf 3539273)) (node (lf 14026940553) (lf 1499191) (lf 130857387475110) (lf 3473791)) (node (lf 8117288054694580748428) (lf 12819325087) (lf 132507192058031) (lf 10469687324)) (node (lf 125905692565667) (lf 1695949) (lf 3547567) (lf 12482797626))) (node (node (lf 22541666230281) (lf 4228243495) (lf 69825364418591) (lf 3318163)) (node (lf 10268876933) (lf 101717107974313) (lf 136904835670185) (lf 12483354682)) (node (lf 12819112095) (lf 1450145) (lf 1007667) (lf 123156577386536)) (node (lf 8412526040113757855876) (lf 647239) (lf 3473689) (lf 15301640259))) (node (node (lf 7379454313395251101828) (lf 62125695672337) (lf 12986944727638820388896) (lf 3424615)) (node (lf 1253401) (lf 16711622809) (lf 68727060930661) (lf 2031751)) (node (lf 10805829789) (lf 13758931077) (lf 16980476124) (lf 126455380754476)) (node (lf 127005875298467) (lf 1810649) (lf 3522861) (lf 1695830))) (node (node (lf 1302673) (lf 3959857203) (lf 129757943210180) (lf 3506547)) (node (lf 7969822190145161560200) (lf 8389091357) (lf 130307497500845) (lf 123155503644696)) (node (lf 24741763391523) (lf 12101460469257547055112) (lf 2072801) (lf 16644472884)) (node (lf 97318121824393) (lf 53332287234073) (lf 3178813) (lf 15301640278))))) (node (node (node (node (node (lf 1335429) (lf 17046683734) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 14564270233) (lf 3178821)) (node (lf 1187857) (lf 3691405331) (lf 61029808365639) (lf 3375485)) (node (lf 1286173) (lf 1423205655862673436) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 24741763391493) (lf 128106595131529) (lf 3162371) (lf 109963377180726))) (node (node (node (lf 13221798021) (lf 16644964464) (lf 13221798021) (lf 13221798021)) (lf 90673421184014633310388236) (lf 16980353229) (lf 3293515)) (node (lf 1220629) (lf 1396149973036613654) (lf 132506789404873) (lf 10469212167)) (node (lf 1302559) (lf 17114325167) (lf 62129856946225) (lf 16644276252)) (node (lf 99517145063557) (lf 7315497029) (lf 3162383) (lf 123157785346106))) (node (node (lf 79791760605864921497911300) (lf 12819226795) (lf 53332690051161) (lf 3490145)) (node (lf 12147925125) (lf 16711622839) (lf 1925227) (lf 704519)) (node (lf 14966579351) (lf 1613893) (lf 136904768684216) (lf 138549740404776)) (node (lf 56628003282983) (lf 1827023) (lf 3359011) (lf 17046683715))) (node (node (lf 95118293082253) (lf 11879702701) (lf 7181492323) (lf 3211631)) (node (lf 10330573015638421454868) (lf 94905178124557991190806554) (lf 62129722466349) (lf 85772107743256)) (node (lf 15100813469) (lf 98530627489893313900199942) (lf 1720444884832075838) (lf 100067638165556)) (node (lf 1384489) (lf 1613973) (lf 3391797) (lf 15435874383)))) (node (node (node (node (lf 1409359877) (lf 16644833376) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609451) (lf 6376104027) (lf 3227975)) (node (lf 5436088337) (lf 1387137825643986964) (lf 1612349146650951718) (lf 3473789)) (node (lf 88521223397525) (lf 69823216705567) (lf 69826572574823) (lf 98966515908636)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 3252619) (lf 123157516910646))) (node (node (node (lf 581639) (lf 17047683198) (lf 581639) (lf 581639)) (lf 1062946280693907620) (lf 1826911) (lf 3424599)) (node (lf 29139004497941) (lf 855785096552431766) (lf 128108608430249) (lf 11543085063)) (node (lf 2080595991) (lf 140200551866543) (lf 1657386792662171696) (lf 98967321215016)) (node (lf 125906229502117) (lf 15906480325) (lf 3293455) (lf 16644522042))) (node (node (lf 110511187370117) (lf 16040583343) (lf 53332689952801) (lf 3391845)) (node (lf 30238650343447) (lf 12416622761) (lf 15906726059) (lf 15301640199)) (node (lf 18143888220177) (lf 11953940561512599404548) (lf 8523833451) (lf 102266124582956)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 3408169) (lf 123158724870216))) (node (node (lf 918828891648401540) (lf 97318390276241) (lf 59930162274341) (lf 3441009)) (node (lf 119307817394327) (lf 104466155389082) (lf 139104127639781) (lf 100065759117336)) (node (lf 6644097059) (lf 126457663250566) (lf 140203706269886) (lf 12080242740)) (node (lf 1333088032240467976) (lf 1540282755513507862) (lf 3359031) (lf 2031695)))) (node (node (node (node (lf 4630814725) (lf 131956697071716) (lf 4630814725) (lf 4630814725)) (lf 129205167038635) (lf 53332555816989) (lf 3424585)) (node (lf 11879456909) (lf 12349513876) (lf 1071984270166769830) (lf 3383707)) (node (lf 121506572230797) (lf 11732696719070832476190) (lf 69826438291503) (lf 109961632350236)) (node (lf 99517145063587) (lf 745551) (lf 3416479) (lf 16644489270))) (node (node (lf 1630343) (lf 3288719399) (lf 53332690001951) (lf 3391835)) (node (lf 99516339658901) (lf 855785096552431766) (lf 128108474212521) (lf 12214255623)) (node (lf 6375858207) (lf 1564833) (lf 16175194349) (lf 11274936360)) (node (lf 8412526040113757855906) (lf 15906480269) (lf 3375385) (lf 1695811))) (node (node (lf 110512261243017) (lf 62125695688745) (lf 12986944728738600517664) (lf 3539301)) (node (lf 100615985504407) (lf 136901614280857) (lf 62129722712165) (lf 16107044871)) (node (lf 10625473221738958618640) (lf 13490495621) (lf 8389501021) (lf 11543429164)) (node (lf 100617059377319) (lf 123709085524113) (lf 3522857) (lf 16644636744))) (node (node (lf 647215) (lf 11879653521) (lf 13134568224772871192612) (lf 3359091)) (node (lf 7969822190145161576596) (lf 3959857181) (lf 132507057627309) (lf 10201194520)) (node (lf 11476983971) (lf 48933166948361) (lf 2089185) (lf 125356405981236)) (node (lf 92919941079177) (lf 53332287348809) (lf 3506487) (lf 17046683727)))) (node (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 12839492372788972978204) (lf 3162443)) (node (lf 11879587985) (lf 34638307581975) (lf 136904835916005) (lf 3506559)) (node (lf 990879889489084564) (lf 17114325179) (lf 140203773485287) (lf 123155772080156)) (node (lf 125906229436579) (lf 1925325) (lf 3383707) (lf 109963645616186))) (node (node (lf 40133852274697) (lf 7449468967) (lf 105784551419033653416149022) (lf 3375457)) (node (lf 12147957909) (lf 101717107974297) (lf 9150666052579048063176) (lf 13422362631)) (node (lf 10671579287) (lf 104465954111648) (lf 811059) (lf 125355600674856)) (node (lf 1368103) (lf 778319) (lf 3490073) (lf 15435874371))) (node (node (lf 7379454317793297612932) (lf 62125695639569) (lf 8302034753247350751392) (lf 3457383)) (node (lf 13745439023113) (lf 136901614182553) (lf 62129722662989) (lf 16912449543)) (node (lf 10805829785) (lf 15369543813) (lf 2089087) (lf 131952938975276)) (node (lf 127005875364007) (lf 1777861) (lf 3178801) (lf 15033172047))) (node (node (lf 1433745) (lf 3557187619) (lf 129757943210148) (lf 3252619)) (node (lf 1269787) (lf 3557138461) (lf 139104127393965) (lf 125354526933016)) (node (lf 29139809902627) (lf 12101460473106039095304) (lf 2040049) (lf 138550545711156)) (node (lf 6789194545579406164104) (lf 15101272265) (lf 3211583) (lf 15435874390))))) (node (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 16711884953) (lf 3195205)) (node (lf 2214731785) (lf 3959840803) (lf 1612349146651181126) (lf 3391869)) (node (lf 2214830107) (lf 1564735) (lf 1957999) (lf 139648178307096)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 3187075) (lf 12214460470))) (node (node (node (lf 73735) (lf 138554572243056) (lf 73735) (lf 73735)) (lf 97318390292621) (lf 14832738461) (lf 3342667)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 132506789404841) (lf 10470088732)) (node (lf 2214846487) (lf 17114325151) (lf 62129856716849) (lf 138548935098396)) (node (lf 125906229469349) (lf 5167947789) (lf 3211535) (lf 125356808634426))) (node (node (lf 84122371432581) (lf 16040452267) (lf 53332690051153) (lf 3514795)) (node (lf 1237015) (lf 101717107875993) (lf 7449960547) (lf 1106006)) (node (lf 1318945) (lf 55530505183301) (lf 8523849851) (lf 139649252048936)) (node (lf 56628540153895) (lf 1958095) (lf 3211559) (lf 13422420040))) (node (node (lf 95118293049477) (lf 132503030849709) (lf 6913024035) (lf 3285391)) (node (lf 10330573011789929414664) (lf 105015911211163) (lf 68726792429613) (lf 92369177608216)) (node (lf 10805780625) (lf 98531217785703672605851654) (lf 1720444884831944766) (lf 102266661453876)) (node (lf 26940786663461) (lf 14832836757) (lf 3473717) (lf 15436734566)))) (node (node (node (node (lf 4630585349) (lf 138553498501216) (lf 4630585349) (lf 4630585349)) (lf 102816082665643) (lf 12765696389844770185242) (lf 3342663)) (node (lf 5436219409) (lf 101716973625493) (lf 13208364209366475784230) (lf 3506557)) (node (lf 88521223397517) (lf 69823216672815) (lf 62129856897071) (lf 100066027552796)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 3285391) (lf 125356540198966))) (node (node (node (lf 1122439) (lf 139654889193596) (lf 1122439) (lf 1122439)) (lf 1062946280693907596) (lf 53332690034775) (lf 3473751)) (node (lf 29138736029701) (lf 104465954168998) (lf 132506789388489) (lf 11543830572)) (node (lf 6375596059) (lf 140200551866527) (lf 13577312605488510795824) (lf 100066832859176)) (node (lf 125905692565637) (lf 13758931085) (lf 3326223) (lf 138550948364346))) (node (node (lf 110512261111941) (lf 8781505959783715651750) (lf 53332555800657) (lf 3424613)) (node (lf 47830836387863) (lf 12416622745) (lf 16040943787) (lf 15301927012)) (node (lf 53328528777241) (lf 13758963909) (lf 8523833435) (lf 11543273516)) (node (lf 96218610196643) (lf 62128917192777) (lf 3424553) (lf 125357748158536))) (node (node (lf 647185) (lf 11879686289) (lf 1603340847750594628) (lf 3457393)) (node (lf 119307280507017) (lf 12550750362) (lf 130307900350637) (lf 102264782405656)) (node (lf 87650737709102135901454371) (lf 1646665) (lf 2089213) (lf 13893009460)) (node (lf 1333091880732508168) (lf 1540279456911376406) (lf 3408183) (lf 2031823)))) (node (node (node (node (lf 9463472261) (lf 16644866148) (lf 9463472261) (lf 9463472261)) (lf 102816082649251) (lf 68725987057741) (lf 3457353)) (node (lf 10805715081) (lf 101167217803412) (lf 127558852591782) (lf 3408255)) (node (lf 121506572181645) (lf 12819325111) (lf 110620845065368920025317422) (lf 10469629980)) (node (lf 125905424130211) (lf 876623) (lf 3449251) (lf 138550679928886))) (node (node (lf 1122313) (lf 4228259887) (lf 69825498701855) (lf 3178845)) (node (lf 10537345173) (lf 104465886920854) (lf 136905372803273) (lf 12214919222)) (node (lf 86441664369572614550798358) (lf 1515697) (lf 16175177961) (lf 13892911144)) (node (lf 8412490009117514285188) (lf 1695823) (lf 3408153) (lf 704579))) (node (node (lf 6198790635083801870468) (lf 26941055115281) (lf 12986944728738600452128) (lf 3359079)) (node (lf 86871620378758) (lf 12416524441) (lf 62129722712109) (lf 16107233392)) (node (lf 10625756950164884652048) (lf 125907571875973) (lf 1711436586065690716) (lf 123156845821996)) (node (lf 127005338443943) (lf 8855446076609906966728) (lf 3195179) (lf 138551887888456))) (node (node (lf 9961593105864873607174) (lf 16174686377) (lf 1603340847750348836) (lf 3391859)) (node (lf 7969822186296669536392) (lf 8389091381) (lf 139104127590605) (lf 13892780056)) (node (lf 93469629776035) (lf 12101460473106039095364) (lf 2072825) (lf 126455917625396)) (node (lf 128104447402149) (lf 53332287348761) (lf 3522871) (lf 17047347326)))) (node (node (node (node (lf 11074117765) (lf 16644882534) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 15101305037) (lf 3195211)) (node (lf 14027202705) (lf 1396149973036711974) (lf 128108608659657) (lf 3539327)) (node (lf 990879889489084556) (lf 12819292335) (lf 8855513644349823500462) (lf 125354795368476)) (node (lf 99517413531813) (lf 1925327) (lf 3211529) (lf 12482895930))) (node (node (lf 40134926016521) (lf 7449600047) (lf 123160269275294) (lf 3408225)) (node (lf 99516339626117) (lf 136901614297269) (lf 8855486620552901755048) (lf 13422878792)) (node (lf 12819095707) (lf 565315) (lf 203417839222834) (lf 126455112319016)) (node (lf 30239321546787) (lf 909391) (lf 3522841) (lf 16107044931))) (node (node (lf 9887797112474236461060) (lf 11215841098488869093392) (lf 6913040483) (lf 3506535)) (node (lf 18143619768329) (lf 9150418326558640242840) (lf 62129722662957) (lf 16912539772)) (node (lf 88521223381137) (lf 1026932878649892996) (lf 69827243663423) (lf 16644407340)) (node (lf 6715398561535624495238) (lf 1777813) (lf 3211569) (lf 15034081376))) (node (node (lf 1695889) (lf 3557187603) (lf 127558718357668) (lf 3449251)) (node (lf 102815008792731) (lf 8389042221) (lf 9298240007368016167116) (lf 126454038577176)) (node (lf 55528088969251) (lf 12101460473106039078920) (lf 2040033) (lf 139650057355316)) (node (lf 8560118009301034123428) (lf 16711950553) (lf 3277119) (lf 16107044950))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x72e0e5850f0911 0x20c606883f707dd 0xa7a419c1a50011 0x20d60e384890a7a) (w 0x81241bc2d30a89 0x20ca41cc4a703b2 0x1a042ee4833832a 0x1a242f245dd8b4a)) (q (w 0x42c985909077 0x162c33e86208b23 0x194241ec0010732 0x16342c5483f8ce2) (w 0x1a0c2d3458b8002 0x163600080770b12 0x195a420c6950bd9 0x211632588438d2a))) (q (q (w 0x14fa423c6890d0d 0x78a2cac5950cee 0x106c22a467782ea 0x1dc2c985ae9093) (w 0xa8a2d7c60f0b27 0xa62425c4890a7a 0x19d429f484d8186 0x1a242db46758b3a)) (q (w 0x17aa2f2c0e70bca 0x6c400445eb8b36 0x71c244484f833a 0x214e27b83a090a3) (w 0x1a6442ac67f0c59 0x17c242cc3ed10af 0x216e34c85f18cfe 0x214a42ec4290ab5)))) (q (q (q (w 0x10cc22a485389da 0x167431483ec90bf 0x22430c4330b3b 0x1a5434948638046) (w 0xa5a432c64b0d27 0x166c2fb4867909e 0x21a605e82948bef 0xa4a32dc67f0cb5)) (q (w 0x1a4c334486b835a 0x21be296856310db 0x18fa438c3e50901 0x1512343c6870d12) (w 0x191c3224873880e 0x21d61ee847e8c8b 0xabc159814301ad 0x169c341861e90ef))) (q (q (w 0x142443cc0770732 0x1a542da487b8a1e 0xc242b345ed8bda 0x21fe34a866890fb) (w 0x172a440c1410201 0x221615188839082 0x18f2443c84f0531 0x222e2b188898d26)) (q (w 0x22363be85770ef5 0x22447c2770409 0x19fc32748918d76 0x224e35f88328c9f) (w 0x11fa44ac35308f5 0x226625a889786a6 0x222ebc6830bad 0x12c42a246af8d5e))))) (q (q (q (q (w 0x1ace35980089137 0x227613582770eb9 0x226a44fc6db0011 0x165c320489b8812) (w 0x228620485448b2f 0xa4a451c4eb0741 0x1a2432648a5832a 0x20a453c66b0c9b)) (q (w 0xf0c1c748a984d2 0x16642f348ab8782 0x22be18f82ac915b 0x20a458c1d10565) (w 0x22ce120813b8276 0x20a457c1d5115d 0xed403548b58636 0xa3245bc22b045a))) (q (q (w 0xd3c1ec48b984f2 0x80245dc38f071a 0x73e0c98263039e 0x81a100c4030a89) (w 0x1a3245ec26b033e 0xc8c15848bf8ce2 0x230e41982969183 0xe341c7835107b1)) (q (w 0xb7443948c59156 0x23260ec8202918f 0x11f2465c1990525 0x66414c44f989f2) (w 0x80e0cb8202919b 0xac2467c1d50105 0xb6410048d1862e 0x21fc32b48d38976)))) (q (q (q (w 0x8140b882068caf 0x2356349868490ff 0x3ca46bc4bb0401 0x159a46cc405016e) (w 0xc6445a48db8866 0x23762198770916b 0x237e196832f0105 0x23863c082f30e95)) (q (w 0x238e27884fd0741 0xba2472c4290ab6 0x187c1cc48e78652 0x13e60d184f891d3) (w 0x14aa475c4d30ab5 0xb3445e48ed8a1a 0x239e10788e6917b 0x1222477c53b0acd))) (q (q (w 0x91c17448f188be 0x23ce2658521049a 0x23d61b684ad06d5 0x11c247bc3d30a65) (w 0x10cc2b448f988be 0x18741cc48fb8a1a 0x65c23e45878b0e 0x23f606a80828c3b)) (q (w 0x23fe0d4835d08fd 0x16ca480c49f112d 0x405885850d02 0x16ac33385fe8163) (w 0x6d400281ba8b67 0x6ee18b82ea836b 0x7b2314c6950c51 0x71c0f54903838e)))))) (q (q (q (q (q (w 0x1d6c255872a920b 0x11dc22f818f0316 0x71c14f490788de 0x242e1e7837c9213) (w 0x11fa30ec4a10c39 0x191c2de490d86ae 0x243e09e81028b7b 0x163e1cc858f0c45)) (q (w 0x12020c2c18503e1 0x128423e462386b2 0x244e0b081229223 0x24560a7804101d5) (w 0x16ea48bc64d0b99 0x3ac48cc5d10ce2 0x188631083989237 0x173a48ec3cf08b5))) (q (q (w 0x76415745cf8cfe 0x16662cc85d0923f 0x121a490c0c30529 0x169c03b492388be) (w 0x166e2cd85be8b4f 0x24522dfc67f0b71 0xfec48e491587f6 0x16e433f8641123b)) (q (w 0x194645f86508b73 0x177403b48bf8aae 0x99404145dd84be 0xd8c245492584de) (w 0x24a60b188b4924f 0x21da495c0d10541 0x22b42e8492d83a2 0x22b60c588b88ba3)))) (q (q (q (w 0x24be06680c90b19 0x24c623284671079 0x102425d80550719 0x14de29b85829267) (w 0xacc15882490275 0x24d61e8837c8277 0x11c249bc2790545 0x245e22f8905122e)) (q (w 0x7c249cc2bf0561 0x189c1cc493b8316 0x24f616682908c4f 0x18b2457c2c1115d) (w 0x18a430845978b2e 0x24fe1bb83eb0c5b 0x39a2d0c67d0b41 0x19f4304494181a2))) (q (q (w 0x1a042c280008c13 0x250e2a385668b0b 0x5da4a2c42f07d5 0x84411549478422) (w 0x12bc23d49498326 0x25361e785329297 0x22a24a7c0510141 0x60c39e48a984ea)) (q (w 0xc7c0414951831e 0x31c1f649538642 0xabc06a88ce92ab 0x17440f548cf8562) (w 0x10cc3d145d1851a 0x24224abc7a50f62 0x62c3ac495984f2 0x1266283849892b7))))) (q (q (q (q (w 0x1da2d5c6670b55 0xc5618a85b38b66 0x1232333c25504ba 0x170a4aec1c70a1a) (w 0x5542e1c5a50d02 0x141c24d415580ee 0x114c1b883ea92bf 0x170e2e1807686e3)) (q (w 0x10ee21d843910f1 0x258618082f70e21 0x8ba4b1c21505d1 0x19924b2c3b10766) (w 0xe6428b861f0d06 0x84e10981768a2f 0x20a30fc21105d1 0xa32133c27304ce))) (q (q (w 0x27445942738a7a 0x17e630185f8813b 0x21e2332c42d0ad9 0x14ac299850b04ba) (w 0x62c480009167 0xc4a0ebc1d7049d 0x4d412e824f8b66 0x14b412a85630a5a)) (q (w 0x16ac03b45898aca 0x16ce06883ec8b57 0x1724b3c50d11e1 0xf1421f405d805e) (w 0x11061e28440887f 0x78a290c3c70a41 0xcc0ef41e38066 0x147e1e3851e83bf)))) (q (q (q (w 0x19da0f0c03303c1 0xc406c46778486 0x35e01880d681b3 0xf621ebc3c107ad) (w 0xbc02c43d98782 0x15e017805680b3 0x15b202dc02f00b5 0xb41b249698656)) (q (w 0xd9e016836686cb 0x10a1b4c02d06d1 0x9c0224043804e 0xd2e19f834a808b) (w 0x10f21a6c33f0699 0xac0e6443d877a 0x23ce1e388f2839b 0x145a498c3431261))) (q (q (w 0xa44974517877e 0x233e16388ce925f 0x14821b8c3f506e1 0x14d62b584cb0a6a) (w 0x1da2b5c5a900ed 0x16b403b45a58b4a 0x2462d8809080ef 0x5ba09bc5c1026d)) (q (w 0x18941cc416f8b8a 0x103e31a840e8733 0x14fa264c6630991 0x19ec29f45a98cf2) (w 0x5be34a816e8a7f 0x185a264c6950991 0x19c432e45ad8ce2 0x1706338866e8b63))))))) (q (q (q (q (q (q (w 0x18c22e2c6470c31 0x191c04846178c8e 0x103e344840e8123 0x16a230ac67f0c29) (w 0x180c2ed45a98cfe 0x175630185d48bb7 0x169209bc603026d 0x1a0c30345a58d02)) (q (w 0x634180008c07 0x1832303c68311d1 0x19f42e4460d8cfa 0x1de31d80768b93) (w 0x168a1ccc63b0731 0xd041b245a38c02 0xd9e1a0836686cb 0xd921b4c34106d1))) (q (q (w 0xeec1b343658776 0xda61dd836886cf 0xdaa300c6c30011 0xf0c1b6436b8786) (w 0x1866019867686db 0x22126c24d0a69 0xf0c47a4535806a 0x18c635f80088c4b)) (q (w 0x2231ac6ab0011 0x1b3c004463b8dc6 0x197635380088c8f 0x22331c6d30011) (w 0x1adc004466f8d8e 0x19de35180088ce3 0x2233cc6df0011 0x1b5c004467b8d96)))) (q (q (q (w 0x19fe451822e8cfb 0xa82340c279053d 0x62c38f468384f2 0x36407846898e12) (w 0x20c07f82ec8d2b 0x99413786a3916a 0x12602480a084cb 0x9f613e827f0b15)) (q (w 0x8ba178c32b05e1 0x282353c2e70666 0xb5c19e46ab87aa 0x35415846bf84d6) (w 0xc5c161833d124a 0x1b1e032822a8d87 0xa52365c13d01b1 0x16bc1b446df85a2))) (q (q (w 0x173c33646e38776 0x14ca474c5331147 0x6fc49748f584b2 0xfec485496b8386) (w 0x104485496d8082 0x25c61e6887892df 0x227a4b9c5ad0b75 0x216c2b24975803e)) (q (w 0x70c288829f12ef 0x25ce4b980ea92f3 0x7b230dc5d50c35 0xec497497b8072) (w 0x7c24bec0eb01ca 0x54c075497f8082 0x10dc43c49818076 0x12a424949838862))))) (q (q (q (q (w 0x261e30a8698930b 0x6f40f649899216 0x263622f848a9317 0xd9a4c7c6150cd9) (w 0x15924c8c56b0c1a 0x142c30349938a1a 0x265e42b83ea932b 0x92c29049998ac6)) (q (w 0x264a4cdc491092e 0xafc2a2499d8aa2 0x268624e847c933f 0x14b24d1c55111b5) (w 0x193423849a5914e 0x26a631485b4934f 0x50c06b49ab87da 0x11c24d6c2af0566))) (q (q (w 0x193430949af830e 0x246e48d893a9363 0x26ce1b085070921 0x256a4c4c9890ac5) (w 0x13b42ad495b8306 0x26d6436852c89db 0x26de0f581bd0925 0x252a437c50d10dd)) (q (w 0xcc415b435186a2 0x26e606380e49297 0x26ee26a846108e1 0x1b8a4dec50d0ac5) (w 0x16a434c49bf886e 0x270628384928b53 0x15924e1c7370741 0xc2e2a8830b0a22)))) (q (q (q (w 0x14cc29683cd1329 0x9741e98090932b 0xef42b140918076 0x170c0ab49c5877e) (w 0x4a4095856682af 0x2460a980908257 0x170e2bd85791015 0x271e1dc83bd08b1)) (q (w 0x14cc11e846d03d5 0x14b24e4c2550a62 0x8ec11f81eb08da 0xefc298446d84aa) (w 0xae414a49cb8772 0x26541e985a6939b 0xae414949958a66 0x27460bf8470939f))) (q (q (w 0x274e188830f0b4d 0x3aa4eac7eb0741 0x7c20a6c03b029a 0x1fcc1d0425784ae) (w 0x276619182ae93af 0x7ba4edc1cd03dd 0x7c20b5c1f102d6 0xa824eec039031a)) (q (w 0x7aa4efc29f12d6 0x6120bdc17b037e 0x5ec2c581858072 0x1eec366887893c3) (w 0x118c4e846cd8fc2 0xee41df852a93a3 0x6b40ce86ae93c7 0x13842ab49e58362)))))) (q (q (q (q (q (w 0x52c06680e893cf 0x1b543df887893d3 0x9862f0826093d7 0x124a2f0c3090ac9) (w 0x21e2252c4a503b6 0x162a4f6c6a50e26 0x27c631089ef88c6 0xa1e14384630b29)) (q (w 0x1dda2cac14b01d1 0x12224f9c76b0952 0x27d6286852d03ce 0x95412e850d137d) (w 0x242c299852b08a6 0x1a3c30a85c10c8a 0xf3c2ab868b0d1a 0x268c42d892a937f))) (q (q (w 0x21ea4d1c3090502 0x14cc29683d3079a 0x27de15f829690f7 0x77a445c88b08a5) (w 0x125c24889f98496 0x26be27389ae93f7 0x1a4c1f589b30ac5 0x10cc2b149b38c52)) (q (w 0x27fe2df864093fb 0x27d62e089f508e1 0x158c436c86d0a55 0x280e2a3850d1403) (w 0xfaa435c2d110d5 0xfb2502c65f0c2e 0x17d62fa8a078c2e 0x167e1a586030b3d)))) (q (q (q (w 0xa0e14182850001 0x282606780cb0b19 0xabc15881dd11f9 0x159247ec2c312a6) (w 0x2ac0754a0b8a76 0x16c42f94a0d8072 0x7142d78364941f 0x18822d7c489090e)) (q (w 0x872508c3650c1a 0x6441464a1382ea 0x284e1218a12942b 0x20da50bc60b06c9) (w 0x125c3d448378976 0x66c0d780089433 0x287615f82949437 0x287e0d281951121))) (q (q (w 0x3a2510c9b513f9 0x246602081f11232 0x392511c85b1325 0xaec4964a25829e) (w 0xa8c5078488925b 0x1e72513c1c70a1a 0x26a40724a298806 0x31444849a987da)) (q (w 0xa8c2f680e69457 0x17b40de84968bdb 0x149423845ed84f2 0x28be1498766945b) (w 0x121a502ca05090d 0x143447686578cae 0x28ce26f852c9463 0x14c251ac3cf0a61))))) (q (q (q (q (w 0x18a41f54a378cae 0xfc251dc63d1473 0x62c47c4a3d86c2 0x24560568914947f) (w 0xfb2520c3dd08f5 0x29160688a4387ee 0x158a4b8c3d312e1 0x7407b4a478a9e)) (q (w 0x23ec1b189969493 0x1ec43d287a312ae 0x1b8c1a38376932f 0x21e2371c4331306) (w 0x15344c14a4b8a9e 0x293628689930ad2 0x1e8a525c54d1495 0xfd43d14a4f93fa))) (q (q (w 0x28a42a24a518f3a 0x294e1b584909453 0xc1c06388590ad1 0x192242cc2af0566) (w 0xf3c22c4a558bee 0xdf44c389fc94af 0xfd41e7850d0a8e 0x15c401b87a50f62)) (q (w 0x15dc3d780f90afe 0x1e742038363058a 0x59c09d49878f46 0xb143d086bb130e) (w 0x19342d889f48277 0x151c2b186970d36 0x15c43d889570a1a 0x1e9c22f84db0afe)))) (q (q (q (w 0x4ec25d84b10e62 0x1d9a09dc5770f5e 0x11c40bc818b139e 0x14342a38588930f) (w 0x29662b887b093eb 0x193c349866d13ea 0x1ae43cf89870c96 0x136c22f84bb0e62)) (q (w 0x15dc3d784b10f4e 0x28ac4fb49f58536 0x27de0bc818b0ece 0xfd44fe885707e1) (w 0x31c3d1895706c6 0x15c409d87b10a1a 0x293c3d2413b8886 0x21942b14a4f8afe))) (q (q (w 0x117c26d850d130e 0x296e1fb87a2930f 0x27d625489f50f51 0x1eac16283f30a8a) (w 0x29443d24a5d8afa 0x248a528ca5d0afe 0x151c09d49238a1a 0x27d42b8879d0f62)) (q (w 0x15dc3d7857d0f56 0x4ee16585450f4a 0x1ebc4fac54714b1 0x24c02d4a5d8aee) (w 0xfa407d8123003a 0x106c38880b702c2 0x1a1c2294a5f8822 0x297e52f86878aae)))))))) (q (q (q (q (q (q (q (w 0x136c52e857112ae 0x1eac3ce87a7079e 0x128c254849d0956 0x15dc3d7813b0f52) (w 0xb2c2a287a514a2 0x20da09dc57f080e 0x1aec43b48378806 0x28ac4e64a5d8276)) (q (w 0x21ac3d34a2b83a2 0x1ebc27184db0e9a 0x53c424486b8aee 0x298e060889094c3) (w 0x8cc11584cd043d 0x23b210fc1a100ce 0x87c4484a65879e 0x258417f874d04d6))) (q (q (w 0x7fa10fc5770f5e 0x28c2533c4b30346 0x1e7422f83cf06c6 0x136c25584bb0f52) (w 0x2972518c5770f5e 0x265c50c4a5d8592 0xc1c2b8857d0f56 0x265e2218a51055e)) (q (w 0x1eac2a3850d1311 0x15c42be87b112ae 0x262622185770f5e 0x100c3ce836b132d) (w 0x1ea24cbc6bb0a8a 0x12c425487a7130e 0x261e2bb87af0a8e 0x28024c4c3631311)))) (q (q (q (w 0x12743d384db12be 0x1041e789890f52 0x151c4c3879d06d6 0x15f43d889570f56) (w 0x15dc3d786bb0ae2 0x1e8c09d86ef14a2 0x265c52e87310886 0xdee316837a92bf)) (q (w 0x21e2316c2c512bd 0x8024afc5110a16 0x28024c3c2c5130e 0x1e741e784530aaa) (w 0x158c34e8645130e 0x15dc3d7854714a2 0x15f43d587a30866 0x3ac0a5895e9313))) (q (q (w 0x541a649979302 0x16b40f6837f13ee 0xf3c4cb85bb0b32 0x1ae44c3879d0082) (w 0x6f409d86ef14a2 0x1ea40ed87a30866 0x1884304862d0a1a 0x15f43d589890a16)) (q (w 0x224200ac79f0f36 0x1c4453183e906aa 0x2962388c4110836 0x151c4de4015802a) (w 0x22462b887b112ae 0x744515821f0ecd 0x1c4210fc62d03aa 0x115452b879d0806))))) (q (q (q (q (w 0x1cc2388c5770f5e 0x5600a8997843e 0x27f4020852503dd 0x15c410f87b10e62) (w 0x1a4c2ea88470aae 0x114c31e86490c7e 0x4ec3778a51079e 0x10bc2a4862d037a)) (q (w 0x104c2be87ab0f46 0x8024fbc5770f5e 0x261c3984a198952 0x15c416287b111ae) (w 0x15f43d587a3085e 0x155a4fbc9f70f3a 0x27d62bb87af13ea 0x1914229857112ad))) (q (q (w 0x13841e689f50d1e 0x1ebc20b857d0f56 0x27d62218a510aee 0x1eac2858989132d) (w 0x265e2b887b10afa 0x1714231834d06fd 0x7b42e585d302de 0x9f4145820d0b16)) (q (w 0x1d9c17f80a9015e 0x1ae44c489cd0a22 0x6f452885770f5e 0x182400a80a50c5a) (w 0x265c1cc85d90c42 0xf3c4fa879f0f36 0x1e7409d86ef0082 0x15c44ab87b1130e)))) (q (q (q (w 0x1eac10f87310886 0x1e9200ac9f70afa 0x5600a813b8afe 0x7aa0b7c20b0991) (w 0x12dc3d5420b8316 0x87e29c8556841b 0x114a13ec4db147d 0x15f43d5434d9476)) (q (w 0x255c2a389990a1a 0x1e941fa85710f62 0xd8c2bb87af0afe 0x176624e85448733) (w 0x151c52f462d880e 0x136c1fa87b112ae 0x1eac1e785770f5e 0x101c3d385450946))) (q (q (w 0x1ea41b781e50c5a 0x15fc2b887a50732 0xc1c0a3833c8733 0x1bbc1cc87a28c5b) (w 0xfa21ccc6ef05b6 0x3d24c3c3450822 0x265e0b08989816e 0x12e43d4850d0f55)) (q (w 0x12cc2a249f58956 0x1e9451887a293ef 0x12cc3d587a70afe 0x101c2a287b10972) (w 0x5e40ff4a2b85ba 0x15c45154a3b837a 0x11bc4d883769457 0xe64515873086ef)))))) (q (q (q (q (q (w 0x287c3b343998dde 0x235646a89929363 0x1bbc25d82dd1141 0x1e7250fc3990f3a) (w 0x1bbc16d83991142 0x196c34c8a4e9143 0x143422f8a2b8912 0x1eac3d387a9038e)) (q (w 0x228425b84b10952 0x1e042bb87af0a8e 0x1cc41cc879d002a 0x245a1ccca59143e) (w 0x25dc34048a18316 0x125c24881bd0a0e 0x264c28689b4922f 0x26d614182a292ef))) (q (q (w 0x290a42dc85b0549 0x255c46d869d0c2e 0x1e041cc80d10f4a 0x1ebc2a3855d002a) (w 0x216c4c94a1f8aee 0x14f4245485b838e 0x18bc2fb85b10546 0xfe41b183ef0c66)) (q (w 0x1e743d183ef81a2 0x543c081c70732 0x1ebc2bf88909487 0x17c434c88918aee) (w 0xe643d180d10546 0x543c08279038e 0x1512527c57d0f56 0x14345154a5185a2)))) (q (q (q (w 0x151c00a8781038e 0x1e9c22f85770f5e 0x29441068a430962 0x293c3b385710f62) (w 0x83652184031486 0x28ae07380a50529 0xe401d828313a5 0x287c319859b1456)) (q (w 0x15c43d8895707da 0x1e6c3cf87a507ee 0x9e43b382d10d72 0x543c0839901a2) (w 0xfc201cc7a30afe 0x39c1b085b50c52 0x543c080d10bda 0x1ea42bf87a507ee))) (q (q (w 0xa0e3d18399041a 0x17dc14681e90545 0xd9c1f886330bd6 0x10401d856b0c1a) (w 0xe435c879f0506 0x255c3d283f701a2 0x1ec450f8311061e 0x8342bf87a30ae2)) (q (w 0x7a600a87810732 0x6fc3888a550545 0x3844e9800102d2 0x1ae43cd879f0076) (w 0x543c080d10072 0xa0e3d1839907ee 0x3a22f6c3f70be9 0xf4c0a9845913fe))))) (q (q (q (q (w 0xa8c0df800113a6 0x2bc05482830bda 0x1ec44ab8a1f03d2 0x1e7c2be85710f56) (w 0x34401c86b90f36 0x1e941fb80150f02 0x7a63d183990afe 0xa0e0e181bf0b19)) (q (w 0x1e944ab80d10bd9 0xe642bf87a30ae2 0x28a22c6c0150f02 0x17b60f4876705a2) (w 0xf3c1b584991401 0xa8c0de85ed06de 0x1e942a3886b0b1a 0x15fc3d889570f56))) (q (q (w 0x7a43b385710afa 0x1ea42bb87af0d76 0x1e8c0688039041a 0x7a600a87810732) (w 0x3a429985c10b75 0xc5224cc15304ba 0x295c2368561086a 0x1904495837f0a56)) (q (w 0x21042cc85ad0b82 0x3a42da85bb0b7e 0x1041fc83cf0932 0x10cc333446d81a2) (w 0x2104314892b07da 0xb44515456181a2 0x16d407380a90ece 0x27242d380010ac2)))) (q (q (q (w 0xdfc4e885330692 0x16642d6883f0b82 0xfe41e784990f36 0x11b40a580d10082) (w 0x1e9c2bb87af09b6 0x1eac254879d093a 0x7a410687a90946 0x543c080390f46)) (q (w 0x15861cc879f0d72 0x142c20984170c0d 0x151c2198a010aae 0xa8c0e185a7062a) (w 0x15842f9868d1256 0xf3c24c846d0296 0xe435c879b0f3e 0x10400a878101a2))) (q (q (w 0x1e8c254879d07f2 0x12743d384db0732 0x1ea40f484a30f56 0xe62bb87af041a) (w 0x4ea0f4c5e51159 0x26ac07440398072 0xc560a58435041b 0x158601c82d90e61)) (q (w 0x15f43d88a310f55 0x27dc2a287a70ae2 0x16363d180390e62 0x11622ddc59b01d1) (w 0x1a4c32089fd0a4e 0x1eac07485b50b7e 0xc1c19e857d028e 0x1ec44ab8547143e))))))) (q (q (q (q (q (q (w 0x110c12885770f5e 0xfdc00a878101a2 0x15842b883990f46 0x296c1cc45618276) (w 0x83209dc13b0bcb 0x287c183833d028e 0x3443d2813b0866 0x15fc16c87a30f02)) (q (w 0x541cc80390e62 0x235c529413b94b2 0x27f43d4850713ea 0x15dc3d785471122) (w 0x15fc16c87a30f4a 0x83635d80390e62 0x54c228895f0a5d 0x155c20984170b76))) (q (q (w 0x83434f8697108e 0x158435c879b0f3e 0x494135874d09c6 0x151c13a82690106) (w 0x1eac3d085710f62 0x15dc3d7813b04ee 0x1e8c06887a50bca 0x1aec01c87310afe)) (q (w 0x4ee00a87810732 0x34409d859d0cd1 0x1e942f287a312ae 0x543c085710afe) (w 0x3442ce413b8732 0x543c087a312ae 0x83652c855d0732 0x9ac3a682ff145d)))) (q (q (q (w 0x1ebc01c8731040e 0xbfc4d845618aee 0xe439885770f5e 0x3844ab87108b77) (w 0xe642f1863d051a 0x15f43d58a590aba 0x5e42bf87a50bca 0x22f43b382790326)) (q (w 0x1cc42b085bb0e9a 0x1e0409d80370072 0x1e942f2820d002a 0x16343d240158afe) (w 0xb6400a85410afe 0xfaa00ac0390e62 0x21c22c403986c6 0x69c14940878116))) (q (q (w 0x4641d9806c8117 0x56c04140e1823a 0x62c23b413b82c6 0x6060c0858a841b) (w 0xe6611c82350911 0x15aa1d9c5c90ad5 0x116c22a808f026a 0x4e407b4561846e)) (q (w 0xb1c464458d81f6 0x1614302834a8b77 0xdc22e4c3a50b0b 0x10c42294371885e) (w 0x42c22d4415882a 0x35415a45e58212 0x9d413489530106 0x1434244426985ae))))) (q (q (q (q (w 0x17b623089f0856b 0x1eb235cc3cf08a5 0x2a414646bb802a 0xfba13fc18b04fe) (w 0x6741494711838e 0x91412481768e63 0x1041fd80ea848b 0x1d363f788528493)) (q (w 0x10cc50285391331 0x15123cdc36307ea 0x9400447ad8956 0x1c6638c83a08f5f) (w 0x6a40cb8535092d 0xdac204887690a7 0x15140ec8497006a 0x112c2b1486b8956))) (q (q (w 0x1a14349850d11da 0x2802225c68d0b82 0xfa243bc445089e 0x126a448c0b7080a) (w 0x35a1c1c4930706 0x149c26448c9827a 0x281c32f44c992e2 0x255e219850d11e2)) (q (w 0x1434342884311e1 0x15f440549998aae 0x15c42be88289357 0x136c2a389989363) (w 0x155c29484529333 0x1a5c34e88470c8a 0x149c29286869393 0x151c21989c913fa)))) (q (q (q (w 0x78e43f81e28a4f 0x169c4e4c4370acd 0x136c47c49f193a6 0x27de2bb880e93eb) (w 0x1ffa502c57d0cf9 0x15f440e4a1f8afa 0x15f42bb88269453 0xac418388fa9457)) (q (w 0x255c32d80c70d32 0xcf2517c50d11e2 0x6f442c4a318276 0x21662198a2f0a1a) (w 0x28be0ca81a50cf9 0x25da521c1a7112d 0x2882527c54709b6 0x6f44784a218a1a))) (q (q (w 0xc1c33482af1086 0x143426d8a4f0a5a 0x20c09e81ba949f 0xabc0ea8a3104ea) (w 0x1d2213ac3170562 0x47a528c2f705f2 0xd5c1c54a5380ca 0x6c102438b809e)) (q (w 0x3140044a5583fe 0xc401982b294b3 0x195e32b852a94b7 0x19e252ec3630df1) (w 0x194a52fc195034a 0x185c29f4a638c2e 0x29a642284868a7f 0xaba535c5470ac5)))))) (q (q (q (q (q (w 0x20f2536c2b30286 0x249a537c3470692 0x165c1f8492788be 0x29ce1e8845894e3) (w 0x1e6a53ac0c5052d 0x137c47c4a778a1a 0x12c41004a79831e 0x29f653b877094f7)) (q (w 0xf3c4df84330d0d 0xca415749bf8a8e 0xc5c157432983aa 0xdae01a836a94ff) (w 0x137c53c88a711d9 0x104c4af8a00914f 0x2a062a384db082e 0x142c28881530dc5))) (q (q (w 0x1704322852b08b6 0x1a3434784370c2a 0x136c2ab86870d16 0x1b8e1e783fb0a8e) (w 0x125a541ca770e71 0x10cc1f64a858942 0x2a264238556950f 0x284621984311421)) (q (w 0x29540ff8193113d 0x21b643685689517 0x2002546c0c1113d 0x7645424a8f94ee) (w 0x65c0d4889e950b 0x132629484c89523 0xe8253eca7d0ed5 0x36407c4a938fee)))) (q (q (q (w 0x289254ac07b00a2 0x1722512c0d107ee 0x9fc2398471015e 0x17bc41d864d115a) (w 0x6e413c81690546 0x5e437087c50efe 0x16a2e4c7471036 0x163406c4097812e)) (q (w 0x1b8633a864a8b1b 0x7823e2c20f05d1 0x1943554a9782ea 0x48c033863a8d57) (w 0xdb601a836c9533 0xe82312c0350c49 0x1e841d04a9b8fde 0x26ae2bf89aa8f43))) (q (q (w 0x21aa1a8c4f306a1 0x12d41c544f38592 0x21ae25a8a428717 0x27b2429c4a110a5) (w 0x1fa44f547178e2e 0x161619f858493d7 0x284213ac2c104e9 0x22ac45d49ed877a)) (q (w 0x260e1de89829177 0x282221dc3bd0875 0xac1414a098052 0x25c61dc89708507) (w 0x29ba4afc3bf12bd 0x271c2b04a11867e 0x21ee4e5887a8ac3 0x132224cc3d30931))))) (q (q (q (q (w 0x278c45944c98772 0x16264e285889167 0x1406280839d0a09 0x27b2282c0071259) (w 0xec24c492d8682 0xb5c02880f08933 0x13ac28c84d09397 0x6f44e04519842a)) (q (w 0x27b62fb86549383 0xac24a3c193128d 0x5f42c54a438586 0x12dc100417d8312) (w 0x58c030812294df 0x2a7626682e880c3 0x1e0254fc20f0455 0x8641744aa185ee))) (q (q (w 0x2a8e0d882988433 0x1e5210cc3190431 0xec0744aa58afa 0x8fc2b14aa782a6) (w 0x14344d24aa98ace 0x2ab618c82ec9557 0x732557c31d05d1 0x260a558c0010b8e)) (q (w 0xa7a559c25d04aa 0xfc49a4ab58612 0x9e44f68908956f 0x20643cb882108ee) (w 0x256440949098efa 0x193c23b87750f1e 0x155c342868b1082 0x23ea484c9090a8e)))) (q (q (q (w 0x1d0439f847710ca 0x242439d87390e7a 0x1de44c987769213 0x2ae627d83a093db) (w 0x19fa55dc1991099 0xf5a33fc22f09ea 0x194050822f0756 0x1c2be8335116a)) (q (w 0x2af6002805d0422 0xbbc55fc13f0105 0x64c3638059039e 0x8440038005157a) (w 0xbbc1228abe80b3 0x84400381930d8e 0x1c03288b4839f 0x1b1e1b5849a848b))) (q (q (w 0x23cc3634abd8996 0x28246fc8df0d8f 0x237c1d5807d0276 0x5c425f8abd0742) (w 0x8bc115867f08f2 0x1402c81cf00ba 0x1661228211000e 0xbba02ec4ef1571)) (q (w 0x151c46d41cf8422 0x237e414882708f3 0x2ae64bf83cf11d1 0x844003826500b1) (w 0x66c27d862280b3 0x16602c861e8c47 0x91400382670cfd 0x84417482ef027e))))))))) (q (q (q (q (q (q (q (q (w 0x1c132894884cf 0x1b2a55ec2450422 0x26407980fb0552 0x4fc04e82410106) (w 0x12fc16d85448553 0x5c418e84070d8e 0xaa4117822b00ba 0xbbc1228267157a)) (q (w 0x16405b840705d2 0x264a02cc211000e 0x17411842a98a8e 0x15fc02c42318336) (w 0x25240fc817680b3 0x5de10888d70326 0x7e61f283e10245 0x91400382650455))) (q (q (w 0xdb21f2c21105d2 0xe261c883890952 0x20c04c809f03f2 0x276201809d0482) (w 0x9061c0849306d9 0x1d1c39f84331405 0x1cec39c87450e82 0x1ddc45687908703)) (q (w 0x28fc40a43919026 0x2941c888ed0ef2 0x17042ab84110246 0x1a6c2f5864d108e) (w 0x151c46d869f0d2e 0x34413c8a26897f 0x202c404878d08be 0x12fc40386fb0ee6)))) (q (q (q (w 0x9e422f86e0897f 0x1dc43fd87fd13ea 0x151c25f87ff0f16 0x117c06885c8897f) (w 0x20143838823038e 0x21b22e4c7991036 0x200c41084330a1a 0x172425f880f104e)) (q (w 0xc741c0c1790702 0xc1c1b786cb11b2 0x126c45a86ab062e 0xeac1d084cb0482) (w 0x99c47283890792 0x5dc00282311576 0x8bc26983e502e2 0x1c177813f013a))) (q (q (w 0x844174824503f2 0x28fa120c0590806 0x206441088fb10ca 0x22d21c4c77d104e) (w 0x108c22e44bf8136 0xe261c4880e8d57 0x7b44fa81c70f1d 0x17ac2ea864d0722)) (q (w 0x20221c8c69f0d2e 0x151c1c884791326 0x117c13c85a88d8f 0x205440e879311be) (w 0x151c363880b0ef2 0xe444c946c78712 0x200c3ff87fd0a8e 0x224405285c90d8e))))) (q (q (q (q (w 0xe460bc836f0246 0x1fec3fe81c71331 0x1c1e40187ff0f16 0x1a4c2c384390acd) (w 0x155c1a586850c0a 0xe2436385470026 0x242419f83a30e0e 0xe042e484c50772)) (q (w 0x104421380530742 0xdbc18b8391116a 0x1aac01b84d3060e 0x7e412084bf0882) (w 0xf940bc809d045e 0x4fc122823102ee 0x844174826705de 0x1c0028abb11ca))) (q (q (w 0x27d20fcc0590806 0x1d1c39f847910ca 0x1ce439e87450e82 0x110435581f90e76) (w 0x5e412084bf060e 0x914118817707ca 0xba413382ef027e 0x239402c84030422)) (q (w 0x844174831d000e 0x12a4126849282ef 0x7e419a817683f3 0x1c09f809d045e) (w 0xba41f28171048a 0x166108805905de 0x20aa04ec0071251 0x5de40b882509b6)))) (q (q (q (w 0x7e6003821104c9 0x1e5440087110e05 0xf543a1881f0faa 0x108c1ef844108ba) (w 0x160c2118123016e 0x19fc18b8aaf116a 0x1c108805903f2 0x2740e7813f157a)) (q (w 0x27630f824511ca 0x251a0e7c0590e85 0x91430f424183a6 0x2942088122848b) (w 0x20ec42388ad0aae 0x1c0c068843c849b 0x48c31380b7082e 0x1fb43e08411081a))) (q (q (w 0x28c14142678266 0x193c456820d0026 0x155c348868b0bd6 0x16ac2c9863904ce) (w 0x159c2b281330a16 0x17bc34b86810d06 0x151c13c8979049a 0x20b43ca808502c6)) (q (w 0x20945578317116a 0x1f043f686d90ef6 0x8bc2698307102e 0x7e433f80590c3e) (w 0x27412081cf1576 0x1c10882450462 0x16602c88e51056 0x29fa042caab147d)))))) (q (q (q (q (q (w 0xaa43cc409d858a 0x4ce349884112b2 0x23e20e7c7110fa5 0x4c407241f99556) (w 0x916100836a8463 0x93626f89a514f1 0x1bda133c2cd1149 0x1242154c7db01a2)) (q (w 0xa8a1c0c3c70786 0xa4a1c4c2850192 0xb240ff439185a2 0xf5624887e683ff) (w 0x2132051c0a30545 0x25a43fb43df833e 0xf1c2a585470f42 0xf161cf83c50736))) (q (q (w 0x15a1f2c3ff0fbd 0x100c1c388ab06aa 0x10361e1807f0782 0x1faa21cc18b03d9) (w 0x9ec33a443d8afa 0xc5c17444418aa2 0x10f621e87ee88bb 0x180225fc1bd0935)) (q (w 0x1152262c1990356 0x152e21988db0c5a 0x2ad22d5c0c31399 0x16842b545c98502) (w 0xaf414a40438086 0xe1c00e8056857b 0xc0c49087188b43 0x18b624e83808c0b)))) (q (q (q (w 0x7b231cc17503bd 0x15a355c2a31106 0x1b1e1c388ab06ae 0xe42383c4030f91) (w 0xe6c30244c5898a 0x15dc3f982d1073e 0x181426287528c0b 0x2f416a8866898b)) (q (w 0x15dc18087f28c0b 0x1dbc1cd839f0e32 0x27f43ed439b898a 0x1f9c53b87c8873f) (w 0x1cf621e862d0962 0xfd44df473f8a8a 0xdc02684110f92 0x2cc03380fb0246))) (q (q (w 0x293c3f381db0c02 0x94439f87e309b6 0xc5c04e87df067a 0x1aec3a9857f02c2) (w 0x10f436082f705fe 0xb2c1cd84c50ede 0x1cfe2bb87f28c03 0x15c43fb46018c02)) (q (w 0x1fca300c6010ea7 0x10f426984db0ab6 0x180620386008f33 0x15c43fb8a770e0d) (w 0x1f221f2c3e5087a 0x29dc39e86c78d8e 0x15fc3ef85710fee 0xf0431687e707ca))))) (q (q (q (q (w 0x79421e83c300fe 0x10a43cc47078c02 0x1c1c3f184db0fe6 0x26da383c39b087a) (w 0x1f9c2ea87c90952 0x1a1c4378691079e 0x1fcc1e285270aae 0x10f41e3818b0aee)) (q (w 0xfdc38384c50ede 0x1bdc2b887f70866 0x29dc36347078c02 0x18b439e87e707ca) (w 0x15c43fb87070fc6 0x10f41e1807f0782 0x1f7a1f2c60103ca 0xf961f286c78afe))) (q (q (w 0x10343e48a7707a9 0x10f41e183c70a82 0xf56363860103ca 0x9742d380cf0b29) (w 0xedc2cd85d512fe 0x1041fb843d0d82 0x116409588b28b2b 0x165432486730d3e)) (q (w 0x2804288850b0c0e 0xf14209841709b6 0x15dc3f187f30316 0xf3c53b87e70c5a) (w 0x10f43da86c1076e 0xfdc1f284c50ede 0x1b1c21986010dee 0x1cf42d088c4876f)))) (q (q (q (w 0x148c1e1807f0782 0x10f203fc443087a 0x150c25487e710b2 0x1f2403f87e3081a) (w 0xfdc0f283d5076e 0x1f6c30086f70d8e 0x1a4c1cf407f8ea6 0x14342a3857f0fbe)) (q (w 0xe7e21e85710fee 0xdc3e4840901f1 0xcf412881ef146a 0xe6c21e82db02c2) (w 0x31c154857f0fbe 0xaa6183807f0f12 0x23b429884e11565 0x1a644de843112e2))) (q (q (w 0xa8c51385f108ca 0x1b0418783110552 0x15fc3ef82790f6a 0x1fdc2868547038e) (w 0x1dbc03f87890ae2 0x19a42e5843d098a 0x288c4ac42a9873e 0x1fdc2a382a9073f)) (q (w 0x13143b7843d0ae2 0x1bda154c07f0f12 0x31c3ed80d1132e 0xf0c1e384be876f) (w 0x22b21e2c2a90fce 0x20ec0b080fb014a 0xdc02085ef0dee 0xedc1e286ab0546))))))) (q (q (q (q (q (q (w 0x150c3c482790736 0x13143b7818b0a82 0x12a43e4862d0fc6 0xaa43f3807f0702) (w 0xecc0e6407f8e7e 0xb0c0b0833c839b 0x42c08484548553 0x42e0e389668213)) (q (w 0x1fba1c0c2cf10d1 0x24bc151407f80fe 0x1fe03f87368737 0xf1c3f384ab0921) (w 0x11ba1d9c07f0786 0xd4c3f184db08be 0x19342018387068a 0x27f43e486970976))) (q (q (w 0x151c28687db14ee 0xecc03f83c30782 0x1fbc3a986c7087a 0x2a4057859080ff) (w 0xede16082ae8767 0x25c21e0c1610d7d 0x18341b243c38a9a 0x1fe03f873e878b)) (q (w 0x17d2164c2c90a89 0x12ac46343c78866 0x1fe03f87ee87ab 0xf9621484250e31) (w 0xf94393842713ad 0x1c94214882a87cb 0xd5e1ab8008881b 0x10f61fd836912dd)))) (q (q (q (w 0x12fe25584a90e65 0x131604d809f0409 0x2a6a2c8c09d0d75 0x2a2c3af4595884a) (w 0x17d61a283e88b43 0xe82300c2f30d75 0xd6c1f443a180fe 0x8c091435b8182)) (q (w 0x18b6034822b12ca 0x20ba355c1030231 0x20a360c76305fe 0x1fc45a408380fe) (w 0x1bde03f88ce8d8f 0x1b0a383c07f12a5 0x1fc35146c380fe 0x99603f82648d47))) (q (q (w 0x23f238cc07f1249 0x1fc09d473780fe 0x9d603f82748277 0x28c2134c07f04d1) (w 0x1fc02c473d80fe 0x19fe03f867e80b3 0x238a02ec07f00b9 0x1fc454473f80fe)) (q (w 0xd661ac83a080ff 0x1d4e4a8895b0e55 0x77a3b7c4250741 0x18fc52b478982e2) (w 0x1e8605289868f33 0x2a6a3dac13101d1 0x1f263af84fd09e2 0xd541f447db8ab6))))) (q (q (q (q (w 0x13ec2778a9a8fbf 0x1f9e0ed89ac8fc7 0xd6a3f5c56f1059 0x13f41d0435b884e) (w 0x1fce17a87268fdf 0x156a3fbc3010e49 0x82411548058e7e 0xcc53f42e585ca)) (q (w 0x1e8a13ac2c104ea 0x124a3d1c80305ee 0x3ea312c49b0c4a 0x80a407c05302be) (w 0x76c24b420383a2 0xdde1e7837690b3 0x2a6a433c49d092d 0x13d63af84f509d6))) (q (q (w 0x20a434c05301f1 0x12020aec16702ba 0x1aea436c35d035e 0x9a4102488385ee) (w 0x764134420583b2 0x22ae27784809153 0x227a0e6c02b0399 0x158a45ac195034a)) (q (w 0x227a28bcaa90a2e 0x2642462c19d0362 0x54453948cf8776 0x237e09883ec82a3) (w 0xadc174824303c1 0xadc0ba82e883c3 0x56408c417583c2 0x238e1218a9683c3)))) (q (q (q (w 0x1c92472c2e9055e 0xb1c15848fd880e 0x6540d2867a9213 0x24a653e8778924b) (w 0x26ba257c4af1129 0x3fc0f0494788be 0xd4427483a083c3 0x29dc3ae4351895e)) (q (w 0x1c52257c7550ea2 0x13a6390872314ee 0xfaa4a8c5a91379 0xe324a9c36307ea) (w 0x80e25a820306ae 0x205a1abc0bb113d 0xe32101c6db0406 0x16ea4adc353096a))) (q (q (w 0x16ee0ec84a110a6 0x26f2429c59d0c79 0x210c34984890a72 0x6c40ce863492cb) (w 0x141c0de849492d3 0x12440b889f8892b 0x841af496f892e 0xb5616a82948043)) (q (w 0x198a1afc1ab0531 0x282c14f49718356 0x26460e388f0853f 0xa4a080c13f0201) (w 0x1a0a09fc8cb12e2 0x14344b24683878e 0x1cfe39f885c92cb 0x406174810105dd)))))) (q (q (q (q (q (w 0x1dbe3b787ef0ab5 0xe8216ac0bd05a9 0x24174835b042a 0xfd435c435b80b2) (w 0x194410647ef8866 0x2a7a328c4db0aae 0x74c24b497184c6 0x936286824c83a7)) (q (w 0x1f404f81e30989 0x10443f7409f87b2 0xe3c1a7809e83c7 0x27e02a84bb1266) (w 0x1e4c3c58a770f09 0x13a6274871a898b 0xdb24d2c8d70fad 0x12ac0e949bf8906))) (q (q (w 0x153c218856683a7 0x27e627e855a93af 0x7fe25581d903fd 0x8b2164c4bb0591) (w 0x1a0a501c4f1042a 0x21c074468381a2 0x13de27b855a9447 0xa5211dc23b0911)) (q (w 0x11d43dd42d385a6 0x19f223ac343067e 0x10ac27b4489817e 0x13de42b88ee8857) (w 0x15923ddc19d08f9 0x210434985c91382 0x6ac0cc86348acb 0x69435745c98e56)))) (q (q (q (w 0x67e2e4819f032a 0x1d0a0d3c1a712d1 0x137c0fc45c9916a 0x218c14a4857830e) (w 0xd0c24348638526 0x6c433e48b58682 0x14407d4969833a 0x28c602081ee9383)) (q (w 0x29ce19f834308dd 0x276a545c8e91275 0x17340f6416b82d6 0xb4e24482d293b7) (w 0x2a5e0918067113d 0x18e2555c0b90cf1 0xebc01042438486 0x18e60b389ca8043))) (q (q (w 0x2a62467c02d119d 0xd0c2f649cb80b2 0x25e618789788bdb 0x81218ac0cf0629) (w 0xfdc18a42058582 0x215e12c8856862b 0xa82250c4a109f1 0x2104097812d11de)) (q (w 0x70c14f412d8d26 0x4be34988410a22 0x21043498a0b1255 0xb4015848a8387) (w 0x122e4628296853f 0x4e406b44f9817a 0x11ec1ae81b291df 0x282e06086768367))))) (q (q (q (q (w 0x10ae276842b0741 0x46a54cc0a50be9 0x2ec3ef4ab58042 0x70c24a82a4957b) (w 0x1fe20e1c0d11082 0x19f224ac3fb07f2 0x30433d47f9818a 0xb4013837c957f)) (q (w 0x2b0e06081229583 0x21d2562c43312a5 0x1f2a563c49d12de 0x12543e6849507ee) (w 0x2b26062867a892b 0x227a54bc059152d 0x1c443904acb818a 0xe82566c71b0e1e))) (q (q (w 0x10a421544ed89da 0x12263988488959f 0xf1c49584f71489 0x29165468a9689ef) (w 0x26c02b801b112d 0x15e1a9838d070e 0x26e33e81990eb9 0x15a1c3c0590cc5)) (q (w 0x13da02bc4030962 0xe3606883f70866 0xfdc42f44f79002 0x225e02c874a90bf) (w 0x27164e285470fe1 0x1d7a05fc0bf1545 0x4a411847e38fc6 0x2a5e1d580488463)))) (q (q (q (w 0x133e26782470a3d 0x147e2ab853908e1 0xcb417482470ad9 0x2a8e02e8480848f) (w 0x23e20c0c1910301 0x205a0c8c4e7031e 0x109c1d04ad18e9a 0xa8c29e848e95a7)) (q (w 0x18cc31785f70b62 0x2b561fb8800891f 0x20024c6c29d1319 0x291256bc0ad144a) (w 0x13bc23e4a4580b2 0x2b6e02c867a95b3 0x1ed2438c05d10e1 0x163407b47b58252))) (q (q (w 0x2b762bb875e8b1b 0x158c2b482371495 0x14340e3884a95bf 0x11c2570c8431082) (w 0x14944824ae38a7a 0x10cc2d94ae59322 0xba2573c3f70b67 0x83c556421b8436)) (q (w 0x9941174aad8276 0x1b1c54e4ae9842a 0x164033800895d7 0x2bbe061812295db) (w 0x1ba2578c43307e1 0x95443c4af380b2 0x214c42f4af584ba 0x2be631e8a6095ef)))))))) (q (q (q (q (q (q (q (w 0x28fa1afc0c506bd 0x289251fc45f14d2 0x54c0744a69815a 0x60c0f54afb807a) (w 0x17862a885e095fb 0x7ba4c5c5d51315 0x2c0601f8aff84ba 0x143e28781c50919)) (q (w 0x6d60da81710c49 0x1aec41582f70ef5 0x1df417d870c9607 0x2c144b087f2960b) (w 0x2c1618087968fe7 0x249e493884511f1 0xf5420382c9013d 0x27c4a987d2813f))) (q (q (w 0x11e41b6869d0c2e 0xb6c4d883d50866 0x28ac2bf89ab143e 0xdb61ea8a290afa) (w 0x51c3bc80bd01e9 0x265c39188490602 0x1a7430b864512aa 0x287c219847907ea)) (q (w 0x15c4414840705b6 0x15dc41389ab0fa6 0x1a6423c8a2a92a7 0x26ac2b888290be2) (w 0xc5c47249558ffe 0x1e4c51582f70f56 0x207416d895512b2 0x286416a87790e82)))) (q (q (q (w 0xdb42be82db12a6 0x109c1a7889086db 0x224626d846e903b 0x254e1fa83d108a5) (w 0x47a4aac03706fd 0x19c5614a19955a 0x2c1e02c86631587 0x1c843d481650846)) (q (w 0xbfc18082f70eb6 0x1b8c3e84b099042 0x100c41088230dfe 0x28a42bb8571080e) (w 0x1b463f287bd0da2 0x208418189210e41 0x4fc3ad881f0aee 0x1ef621f8246827f))) (q (q (w 0x213442785730a01 0x1f962a8887c8fa3 0x612097c30f025d 0x138c47a487d84b2) (w 0x1524209855691eb 0x28a60b982e88a93 0x4fe09f82d1103d 0xaa2585c0670cc5)) (q (w 0x19c57442a9862e 0x1b4c21386630742 0x2cc1c34b0d80b2 0xc043d4875b0e42) (w 0x4fc3bb82f705fe 0x2c3e0868aac870f 0x2c464af8adf0a59 0x3b60ae80ed115d))))) (q (q (q (q (w 0x58c09d86c70f89 0x14c2583c6d3160e 0x5440a4895f15be 0x1fbc219841908b2) (w 0x25c20a4c3cf082a 0x238c17441518342 0x290a20ac09d062e 0xfb423c80c7060e)) (q (w 0x238e21986290d26 0x257a589c577103d 0x2c2a58ac1530296 0x2c1c3ad4b0b80b2) (w 0xbdc17f87210f52 0x208409f87770602 0x2c343ad4b079626 0x24744ff8914962f))) (q (q (w 0x1a3c329851e9633 0xf4c12e85328ca7 0x1c8458b87a89637 0x208418082f705fe) (w 0x2c5e583813f0eee 0xc5c1fb86830f21 0x208c1ad87fd060e 0x1ddc36985710da2)) (q (w 0x207c5838411027e 0xec41d084ef1026 0x1c843d4875b162e 0x208418082f705fe) (w 0x2c4c583813f0eee 0x1b465868b068d07 0x207a28fc64d0a3d 0x8ac00d869505b6)))) (q (q (q (w 0x1c641d883a1042a 0x198c36886d30d86 0x1d6c58581e100b2 0x58417b87a905fe) (w 0xe1c58383010e42 0x4fc3bb8b131042 0x2c221c3c6830dfe 0x1ddc1c388090af6)) (q (w 0x2a641bf413f827e 0x198e06a8a42870f 0x1d043ff81cf0f25 0xc44a541cf8e02) (w 0xc635b8a5b0066 0x2852341c0d110c1 0x54c51146b7815e 0x1b4e16689208da3))) (q (q (w 0x240a0d6c1ad1155 0x10cc3f246ff8082 0xbc16c888e8e43 0x1d6e36d84b90066) (w 0x1b6c00380031409 0x1e462b886da8eef 0x219a3d4c57f0db5 0x1ff636d80350066)) (q (w 0x1302404c7910c75 0x128c09f44c18906 0x204e41c813e8947 0x4fa25ec4830979) (w 0x125c09f44918922 0x124e249813e892f 0x186224dc49b027d 0x127c09f46198906)))))) (q (q (q (q (q (w 0x12a6254813e893f 0x4fa256c4ad027d 0x129c09f44ab8956 0x127624e813e894f) (w 0x4fa0ecc1d9027d 0x146c09f451d8a3a 0x76e0ed813e8a37 0x4fa0eec1dd027d)) (q (w 0x187409f481f9202 0x75e0eb813e8c3b 0x4fa410c9b7027d 0x268409f44a5894a) (w 0x1cde39b813e9047 0x4fa41cc9fb027d 0x176409f48619366 0x219e4cd813e8bb3))) (q (q (w 0x4fa447c917027d 0xe0c09f44f389e6 0x906120813e8707 0x4fa455c48313d9) (w 0x261409f45198a32 0xf561ea813e9203 0x4fa25fc4bf027d 0x81409f46258c4a)) (q (w 0x216642c813e840b 0x4fa48bc91f027d 0x22a409f47e78fce 0x247e4b7813e9153) (w 0x4fa0bac48302e9 0x120c47245bb8b76 0x13a624184e891cb 0x4fa0e9c1d3027d)))) (q (q (q (w 0x128409f41ff83fe 0x252e542813e8943 0x4fa3d6c7ad027d 0x159409f41c38386) (w 0x25be563813e8acb 0x4fa4c2c4831599 0x6d409f49119222 0x133e24184ce836b)) (q (w 0x4fa20ac4830829 0x1b5a09fc6cf0ffa 0x141c24d44838eb6 0x10cc09f84db1402) (w 0x15c431d854714ee 0x19ec01a8033079e 0x1c33786db0f52 0x15dc33c413f8006))) (q (q (w 0xc36d8777027e 0xc404413f800e 0x16c44b346cf800e 0x29ac258869b0c8e) (w 0x15f428686791176 0xbc0e387770aee 0xc431a8079006a 0x1b6c09f86310806)) (q (w 0x1ea433d866f0866 0xc600380030d9e 0xc4254857d1175 0xc09f86310806) (w 0x1e401a802f000e 0x125a017c7a90db6 0x1b6c01a80330956 0x234c36d4031805e))))) (q (q (q (q (w 0x29dc3374033805e 0x18ec01880330c62 0x1ea433d84830f22 0xe0038003005e) (w 0x150443340078012 0x4ac22a40098afa 0x2a943c9402f886e 0x1e0444b870e8063)) (q (w 0xd624e847e8067 0x1de203cc3b113a9 0x8a414c812b8602 0x13344138247043a) (w 0x4fe00288810e46 0x209c09f80c50255 0xc0c3ae413f8e46 0x91e4138211043b))) (q (q (w 0x1c8c123813f0cf9 0x1843de8082827f 0x1de2123c0030182 0x1d743e8848385fe) (w 0xec4123867d00b2 0x209c09f80ff13aa 0x20a09fc003099a 0xc36340838006)) (q (w 0xec600186f6848f 0x1b0a363c0030e0d 0xc35146c38006 0x99600182648d47) (w 0x1cda367c0030e31 0xc50d46d78006 0x4ee001813a8db7 0x9a237bc0031065)))) (q (q (q (w 0xc39e42698006 0x1fe001807e8e0f 0x2962302c0030c09 0xc10247198006) (w 0x576001815c840b 0x230a39bc0031151 0xc443473d8006 0x1dde00188628eb7)) (q (w 0x1eba1adc00306b5 0xc57647818006 0x1ea60018aac8f23 0x2baa3d7c003109d) (w 0xc57447bd8006 0x1ff60018a188fa3 0x3b2404c003161d 0x4fc17540038006))) (q (q (w 0xc742b78575155e 0xc0441340ed8f56 0x25a41148500827f 0x4fc3bc87f90532) (w 0x13ec4ea4229800a 0x8a611487229067 0x1d7428080bf0905 0xed4091813b041e)) (q (w 0x304266882713aa 0x2fe266822900f2 0x2fc114c5771049 0x20941b68700817f) (w 0x25a40d5850086db 0x120e00287f90532 0x1c8c060807900c1 0x120c3bc8247027e))))))) (q (q (q (q (q (q (w 0x1e605f822905d2 0x1ef209fc0c10201 0x11e43ff406180c2 0x1a4c4138a9d060e) (w 0x108c40585570d0a 0x151c08080610822 0x134c413813f1052 0x10a40608060827f)) (q (w 0x2fc03c813f0202 0x1de40ce884c80f3 0x1643ae850105fe 0x1334413867d0202) (w 0x1e4c1c687fe817f 0x2fc1b685c308ba 0x20a42668a9d060e 0x4fe1108500817f))) (q (q (w 0x26e14989690136 0xbfc39180590eb9 0x1de433e84838602 0x26e41380790136) (w 0x170e10880590201 0x120e33e8483104d 0x233414c89690a01 0x87610e88268a03)) (q (w 0x13fc1da83370455 0x1c8c10e821100ba 0x1de428080c3051e 0x26c33e80bf0906) (w 0x3b43d5822900f2 0x26e135894880f3 0x10a05cc0b90cf9 0x241421c82370112)))) (q (q (q (w 0x9e415189590262 0x22c0e74043838e 0x1c8a044c60505a2 0x16ac2198a3915f2) (w 0xfe451589b11356 0xd8c04486050e02 0x93a044c7d30ffe 0x27ac388840f05c6)) (q (w 0x1a642b3802f02aa 0x1fa436a862b10aa 0x11543cd85130a2a 0x10cc22983cb12a6) (w 0x27aa045c7ff07ea 0x22c5788945024e 0x114c22a89530796 0x14541fa83630866))) (q (q (w 0x22e3ff879b0a26 0x1c0416d84071311 0x51c09385a702a6 0x2fe06387e90daa) (w 0x27ac067813106d9 0xfd405f845907a2 0x2fe3df87e90c0e 0xc3416288e50f55)) (q (w 0x27c44f583070f26 0x16b434c8ab70ace 0x2fc578862f10aa 0x22c20984170c0e) (w 0x151c3f486d50f7e 0x7941fa83630866 0x1ffc3cd85130a2a 0x9d4472408b8e46))))) (q (q (q (q (w 0xc343c987ab058a 0x1b4205fc3070622 0x1de2076c31301a2 0x1c843c985ab05ee) (w 0x17f407688550d32 0x104c20b860713d6 0x18cc2cd87e90f7e 0x1a642b386290c7a)) (q (w 0x3b62a3843310aa 0xde210ec2f71455 0xf4420380b70bea 0x3b44f58701010e) (w 0x18442088413082e 0x215434c8aa90c7a 0xa4a043c4330a8e 0xbfc3bc80ed945e))) (q (q (w 0x21c2a5428f85b2 0x1d0416c828f113a 0x158c05f85130116 0x151c42a86990ace) (w 0x26c44d584331456 0x41431e87d306c6 0x26c44d584330072 0x2f409540878fa6)) (q (w 0x1c040a3840701ea 0x22e31e8a611092 0x24e440a898d0f25 0xc1c18087790112) (w 0x22c42186930ace 0x31c3e9836307ea 0x1e4a044c4330a8e 0x27c164870101a2)))) (q (q (q (w 0x2264df80890806 0x2243918a39010d 0x26ac1b183f50866 0x1f4c51589b10afe) (w 0xb643d687ff11ae 0x1c8c04484f2810f 0xaca044c80b0ffe 0x8743bc408b83b2)) (q (w 0x26c404485ab013f 0x1e4c46887ab1456 0xb6406387ff01a2 0x2fe01e89348113) (w 0x101c1ff80890e01 0x3540414087810e 0x4ae16389168113 0x1b1a10ec25915f9))) (q (q (w 0xbaa147c91700a2 0x2dc48942b3848e 0x59c18f83b08593 0x1b1c1d842e382ba) (w 0xb8c07d830d80a2 0xc7e16b83db07c6 0x29d21bcc49f1129 0x20321d8c67b124a)) (q (w 0x1ebc43a43d193ee 0x232c564829487b7 0xc0c490871c88b3 0x11643ab448387a2) (w 0x25da22cc2d10906 0x120e2a384e304b2 0x1b3c11380ff0ff9 0x2afc091449f84ca)))))) (q (q (q (q (q (w 0x91c032805902c6 0x12a42a244ff8e3a 0x12b402a82048a03 0x1d5c17f83d0895b) (w 0x159e0b386d68a97 0x24322fac1671381 0x133c2b644b5896a 0x1dcc22c880c899f)) (q (w 0x15aa2a5c54b0bfb 0x18164f081ef0076 0x152a15dc2bb052d 0xbdc1e8472195b6) (w 0x1d5c1ef87728eaf 0x85456943df8a96 0x6840338ac30456 0x152c02c826b0cf6))) (q (q (w 0x43c0a8867a8eaf 0x152c02c813b0f52 0x5461ef87a50eae 0x54438e830107a1) (w 0x1dcc16683b087bf 0xf7c3b943b187be 0x14dc45e43df88b2 0x24c1ef83010ee6)) (q (w 0x844557822d116e 0xec4002809b0326 0x152c13583d10aa6 0x1e9204dc1510e3a) (w 0x1c741e8809b05f6 0xa3c409409b82a2 0x9b4131808282a3 0x4ec3678a9e84c7)))) (q (q (q (w 0x994115426d82b6 0xec616d8872851f 0x48c39081af04d9 0x152c02c8abf0f22) (w 0x1b6c132822c84db 0x9b4569821509de 0x9741cd426d8a96 0x124c41086fb037a)) (q (w 0x27443ee87b90762 0xf4426d809b0e76 0x9744e989de8737 0x62c13f897f0002) (w 0x78434a43df84f2 0xf7c37d82db02c2 0x27441cd84a90f9a 0x17ac2ea864f0216))) (q (q (w 0x1a4434588411086 0x25e42ab880d0d0a 0x1f743dc86c90a8e 0x201c0c584db157e) (w 0x104404d873b04da 0x11743c682790016 0x8ac00d822f0996 0x2b4c10a826500ce)) (q (w 0xc0438e80590cf6 0x152c1e882f70f4a 0x2c55788108017 0xc0438e8ad3042a) (w 0x152c1e882f70f4a 0x2b0c3e2813a8017 0x2c27f867b0137 0xbdc38e87a500b2))))) (q (q (q (q (w 0x17f42a583d10602 0x2c4d5880c8017 0x9b611889c88017 0x14aa1cdc3090ac9) (w 0x132c23d43d18cda 0x276222cc49110ce 0xbdc3cf44ff858a 0x152e2bb87ec8a6f)) (q (w 0xfdc3ec45658fe2 0x19ee2bf87ec8bfb 0x1fa2364c0d107e1 0x1f643fa8a770afa) (w 0x117c32b46fb8ae2 0x1bec005471d89b6 0x235c3e346fb8fda 0x1bee3f682d90df6))) (q (q (w 0xeec068848f07e1 0x71c3ec83bd077e 0x1bd410082c50f0e 0x123e37a85fd0e6a) (w 0x1fa43f084db147d 0xefc1dd84b70962 0x2c3f6848f0fda 0x159433d86fb0e6a)) (q (w 0x1fd427f8786891f 0x123453581bd038e 0xdf430888430d26 0x123c3e383fb0082) (w 0xeec1dc86fb0e6a 0x15943f683bd077e 0x123e33d800b0dea 0x271225bc5710fd9)))) (q (q (q (w 0x27429b44ff8aa6 0x12340de81c70f0e 0xeec27f869b0b62 0x12dc3fa8565077e) (w 0x15f43f6448d8fda 0x1fa426d8656896f 0xeec1dc845f096e 0x1fb225bc565077e)) (q (w 0x12dc3f084b310e6 0x123c246873505ba 0x15fc00542dd8fda 0x123e2b887f4891b) (w 0x123a25bc2dd07a9 0x13fe42a8699138a 0x31c068808b0f0d 0x1f6424a84ff07e2))) (q (q (w 0x12ac1de83bb0402 0x12dc37a85530cf6 0x1fc2045c2d905ba 0x22e04584b78aee) (w 0x280229bc49d10e5 0xef41df83b90a8e 0x14dc3f084db091e 0x21ca29bc2db05ba)) (q (w 0xb7429b87e90946 0xfaa25bc4b705b6 0x8043ec849509fe 0x19ec2bb83bd0776) (w 0x278a100c4b70dea 0x1f8426d896d131e 0x12a424e87e90f8e 0x15dc3f882010946)))))))))) (q (q (q (q (w 0xb741dd867b0016 0x12dc37a808b0e6a 0x1a4c535848e8117 0x8061de83bf0c22) (w 0x1f6416ec3f70d91 0x1e1c535869d0c2e 0x1fc42b882c50fea 0xeec33d800b0aee)) (q (w 0x12dc37a83bd077e 0xff4005408b8116 0x123e2bd800a87fb 0x2a0b2c1650015) (w 0x15d400543ff87fe 0x1086210800a892b 0x2a200c4010015 0x108c00544a38b02))) (q (q (w 0x2e20f800a8847 0xf5a20fc443087d 0x110c1ec43d78886 0x102e221840a87b3) (w 0x2af221fc4430b05 0xb843f94443880a 0x14de16b85f4896f 0x2fa2b2c3fb15f5)) (q (w 0xb5c0a840bf87f6 0x262b8800882a3 0x2c422bac4db0ca5 0xeec51c457b93c6) (w 0xb5437a457f877a 0xeec1dc871c8b03 0xefe2a587f1077e 0x1fa22c1c48d0fd9)))) (q (q (w 0x14043f68a6f077e 0x1db21dfc7ed0806 0x17d63f6808b05a2 0x20dc2fec9bf00ad) (w 0x17d41df86cd0bb2 0x1d4039806f01b6 0x1db41cb83950726 0x16043f684030116)) (q (w 0x1be3f6808b0eda 0x2f449f89870699 0xef41dd83b9080e 0xfd43f6808b0eda) (w 0x160c03787c70fb2 0xe7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(1,977381735796056217),(3,1327236),(4,1121524964639948902),(5,14832738400),(10,16711630906),(16,125357748953229),(23,945892580172179104599559045151),(24,12214730806),(25,6715348961458999623708),(26,1121522214451314790),(28,12618036868861905264713),(33,28319894873788744829501001505161031357174101622788),(34,9740205152083120300036),(36,62870636635070970534658181),(43,9187509983536232071320),(44,102815948365981),(45,900812294115631236),(46,15906676909),(48,71637525772776154986610821),(55,1646671),(57,1253455),(59,14942214005766452543494),(60,131957301051450),(63,11879653534),(65,11678236816),(66,314470926117851349310339678249),(67,1121528259952902167),(68,824254399589310608),(72,129661463554701342867070988),(75,900812295256481924),(77,8117423179177351422085),(78,136901748514982),(79,1121528260691099707),(81,11437229051169768382483),(88,163418362088262686699541282820),(92,8855252395983849562224),(95,12101501001654193037329),(107,10604445847),(108,12215107735),(112,51989713908682455394680964),(118,1080965077786763376),(128,12550750364),(132,12986944728738331598869),(133,108203546837467422882455593),(149,855784545856987238),(150,15237582596125317390363),(151,15237582624162864029737),(153,8377264094858833845717305276145705),(155,130869688240410236721250326),(157,11678261405),(159,1135039063399366701),(164,34897455407530513218037932229015457584758751731718),(166,84628054184644544429195281),(168,8892154899028178575462),(170,193132549993065123368197554182),(171,237708063293524588113074192390),(174,11678261401),(178,10805813344),(181,732949363068065809792615391240),(183,562195986370959680856852267883732960378914),(186,7010605021756537356391),(187,1135043461647204461),(189,10920720216006859235363),(190,119988322805682997972582406),(192,119989614136321549866778630),(194,10920688689159931633669),(200,13134644787066249322541),(207,99516875636776),(211,125906229436456),(214,1058471819668267181),(217,584377824689656666505696551074),(218,71939498793110549451530342),(221,12550856858),(225,8377209630332882304871629257629721),(229,13208377720165357772847),(230,252563344060155608334577418256),(231,72542928694254735662645351),(233,1121505170209136742),(235,71938096822548198619160678),(236,100616656707686),(237,100616522457190),(238,100617059360870),(239,819750800968704162),(240,6899798442230055862412),(241,106393626158987228589252681),(244,2048741264040418498981349084528648),(252,38387564223370526038818852),(255,9187302804207531491430),(256,180886373900367),(257,5030572432558413724468927844647012),(258,8560113501852042068070),(261,10920927384338698674214),(262,13134568224770857803817),(265,1058441031329284259),(268,15772115119),(269,129205368479907),(270,10920981427534025793574),(271,1711436585126092892),(276,16980508784),(280,10330573032681254363156),(285,13208364209366475726895),(288,842268249416818790),(289,100067035119783),(290,136904768544952),(291,12819325072),(292,84628386370159656816549908),(294,38387564200851425169113133),(295,193137688850243785514731831302),(299,10920675176161690656776),(304,14905473641656705450000),(305,97318390276254),(306,842270448708567197),(307,12148088995),(308,824256049930616985),(310,7748573753404834130117799375478804),(313,1387163114612752404),(314,102816619503773),(318,107599010140683813456879657),(319,11363649242107258019859),(321,1582191373794258791636246970105860),(323,1878068121601269795),(327,6899861499772402901132),(335,196819494387719),(340,842273747444670617),(345,12550619280),(346,13208440776058034995238),(349,824258248953856148),(350,100617461899412),(356,120956816400524),(361,75264487523410498869764208),(362,16711590041),(366,103366736668787292517097497),(369,100616656658585),(370,52175768967025015422452630625523744794),(376,1148520721598988442),(389,1720444884227678255),(390,100616656593033),(394,436896994691325960),(399,121508317175961),(404,842274297670394025),(421,1459208065542299652),(424,16175112393),(427,136350314733717),(428,15705350341),(429,972881985667440797),(431,12148121733),(434,179226167279687),(435,179227241021511),(436,179227241136199),(437,1638599),(438,131948912033816),(440,871613154393567495822410063941),(443,2292179710790117344050798605680708),(444,129757741654118),(445,12654862791468833603592),(448,1482905),(449,1071976021816033382),(451,812155164660678065533533462536),(452,1396146123604959251),(453,8449545644995675234437),(454,4685909891718998056985),(456,16711590052),(460,1612345298024538159),(461,124830150736484893251297335),(463,314473646385412901522735800361),(464,1917132),(472,16712007833),(473,123615100264523036400721926),(475,104465886945446),(480,855779048298881177),(481,21103989449270557288210440603054620678),(482,218258830065735),(483,11474446824332237398038),(488,1891573973285437520),(490,136900540309606),(491,1080978823225868385),(492,1080978823225409633),(493,127558718529717),(495,15569100559770413139535159109280552273739359208771119176794116),(498,128657692524572),(503,3800421132487614578713),(510,14564270176),(511,16711884896),(512,14563876960),(517,1117012018022514785),(518,136354273919004),(519,15385134048311526514714),(522,1121499123834749031),(527,14966571105),(528,16980353120),(529,14832345184),(533,139103590645917),(540,10920927384338228887560),(541,2576128491667288936085706539925510),(542,6653437521059279943794691339001881),(543,1144052860462170209),(544,1860056471669530677),(545,120959769190533),(549,943348697831747054072993947737),(556,76775645027645354099114086),(558,12550856874),(566,84566504991788379371388720192453804950974648878833670),(570,1603406818917769252),(572,14093884498192760496190),(577,38388006967746290587639849),(580,72543998614425357232808048),(581,1117018614018777236),(582,2039904),(583,2072672),(584,130857454583910),(585,130857454321766),(586,2089056),(587,127556637737062),(588,279807093454690226723447029777),(589,130855172620390),(590,136904835899494),(591,990894734238392477),(592,1139536611417333862),(593,1974368),(594,8892402610752518905958),(595,132506788896870),(596,136904835670118),(597,136904835407974),(598,905324141758062694),(599,72542928649196196112113708),(602,1031434826929176709),(603,138550545973307),(606,9150666052578913615975),(607,1121524407165583400),(608,9150666052577034305639),(610,72542928694232192385818678),(612,37726371512884956802973384372658518878577282498566),(615,9408920463560983011431),(628,72542928577138602074185756),(630,139103590645964),(633,136901479964774),(634,136355617021996),(635,9150157071043088801817),(636,1117018614018777241),(639,188583157637199),(640,1121515067961442406),(642,824258248953847960),(647,13208377720163478659113),(651,63473212966840620113051787593081520194),(652,1085496715363328102),(653,132507191599206),(654,140203773485158),(655,126044536783330444550307876),(656,1144046262788374702),(659,314474553079750607391741894705),(666,13355991172),(667,972870438513442961),(671,188574432247858),(676,1711436585126076507),(677,2072655),(688,8032705742153564118512365650313222),(690,10330613570575056158737),(691,100616119722086),(693,14610172612439680614406),(698,15790975939177983213604),(701,4259943249667243254245753961763146020908302342),(703,227055057428559),(705,786511),(706,22972247214591635689095172),(707,14352044320389790793794),(708,520012603719168189491750926139030526828550),(709,14647012050793696116740),(710,7969822202239789465736),(711,14794766178158820032578),(712,136901479940154),(713,15089787958356128956422),(714,139104865829085),(715,2892119),(716,3481897),(717,3547417),(718,1860038329056813078),(719,1193495687527440388),(720,74961960934116309865906220),(721,3350797),(722,14351918195407746891782),(723,14462598659850004201478),(724,210564664803378),(725,12282405021),(726,3481929),(727,487302628405056773691409991461559163027462),(728,3481959),(729,103367843486943064868970521),(732,84931208228988104170799129),(733,8449433037409784758374),(734,3514649),(735,3449113),(736,3481969),(737,12550774947),(738,3514697),(740,136351589900328),(743,3449129),(744,16020112000496532172603412),(746,3547433),(747,3219755),(748,1121522215793655910),(749,3547437),(750,193133457167108237248782532614),(752,1720444884026351671),(754,12986944725439259844629),(757,3547445),(758,250093812170447533423001124868),(760,3449143),(763,3547447),(764,3547451),(766,9187509983534218674279),(768,12482682925),(769,3219781),(770,27038650109528130964339030010043689351921092673542),(771,14499618272979467206722),(772,3252549),(774,3252551),(778,3449161),(779,3514711),(780,100067035111527),(781,2695465),(782,1062975417483550822),(783,104466155413667),(784,14610298737421724516418),(785,125907840114851),(786,130853226463334),(787,15053020595190753755202),(788,3383639),(790,61963942288379895728021637),(792,109962035494984),(794,92369849450536),(796,761192459732680849),(797,139648849444990),(802,3514721),(803,125355198283876),(806,3416421),(807,3449189),(808,309521886228262389717431394345),(813,3449191),(814,89070911914012),(817,104465886863513),(818,140203706007647),(819,2555863408085367002833756348465158),(823,10872717398),(824,100066430844982),(826,227057339220018),(827,89070643478552),(828,138549337817212),(830,131952268050544),(831,1085464278830760076),(832,1396149973036736550),(833,124826276785102732720005145),(835,309521886043776935682948923472),(836,8412471988114417819676),(841,3383679),(842,55617303037778584380014728),(849,842268799239692432),(851,8707723493135684427916),(853,6862909458232288379020),(855,94568872706092),(857,98966919217204),(859,11363649242107861999621),(860,106389641527148872808988745),(861,1523770),(863,855779048298905753),(864,1144052855360962613),(865,842273747243368601),(867,12819292304),(869,12215083159),(871,11879686302),(872,871594416043372474616028250129),(873,12148088989),(875,100615582777446),(877,15369347237),(879,16711590036),(880,196271013642290),(881,1416267480067569535053966754091104943032442886),(891,12148088997),(895,89464311009554755215458329),(899,855785096082735261),(904,3800421132487614603289),(907,386269332112014665571836854288),(908,12148031637),(920,125906430894243),(923,824256049930510438),(926,101167217844372),(927,16979959965),(934,139104865853669),(937,1026915284315185189),(941,15369412756),(951,16980459693),(955,12349513890),(960,13221798050),(964,819750800968704165),(968,102815948316813),(972,125732454640982939335729184),(973,4685968447312595968073),(976,118753497489429),(977,138550948053045),(980,842268248879898778),(982,1121515066820468838),(983,15369412773),(986,10330573032681254363144),(989,1062977070777671843),(996,139104865853484),(1000,8707921651519288746124),(1005,139104865714220),(1007,990910678767403141),(1009,136355348521004),(1010,1720444882952609847),(1011,828762947690102886),(1013,16980574334),(1015,106390158108042179981795401),(1019,136349911851061),(1026,16980345005),(1028,842268248879898773),(1031,65289410679056260041703569),(1038,112713432015001),(1039,125907571605606),(1041,1121526064956604518),(1048,12618009843414642122777),(1049,8855504637150501380208),(1050,108210298332287599078989865),(1052,8560181062994285052006),(1053,3416373),(1054,2150158270771006118228631549427716),(1055,3481957),(1056,3383607),(1057,3383655),(1058,2941285),(1059,3416445),(1061,108210298332287598609088534),(1062,12148048029),(1064,13208364209366475661353),(1065,1589822351414583318),(1066,3449175),(1067,4685981958111746170921),(1068,1044943977483362406),(1069,314473646385412901522735702038),(1070,16980476061),(1071,106390158035981836828803097),(1072,1022608594833284245516976848983),(1074,3137893),(1075,9372026982013452468326),(1076,65289410679057909309161617),(1077,125907571744937),(1078,129757741424773),(1079,38387896287284599861264432),(1080,125905692557461),(1081,136904768422041),(1083,314473646385444452011713732697),(1084,2150158270771006118235229424582662),(1085,61146779985817524696903957444972232710),(1086,10920981423135710715909),(1087,8560118009301034098824),(1089,12483272757),(1090,1337599329254555670),(1092,3137889),(1093,314473646274705433077383626832),(1094,12080611380),(1095,574464024742509861653361123381),(1096,13134644792563807830084),(1097,900819442619162696),(1100,125907571646628),(1101,1121522214787023001),(1102,97318121373740),(1103,16644325508),(1104,32644797613767974376046633),(1105,3023145),(1106,101167217844387),(1107,38387564200851426981093421),(1109,945858732204607298538649927732),(1110,11363649243207575085076),(1111,100617059377302),(1112,828762948092846230),(1113,4103509998749566658334531033603039021064503302),(1114,196819964190787),(1116,1387138925356941332),(1119,1607853794636169308),(1120,140200082071702),(1122,136354811256997),(1123,136904768299161),(1124,10403119255),(1126,99517413482644),(1127,3763460089245669244944),(1128,102816686727318),(1129,16711753897),(1130,14056991008397147824190),(1131,136902688047273),(1132,7416311779893550694536),(1133,14093884496543493054526),(1134,810717758425391156),(1135,12617996333166656741407),(1136,837769597792206901),(1137,1022593786451247188785205280855),(1138,7010605022307299950695),(1139,102816619552941),(1140,1337631218984419376),(1141,16980344941),(1142,13577375657532561612880),(1143,10805772439),(1144,1612349146651205670),(1145,1144046262788399291),(1146,13577366650331427348521),(1147,13577312604388260708369),(1148,1603340847884836900),(1149,115457101755155197662519358),(1150,119307481849884),(1151,127558718136453),(1152,1121527162589200486),(1153,10920936392636995239944),(1155,881488572200419183259267137589),(1156,855784545856987286),(1157,99136086609457797950652424),(1159,12483518615),(1160,1062975417483559014),(1162,84628386370166254490329113),(1164,217899511581506993818880385046),(1165,2048741263435771121737145893683208),(1166,106389641527147772021833753),(1167,8560181062994285076582),(1168,12349513885),(1169,13208440776058035019846),(1171,32644797613785567904186404),(1172,72542928685224993131077684),(1173,11437373172956055093273),(1174,38387305919409498479984711),(1175,1582191373794443236556237485244420),(1176,255045572327589054522597621764),(1177,9187383881097264046233),(1179,1396146124611698710),(1181,10920927384338698674184),(1182,99517145055380),(1184,84628054391824420939399176),(1185,1720444885033271358),(1187,13134644787066249257001),(1188,6899875012220888047756),(1189,1031433178601300070),(1190,13577312604388260913200),(1191,62870636635070971071570060),(1192,38387896287281850746650674),(1194,12101681153886296547396),(1195,2576145825246207174060566898851862),(1197,8449581673792694198408),(1198,108203546837467420802080809),(1199,2576145827663652890332513010057222),(1200,102265051390005),(1201,129205368479917),(1202,15237582624166085640230),(1203,13208440776058035019814),(1204,1080989816798355568),(1205,1582191373794258791633498526580740),(1206,99136086609449551411879961),(1207,75264081857186408105836646),(1208,6899870508621260685452),(1209,12138353934861957496840),(1210,136350516134029),(1212,38387896287255459245973545),(1213,10920657160113913798661),(1214,3122224120148755144278218918196238449356472324),(1215,10920801280799883427865),(1216,84628386437713650757304337),(1217,2576128492272046993798200480104454),(1218,55011880640527521374502937),(1219,118757188673605),(1221,1950150450624102408),(1224,13208364209366676987945),(1225,14093884496544566927422),(1226,4103509998749566675668713971934376837274386438),(1227,972878685119127702),(1228,38388006967746293205270566),(1230,14093884491596093177915),(1231,1121523865061089461),(1233,4685909891718796730393),(1234,9298280510623241437256),(1235,1878060425020194852),(1236,28413003779731519931858964),(1238,101167352037528),(1239,13134644785966536302633),(1240,16711139440),(1242,973114565064546966433114931204),(1244,10330856773201741160468),(1245,1603343596932341796),(1246,14093884496544566927454),(1247,1630311),(1249,128656552034344),(1251,1585320401054588960),(1253,628940037776913478527738871934),(1254,12282405012),(1255,12282405028),(1256,1603340847750127651),(1257,118479416146543790589607942),(1258,131957100478576),(1259,1720444883154198590),(1261,1873519987524927496),(1262,10920927381589449711621),(1263,51509167028041400470556865141441429508),(1264,65968943047493840774076926791644233734),(1266,125906229436460),(1267,14020088513050473889869),(1268,84628386437721347741392904),(1271,119989614284947483120418820),(1272,65139919988403118505392991128179048454),(1273,9187527986383426224180),(1274,13134644792563942072356),(1276,139102986543277),(1278,14093884496544365551703),(1279,2892057),(1280,38387896287285699708436560),(1281,9335110950025614958756),(1283,1932095923094741014),(1284,1764762774112797123438590556241924),(1285,729669461498568728),(1286,84628054184646193965113349),(1287,2941239),(1288,2150185509078721673959301611405318),(1289,128654404575399),(1291,215510050996295),(1294,136901480063124),(1295,16711024726),(1296,314473646385435442063679873072),(1298,84628386433217747979804692),(1299,314470925933361365286138486806),(1300,104466155348131),(1301,16711123056),(1302,107598567409817745459912740),(1304,10920801280799883444249),(1305,13577312605488040771629),(1306,13577312605487772540976),(1307,34156213151734133345009712),(1309,8560118009301033082917),(1310,12618469214426132832278),(1311,33249445000048515221987369),(1312,129757943210201),(1314,9150575955293907452061),(1315,1720444884026638427),(1316,65289263105101471140708485),(1317,2576170576490284032236265043787782),(1318,4259615215139179625607818890244983145778774022),(1319,455617247499303317252587954224),(1320,98967590248507),(1321,8117346603139205382289),(1322,8560118009301034123397),(1323,106389641527148872540430368),(1326,684603773108674584),(1327,1135006623242428540),(1328,106390084249006641569308697),(1329,2924887),(1330,111225861386506744732852297),(1331,75264081708555525170733222),(1332,84628386433217749590450201),(1333,1720444885033402462),(1334,101167352037535),(1336,13023824702788266934294),(1337,195720318328899),(1339,4685981958111478079561),(1340,13134590743870720876589),(1341,136904567234744),(1342,60452932380617276169920564),(1343,102816686727334),(1344,11602063196713363396525556782493089137951441551366),(1345,50779570405772536815624232),(1347,12618144956902229598230),(1348,1878069772278399068),(1349,279807093602228157114717904904),(1350,136350314766485),(1351,9150157079841933631561),(1352,136354811158693),(1353,139653681873022),(1354,65288783480757152201777297),(1355,586845542563540610300838510725),(1357,16644915404),(1358,130307900031163),(1360,837769594638090293),(1361,125907236135076),(1363,84628386437713650757320721),(1364,1720444884831944751),(1365,9297974253752878801020),(1368,2068969203979851894350259825983492),(1369,21103786607843360405955800021114101766),(1370,564567156213797136540489695380),(1371,99135496273106796059893777),(1372,279807093454622676578401026073),(1373,99517413482653),(1376,1477229061658451975),(1378,12618144960201368461385),(1381,136351589875861),(1383,16980418717),(1384,139104865853540),(1386,136345952133145),(1387,84633957394964006148743193),(1388,1058473471150235812),(1390,16979951660),(1391,519972560380924870417445831067690667737094),(1392,124826276857168570947543062),(1393,1603340847750209572),(1394,7261835532766731215143489757323300),(1395,12618144956902162227225),(1399,990891434562527372),(1400,103367843486943064869093398),(1401,6899816456628497383448),(1402,18777495598732707710884511605890203654),(1403,2576106208444534865832577618616342),(1407,10920981420936486068232),(1408,10920981438528873611281),(1409,138555109621940),(1410,1135007165279805469),(1418,21103786620222760614342162031935954950),(1420,2292152473388247436163924824924185),(1421,13577312604388260651025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c4e3857f0c79 0x1fc410083b906fa 0x1cc37a84ff07e2 0x1f641fa87ed0a96) (w 0xeec2c1806f0f8e 0x10cc4de406f877a 0x1d6037892e80e7 0x199a045c06f1261)) (q (w 0x1bc4be40df80de 0xd36037856a8403 0x25aa1bec06f0c41 0x1bc2d2439380de) (w 0x1de0378076872b 0x164a1cbc06f0b4d 0x1bc31343b980de 0xef603786068777))) (q (q (w 0x161a1dfc06f0b1d 0x1bc43c44ff80de 0x15ae03789d28a97 0x55a2bfc06f13bd) (w 0x1bc4ca415780de 0x160e03785ae8b03 0xa0a2c3c06f1411 0x1bc526428380de)) (q (w 0x11b6037846c8b1f 0x2a022c9c06f13e1 0x1bc37145a580de 0x16be0378a108b4f) (w 0x5522eec06f0bb9 0x1bc127415580de 0x17b603785ec849f 0x20f22fac06f1495)))) (q (q (q (w 0x1bc56f460780de 0x189e0378af48c43 0x5220e6c06f0399 0x1bc021414980de) (w 0x181603786048087 0x1242037c06f07bd 0x167c02243df8a0e 0xd2c304837c808b)) (q (w 0x25fc30d896c8b3f 0x186e0b987808c13 0x10e613c88850871 0x107620e84ff0c6d) (w 0xba20a0c141083d 0xec57f441f848e 0x6360c6897a89ff 0x18ea31bc4271525))) (q (q (w 0x272c09d83190136 0x20a04dc63700b2 0x8cc10783ab0142 0x18ec011862d0032) (w 0x164034811f01fe 0x127c04d88091526 0x8c03040198c6e 0x854033828f0fa2)) (q (w 0x26e02c80190c76 0x192a18cc1110f51 0xd6c13e83070266 0x2841eb84031202) (w 0x20b410c86a30f12 0x6c26582650846 0x13ac41484f1105e 0x1d1c3e884ef1036))))) (q (q (q (q (w 0x6ac3bf845d0342 0x18ec10a8067051e 0xc6402c8019073a 0x57407d40198136) (w 0x62405788b88037 0x1ec400c87288137 0x154c17b83010d82 0xb040ec8a7e8033)) (q (w 0x4ce4ff8a568143 0xa3e3b289210e1d 0xa4a18cc08d08a5 0x654003435b94be) (w 0x15420280fa832b 0x14e424289fc8757 0x1a4c314843307d6 0x42608488b8890b))) (q (q (w 0x12d218cc31908a9 0x165c42f44b58352 0x18b628384928b2f 0x131c1b3860d06f9) (w 0x1b945798a0a898f 0x121426346378dde 0xef2242c55f0cea 0xd9c4fe860b0a9a)) (q (w 0x11521b3c693090a 0x1eaa242c31902aa 0x127e391875d093e 0x91a0bec17d0699) (w 0x5cc08044c78a6e 0x136c26f83048abf 0x162c2fd816d08e2 0x21320b6c34d072a)))) (q (q (q (w 0xbdc3824305803e 0x13407943958dd6 0xd5400340f38176 0x162e0ec862486ab) (w 0x12022fdc1971131 0x10842ad46258db6 0x18ee17b87a68843 0x14841ce83d70801)) (q (w 0x7c02480fb0b16 0x54425680070046 0x1b5c0b3807d0e6e 0x126163812b0646) (w 0x2c0a18fc31f0ab5 0xc7c10284ab0142 0x64c0da85210996 0x54409583230092))) (q (q (w 0x1b5c03e85bb0e6e 0x14436b40498dee 0x7f2024c0490257 0x76439b80490256) (w 0x1fc19e4049858e 0xc163890901aa 0x15041ab86388007 0x7f410381d10556)) (q (w 0xc363833300a2 0xc340fe4003858e 0x3d2095c2c704d2 0x57416385370112) (w 0x74405d80068113 0x4ac0ea80030112 0x4ae53b89a48007 0x1ca20a8c43312c9)))))) (q (q (q (q (q (w 0x1b1c15641b589d2 0xc16381f500a2 0x3c4458835683eb 0xb1c457815d03ea) (w 0x5740fa80f9080e 0x12f207cc2c7115e 0x1c920fac89f032e 0x64c3af80b705fa)) (q (w 0x7942e4889f0ef6 0x3ec2be80030046 0xb1c4394205858e 0x1aec2bb84b684d3) (w 0x2dc0018023032a 0x3ec13481f7013a 0x21fa0cac003058e 0x8140ca889f03ea))) (q (q (w 0x35403f836f0092 0xb1c07d802301f2 0x65618682e30006 0x15e441541f5880e) (w 0x646315864d0322 0xd8c53b8af1104a 0x10040f285c90ef6 0xfcc4008a91102e)) (q (w 0x65402480f9018e 0x7d400181a10ebe 0x29540de8926840b 0x15cc41284bd09be) (w 0x6843af8205105a 0xdbc0bc8049058e 0x205c40080d500fe 0x7d407c80031522)))) (q (q (q (w 0x20b40c88af0840b 0x21fc3af84bd0ae6 0x1004102889f0326 0xd8c3bd8a91102e) (w 0x3bc0fa88010b92 0x35403f819507e6 0xb1c0f280f9018e 0x1261b780030092)) (q (w 0x3be18b8a290005 0x8c20283290111 0xc16380ef113e 0xeaa011c0490faa) (w 0x1243ea82c705c6 0x64c179875e8113 0x17243bd808906ae 0x8c35d81e50006))) (q (q (w 0x22616388d68047 0x22402488930005 0xbdc3ce40ef8046 0x15dc0fb87d7013a) (w 0x224077876b0762 0xe00180490046 0x8e0d58199000d 0x26b2024c0030e85)) (q (w 0x124160808983b2 0x2b2c15d40ef8e86 0x6460e881f301f3 0x1d0c0cac2c114d9) (w 0x6463a1807f0322 0x123a0ccc2ff1055 0x6642b7882d14ee 0x9ac3af88251002))))) (q (q (q (q (w 0x1d0c0c8877b04ee 0x27f41fe419181de 0xf2429786690d26 0x293c40b82030716) (w 0x29b40e881fb113e 0xb041288801137e 0x9ac3af84e300fe 0x9dc41285470a1a)) (q (w 0xbe435d41f59056 0x51409e84cf05e2 0x1d7c13b88c10642 0x1fc160882b04d6) (w 0x1fa09ec1f5105a 0x1faa03fc743032a 0x12d444f4145849a 0x273c3bd8145102e))) (q (q (w 0x4f403f81d103e6 0x9dc13588250ebe 0x1f5412880ef0e86 0x124282407f8322) (w 0x17243a180f90e86 0xc8c4ce882c81f3 0xc5c441413d860e 0x3e43bd8743076e)) (q (w 0x64618b8600828b 0x656214816314a5 0x2a3407e819305c9 0x58c0328123032a) (w 0x1d7c17a8725081a 0x4f434f85f90322 0x1b1c183882b104a 0x9ec191882d0aa2)))) (q (q (q (w 0x3f63bd83170d76 0x5141db882b0af2 0x3e43a1807f01de 0xcf418b86ba827b) (w 0x220c3bd414585ee 0xc5c38387f68323 0x6463bd82c10322 0x64e4008a770fa9)) (q (w 0x3f419e88ef0561 0x4f40ea82c10322 0x1d0c02480ef00fe 0x1c9409d81448093) (w 0xb042bc882b0602 0x4f4024877b03aa 0x12607c874300fe 0x22942e48acb1279))) (q (q (w 0x1d7a03fc743059a 0x12bc3b140ef87aa 0x1d7a07cc57d0ae2 0x12bc24640fd918e) (w 0x1d7c07e84bb0972 0x15c43b140ef81de 0x3be3af80ef01fb 0x1d2209ec9fd0ea9)) (q (w 0x2dc38580bd0602 0x6562be875e8323 0x241a0e8cadd0ec1 0xfa41a288e30c96) (w 0x10cc1fa86870822 0x17643ac85470eaa 0x12a43a882db080e 0x261c2ab41d58762))))))) (q (q (q (q (q (q (w 0x7ce3258685041a 0xc1c19e82511515 0xdc0f988410542 0x5844cb80fb018e) (w 0x1d2c13c83010e16 0x136c3a883cf03aa 0x17641d887590952 0xb6c2a384070e56)) (q (w 0x1434349813c83ab 0x123425880f8827b 0x192c13e87590762 0x151c39581d5027a) (w 0xb543a4413d891a 0x6443af80ef027a 0x3f40ca875d03a2 0x1d7a077c6e90ebe))) (q (q (w 0x31435740fd891a 0x64624e847a827b 0x16ba0e8c1c7126d 0x274410689bb0a92) (w 0x20ec326884704fe 0xe4c0f441d589b6 0x1d2c4f482830152 0xdfc0de8349013a)) (q (w 0x16dc2e6861303da 0x1d4c52886bb03aa 0x1d7c3a786ad0eb2 0xf3c1fd8add0ec2) (w 0x1d2402081e501fa 0x248438541f381de 0x151c2938a2083eb 0x132c0d9882283ef)))) (q (q (q (w 0x244a5849110b2 0xb1424e85d9048a 0x1d7c07e80f90367 0x23940d941fb8b56) (w 0xc043858275058a 0x294435d83170ebe 0x6ce56e87490ec2 0x27442c2853d0d6d)) (q (w 0x19340ea847108ee 0x944383420384fe 0x17344b3820b03ba 0x8160de83170cb2) (w 0x1d4c102883b0405 0x105c2aa81b30eb2 0x1cac04e82c50d5a 0x1c2c52886bb04ea))) (q (q (w 0x15c43b187610602 0x1d743af8add0e92 0x6ce07e80ef032a 0x151c26d8a890409) (w 0x1d6453d81fa840b 0x1d8c39581b3040a 0xb143858275013a 0x294418086bb0ae2)) (q (w 0x1d7456e87610e92 0x16420d9c75f032a 0x4f4385817105f6 0xafc1498a1d1242) (w 0x2b743b0875f0366 0xdac4b785d8827b 0x65407e875f095e 0x29ec3b181e5027a))))) (q (q (q (q (w 0x21144b341b38ebe 0x14020fdc1c704fa 0x173449d42058806 0x1040f981d504ba) (w 0x1d4c0fd82050ea2 0x79407e86ad0eb2 0x15c43b18add0ec2 0x3bc0ca875d0ebe)) (q (w 0x6cc3a4813d0e96 0x1d7a0d9c75f0ae2 0x74c357426991ae 0x12cc47f8245095e) (w 0x15c43b1819501fa 0xf7c50041d38ebe 0x1d54155c43304ef 0x1d8c2a384ab048a))) (q (q (w 0x1d7c07e83cf0ae2 0x1d6456e876109b6 0x1d74134875103a6 0x1cac13480f9032a) (w 0x3e607e875f0366 0x1d644df8057095d 0x3f406d875f03f6 0x6543ae8add0ec2)) (q (w 0x1cac09e874b01de 0x247c26588228367 0xa8a0e9c49110ce 0x193404d827f02da) (w 0x18cc31585eb0bee 0x12640f988cf15e2 0x1ab43ac875309b6 0x151c39589790e9e)))) (q (q (q (w 0xfdc13c8add0ec2 0xe3418889a301a2 0x6543ae874901fa 0x1d7c2b8876301de) (w 0xa0a0b6c13d0e96 0x22e455382a30152 0x17ac2cd85f70136 0x2bc440f863302f2)) (q (w 0x5b40e9836106d6 0xfdc068838d0622 0x65407e874f0eaa 0x1d2c077874904f2) (w 0x1d7c2b88763027a 0x4143a481b30e56 0xb642a185710ec6 0x1c2a07cc75f01f2))) (q (q (w 0x1d843a480f90602 0x10cc57b40f995ba 0x53c3aa83f701a2 0x3f43b080ef0836) (w 0x4f43a5876315ba 0x3e43af82d103ea 0xba2077c75f0ae2 0xa6207cc3e90c36)) (q (w 0xd541f440fd8e32 0xdcc2c380e6827b 0x39e285843b07d6 0x17720b6c4db0405) (w 0x4e40414195811e 0x14b40ca852a8273 0x28e14280a2832b 0x36006801103d9)))))) (q (q (q (q (q (w 0x4da008c13101bd 0x37e066812d086e 0xb3c05e80530035 0x14e50682008037) (w 0x37e0a5831101bd 0x24f2096c4470a55 0xe6a098c1e5033e 0x63c23b41378aa2)) (q (w 0x7ce02487948367 0x193c336853304b2 0xa3445c853d08e2 0xfec07341f5831e) (w 0x1b6441687031002 0xd1c1a4825b04a6 0x11d40d985330a56 0x18a42de883f0b82))) (q (q (w 0x7d42f185e90bce 0x217411484d3079e 0x5a405b80a50af2 0x39e2b7818f08d2) (w 0x39c214842b102d 0x304003848f01de 0x86408140e78aee 0x48c090815b0276)) (q (w 0x861b784290042 0x175410e81c711c1 0x1d0c12c85330ce6 0x1e2090c0ef079e) (w 0x77c24d812105e6 0x3c404082c305ae 0x18400b8103121e 0x132c26980ef000a)))) (q (q (q (w 0x1a52002c161023a 0x40c154821b0662 0x1b403d80950126 0x58408e8005000e) (w 0xfa41b5840b0592 0x15dc21485030042 0x102a002c36f0af2 0xeb41da83e90592)) (q (w 0x10a427640178852 0xdbc2bb8017000a 0x1624780e710ba 0x25fa00bc5791049) (w 0x61c010c4df11d2 0x1fc381881704b2 0x2b3c00b83cf0ef6 0x186002848f01de))) (q (q (w 0x15dc03083810ef5 0x291c1be4005800a 0x18626b84e5125a 0xf341dc83110b1d) (w 0x184476852d011e 0x14341b2860f0c1a 0x110c407806c80c3 0x1f541648405103a)) (q (w 0x20605b8429000a 0x10a4182833915dd 0x1f9417486ba811f 0xfb442a83310d32) (w 0x23c42681b702e6 0xb3c38183f701a2 0x1e5440084331242 0x2b3c369848f105a))))) (q (q (q (q (w 0x15dc3bd856f0b56 0x13242178060811f 0x19b449186210bea 0xf34421869301be) (w 0x88c32586550c9e 0x117c453825b04a6 0x186286824d14f2 0x1f0413a879515a2)) (q (w 0x15e4412882d0db2 0x25642e848f0ade 0x1d0c12c824d15a1 0x2094416885d012a) (w 0x256300856f0af2 0x24c08e86cb11b1 0x207422182c300da 0x2dc04082c902c2))) (q (q (w 0x15dc00287d50852 0xba4183838c8103 0x133422e879501cf 0x20b4247885d0a06) (w 0xe343ca40f18ade 0x178a090c307062e 0xfa20b4c3f70d06 0x22e20b9c34f0706)) (q (w 0x29415b879502d2 0x23cc50981731192 0xe7409082e905d6 0xbcc35d80f110ba) (w 0x15e441684291002 0x63c381848f0ade 0x25456780ef102e 0x15dc3ea80810e06)))) (q (q (q (w 0x1600280ef011e 0x3da040c25b11ed 0x8ea047c0f5012e 0x10c45234095847e) (w 0x3c62bb8726812f 0x1dc207bc245092d 0xb142a2412193fa 0x27d40f3896682d3)) (q (w 0x1a5c34d864d0b62 0x14343b88a2113fa 0x15c4246877f0a8e 0x1dd42bb877d09b6) (w 0x27cc25d84b10e5a 0x5a63bc876b02d2 0x12c4396810b0ee9 0x1a6c2d885450976))) (q (q (w 0x1d943b5877113fa 0x22342a3848d02d2 0x1de42b8877f0a1a 0x15ea0b9c76b040a) (w 0x1a642ab8549082e 0x18bc42a88470b82 0x126446783f10c56 0x10cc1fb830f0622)) (q (w 0x12342a380d1071a 0x1cb43b486b109b6 0x1d943b8877905b2 0x5cc16d86eb02d2) (w 0x240412182e88367 0x215434c89fd0a0e 0xfdc06886bb07e2 0xd843b889a30866)))))))) (q (q (q (q (q (q (q (w 0x1dd40e9848d0662 0x1dac2ae85470366 0xb6c37581690eca 0x27cc446817305b2) (w 0x6de2b8877e8367 0xe2430241b38366 0x19a433988410baa 0x120c296830f0622)) (q (w 0x14340e384e304b2 0x71c0a8877083bf 0xc3c1e2834c83cf 0x212c41a80cd01a2) (w 0x33628681c712ba 0x33432d86990241 0x151c28681c709fe 0xd32066c7790d62))) (q (q (w 0xd9421b830f0c1a 0x257453589fd1156 0x17cc2f885b10d32 0x79c2e584ff019a) (w 0x1ac4446848d0a8e 0x1d940e382db0dd6 0x5cc16c872d02d2 0x1de40d981b70a1a)) (q (w 0xdbc49440cd8afa 0x2ad41f44121819a 0x5844cb80b70d96 0x1a1c208841b0e1a) (w 0xb6c3b883f50866 0x136c1b7877f0a8e 0x22342be8779079e 0x12342b880cd0eea)))) (q (q (q (w 0x11c0ed86b282d3 0x2dc07d849b0dae 0x106c283870d02c2 0xfd421986871402) (w 0x151c090877106d6 0x136c165836f0efe 0x15f43bc848d079e 0x5a42b880cd111a)) (q (w 0xe1c12441698eea 0x1924320859b0c2a 0x1041fd83cf14ae 0x5cc58a8a0082e7) (w 0xf3c3b486b111ba 0x1eb20b9c411019a 0x104c0b9872d05b2 0x151c09085a7082e))) (q (q (w 0x1da435885710efe 0x1de426d81690dd6 0x1dd4066888d0afa 0x63403a4121891a) (w 0x3320b4c29d09fe 0x3ba066c76b0806 0x136c4a6417384e2 0x6de5388a568367)) (q (w 0xc442b582831369 0x7d624e81d283cf 0x136c2d384990b49 0x10cc0fa83110eea) (w 0x7943b88a7d071a 0xa6c1b787690d62 0x3341e783fb0a46 0x9da100c5710efe))))) (q (q (q (q (w 0x151c06683cf09b6 0x1242101c5710efe 0x80c3ba42198996 0xf74291857108b2) (w 0x12ac3b884330407 0x1dfc16c83610f5a 0x80439689290ae2 0xdbc2b8877f06c2)) (q (w 0x257a100c523019a 0x1fbc4fe84170826 0x21540a9863d0d32 0x2bc418881b70c52) (w 0x8043b8838d0866 0x3341fd87690d62 0x22342b8877f0a8e 0x4862ec8120836f))) (q (q (w 0xb1409085410405 0x3341b78a7d06d6 0x1dfc44687710866 0x3440db42018ae2) (w 0x8043b241b78ee2 0x101c09041b7836e 0x24a40db86eb05b6 0x3341b785710efe)) (q (w 0x48624680cd8a46 0x486090857d0ef1 0x6de23381c10569 0x8065548319072d) (w 0x279a101c1210ef5 0xd9c1f5421b882e 0x27f404b85690a76 0x87621986930c52)))) (q (q (q (w 0x7da111c43511bd 0x68c07741f789b6 0x8a622f89508347 0x4ae515812b105d) (w 0xe3c1ec81671529 0x12ec4998055069e 0x15c409540558806 0xf3c010412b891a)) (q (w 0x158a010c18704b2 0x141c29780970786 0x1a6449b81bd0926 0x18bc42a85f70b82) (w 0x6441f884d30c66 0x15c1a98361137e 0x9fc4f0423b8866 0xfc431985eb0baa))) (q (q (w 0x137c24c834d119e 0x48411d881900c2 0x1f0c36e82d10a86 0x10cc06887d701b6) (w 0x1d14515825907ee 0x12341c6830f0622 0x255c40c40619006 0x14044df81c700ae)) (q (w 0x123451583f700c2 0x1f5c20180db0e8a 0x2062030c80301a2 0x140451584b110ae) (w 0x1843cb82c50a8a 0x1863a287d70806 0x22b43b882d10409 0x136c23886550bd6)))))) (q (q (q (q (q (w 0x5fc23185771006 0x10406e88010f96 0x63403a817f03da 0x1d606887b709fe) (w 0x3ba06ec2cf09f1 0x16a42f0417f8336 0x1edc29f8830831b 0x25a405c82908337)) (q (w 0x1e205cc2cf0e62 0x83c20f423b85ee 0x143a09dc1630276 0x160c2328983125a) (w 0xf4c1e68433086e 0x285a12dc50d079e 0x17d424383bd0446 0x158c0e285390a9a))) (q (q (w 0x25c12d89650ad2 0xf3431488430d26 0x9a628683cf07a6 0x8e629982390a55) (w 0x9c621980d11351 0x3ba0d6c1ad01dd 0x258c3b742858e7e 0x23240ba42a381de)) (q (w 0xab612c8a3282eb 0x78a15ac5770e05 0x28c05841e38c8a 0x1dc13040a3801a) (w 0x2c655180ee80ef 0x1754456800d0085 0x62c33085eb0bee 0x20ca006c1c71322)))) (q (q (q (w 0xa5a021c62509de 0x34438d426192d2 0xad438242978dca 0x23e524808e8577) (w 0x1b2c06c807b0565 0x8ae11580ee8567 0x8f611e823f0d01 0x107a11fc2f50d75)) (q (w 0x83c0774217842e 0xafe1808a2a841f 0xb1e16c88a505a5 0x1afc365804b01c1) (w 0xc1c29b80f501f6 0xb641b680b7080e 0x386380800302c2 0x123204fc2c7013d))) (q (q (w 0x1ffc2f8869908f2 0xdb4515892b0612 0x26c414087ff0612 0x2bc40a785968503) (w 0x28ac4d8848d0836 0xfe404384f306c6 0x1ffc16c88d70fa6 0x1c8a043c0030e02)) (q (w 0xa043c98087013e 0x9d40438722813f 0x1c8a043c09f0d76 0x3b43bc80e1057e) (w 0x4ec19e40e185b2 0x1c8c17f80ef113a 0x3841c68301060e 0x1de451589b1091a))))) (q (q (q (q (w 0x1aec043879301da 0x21e16c87ff013e 0x209204fc2ff104d 0x79c1524087810e) (w 0x2392070caa70506 0xec12b40ed862e 0x986244826084af 0x3ba137c26f01dd)) (q (w 0x6ac07741af835e 0x6860d080ee8357 0x3ba13ac4eb01dd 0x8b407742338466) (w 0xa0627e80ee845b 0x3ba141c4fb01dd 0x8bc077406980d2 0x1b6110806c845f))) (q (q (w 0x3ba135c26b01dd 0x19c07742118422 0xa9627780ee80cf 0x3ba15fc4f101dd) (w 0x89c0774215842a 0x18e03180ee844f 0x3ba032c06501dd 0x239c07742c7919a)) (q (w 0xb2e4b180ee8593 0x3ba169c94901dd 0x1a9c07742e38d86 0x99613280ee85cb) (w 0x3ba178c6cf01dd 0x1b6c07742f38d7e 0xc1653380ee85eb 0x3ba186c62301dd)))) (q (q (q (w 0x19fc07743198c3e 0xcce55d80ee863f 0x3ba02ec05d01dd 0x280c077405980b2) (w 0xd3e25080ee868f 0x3ba1aacad901dd 0x84c077436792e2 0xdce1e080ee8427)) (q (w 0x3ba1c1c80501dd 0x1f4407743878f22 0xe2e28c80ee8713 0x3ba120c24101dd) (w 0x98c077438f90e2 0xe6e2e180ee84c7 0x3ba1afc35f01dd 0x27e4077439d90da))) (q (q (w 0x161108004875b 0x3ba011c02301dd 0x4ec0774221948a 0x10e02180ee8277) (w 0xb1c00381ab0531 0xd7c1cd800681df 0xb1e17d86ba8357 0x1f5a07ec02301f9)) (q (w 0x1f7a1d8c8030e22 0x3f21dbc0070e32 0x261437240fd8666 0xec438243338e2a) (w 0xafc1d043b18f2e 0x3bc1f18382857f 0xd84308890a8783 0x217c4ff8a2486c3))))))) (q (q (q (q (q (q (w 0x8c1c843c3829e 0x24744ff8248878b 0xf262bb87d68493 0x1d121ecc0870e81) (w 0xb5409043df85f2 0xbe41e2812087c7 0xfb635d83eb85ee 0xe821d8c3b10e89)) (q (w 0x29c07243f18596 0xc0c41740cb8196 0x102e05280ee8803 0x2c2215c0190efd) (w 0x62c0b640b182fe 0xdc4305843c82db 0x1adc2f680010b0a 0x27d423889d10a7a))) (q (q (w 0x1a2c2f5864f04fe 0x171430b86450d22 0x136c32885750aae 0x62c392857d0e46) (w 0x1c521b8c6a50e26 0x1fbc38a442f840a 0x193c4fa871b040a 0x15d42ab86450d16)) (q (w 0x10d62a384db0316 0x7940fd84150e1d 0x258221dc57d0e46 0x2ec32e82ff0736) (w 0x10ec0ee815c8177 0x64387809d05c6 0x6618082ff12c2 0x26404982a90d55)))) (q (q (q (w 0x197221dc1610dae 0xb8c023843b0606 0x76c06a816701f6 0x1aec04e88d10dae) (w 0xb8a023c2db05ee 0x11c06640d58ace 0x3aa023c48d057a 0x2882066c3fb0b72)) (q (w 0x197215ec54709b6 0x208a0cbc1970352 0x8662ec80090432 0x91410c88d70369) (w 0x12cc2b881970afa 0x259a0cbc48d05b2 0x19342d888f91476 0x27f412886970d36))) (q (q (w 0x1ca42a3850d057a 0x136c25d871b0ae2 0x1c8c0cb871f01e2 0x9da15ec2050afa) (w 0x29dc219836b0956 0x1c6c2a384db079e 0x1c8c15e87150e3e 0x1ca20cbc1970afa)) (q (w 0x3c40cb82778ae2 0xe5a0cbc2d9091a 0xdc400083a70122 0x193c04d827f13a2) (w 0x1a4434580df0bd6 0x15d432885570d0a 0x25e424687130d4a 0x1c240c582790a8e))))) (q (q (q (q (w 0x15dc39384db032e 0x26ea048c57d0e46 0x257c38b821d0c96 0xfdc1c684990622) (w 0x104c20b871b052e 0x1a940c584db0122 0x12341b786e50e26 0x15dc393854712f2)) (q (w 0x1c3c13c81970e12 0x14d2048c57d0e46 0x207c17f817f035e 0x1c9c048871f03a6) (w 0x65c2be84a90aee 0x1ca416282d10242 0x15f41b581f48123 0x27a445940df832e))) (q (q (w 0x16dc3358413082e 0xf3c1fd81d50b4e 0x151c4bc84db0082 0x1e842ab41d384f2) (w 0x1934423828d041a 0x17ac03741f59076 0x19442ab83490d22 0x7a210ec4db0a8e)) (q (w 0xe4c38d80a507f2 0x1c4c1a2834907d2 0x26c03741e98082 0x7a410686550bd6) (w 0x9740df821d0822 0x17bc2e6897f03da 0x136c0e983ff03ea 0x1c8c38986a50a8e)))) (q (q (q (w 0x1c2402082790afa 0x1a24078806f832e 0x24438a80df0e3e 0xb4409086e5032e) (w 0x24639482c50e1e 0x1c9c0fd85fd0e3d 0x1c8c16881210aee 0xb1438780910afa)) (q (w 0xccc0cb87090e52 0x65c38482c50122 0xdac48f40918ae2 0x24616d809081bf) (w 0x6fe12283dd08b1 0x2442ec857d0ae2 0x15f40da41d3893a 0x12340e981970bfa))) (q (q (w 0x13a424641b58ae2 0x6d4048857d1136 0x6d60e985710e52 0x86c34c8ab30c41) (w 0x11941888b01146a 0x172c33486850be2 0x2b840e88a2710b6 0x14342a38279038e)) (q (w 0x2584076870e83a7 0x65c048870903f6 0x1c8c39481b50e3e 0x7544ed41e98afa) (w 0x123410287150082 0x244352809d037a 0x1c7c4b081e90d12 0x1c8c0cb8709036a)))))) (q (q (q (q (q (w 0x1bc38a420d8afa 0x1b94106870f040a 0x6d438f86890122 0x1be0f48729032e) (w 0x10441f482b3011d 0x258405d88fd086a 0x65c3848729091a 0x1bc048857d0e46)) (q (w 0x1402047c1b50e3e 0x7a4048808f0812 0xa6c00c408f80de 0x65c384806f011e) (w 0x1be2b881b50e3e 0x173c33681b30919 0x15f4391825912fe 0x1bc09083c5030e))) (q (q (w 0x24421781970e12 0x23c16a86e4811f 0x9da047c06f0242 0x65c384808f10ae) (w 0x1c8c0378121078a 0x10cc38d408f8afa 0x1c2412c854710de 0x4841e284e3032e)) (q (w 0x9dc2be872300de 0x15f40df40bb891a 0x17620cbc5d9093a 0x1c7c05d849d07b6) (w 0x2440378121011e 0x1ebc4e7406f81e2 0x26bc273821e811f 0x75a048c8470c9a)))) (q (q (q (w 0x3ba05dc51b041e 0x27941c740bd817a 0x6e03e801a81e3 0x8b2039c54700e5) (w 0x6d6108841f04de 0x1a020dfc1bd0c59 0x8f42968235046e 0x1be037872483af)) (q (w 0x20b20f4c3030789 0x83603780c30dbe 0x20b41e285770801 0x3f4037420d841a) (w 0x5960b2806e81fb 0x2532061c0c300dd 0x10aa10ec25909c6 0x8362bb882f041a))) (q (q (w 0x3da10fc42300dd 0x1ba07bc1d90956 0x1ba002c2fd000a 0xa1403741d980b2) (w 0x8f614082be846f 0x1ba106c20d1059 0x106c1f4826f816e 0x155c1a282778822)) (q (w 0x19ac32688471122 0x117c26d854714ca 0x113430685608503 0x25c295887b06ca) (w 0xbc24385631326 0x1a4c2e0864503ee 0x1a3c225802b1086 0x155c4cc86850d1a))))) (q (q (q (q (w 0x151c1a2833f04ee 0xa0422f84db0a1a 0x158c096855683ef 0x193c349868b0cda) (w 0x117c0fb846f0c96 0x4b6286854709b6 0x46c1b983af00d9 0x364365804b0286)) (q (w 0x5844cb85370b1a 0x106c13b806f016e 0x12e00182db0822 0x15f44df80550f95) (w 0x29941ea800305b6 0x1a3434985c100e6 0xf542be80870d0a 0x131a02ac5470aae))) (q (q (w 0x1bc35d8373016e 0xf14090830105ee 0x21c025805509c6 0x782025c57d041a) (w 0xb8c06c866f00ce 0x2dc3d180590276 0x48c1c3890e80ab 0x1544cb406d823a)) (q (w 0xf14090830100de 0xb6c2a9805589c6 0x3ec30a89548287 0x2dc0b087cb0cda) (w 0x1bc1a2835311da 0x106c13b8447088a 0x170412d852a83c3 0x155c342868d1086)))) (q (q (q (w 0x1edc2a3814303c2 0xb6c2ec850d0d8a 0x9dc1a987ca8287 0x1542a3855714ca) (w 0x1a5c34d88470b82 0x1fec2ec8143137a 0x151c2a98a1f0e72 0x220c090405585b6)) (q (w 0x1a0f0c3c50287 0x7860f0805980b2 0xe8408c8389121d 0x1b421381e100ce) (w 0x134c05b8161132e 0x1f3a036c2db09c6 0x1cc3f78197040a 0x1a1434786930c8a))) (q (q (w 0x1b40374073841a 0x138c1e281210602 0x151c039855680db 0x243a039c2db041a) (w 0x24c06c811b0552 0xe1402d807b0132 0x265c07d801d10e6 0x7616d80b702c2)) (q (w 0x9dc00e841b00dd 0x741f4405b8822 0x1b4039401d816e 0x2bc2036c04b00b6) (w 0x1f4c1fa836306f6 0x10a039c34506a6 0x984090807305fe 0x265c07d80c7006e))))))))) (q (q (q (q (q (q (q (q (w 0x17642be80b702c2 0x41c207403785b6 0x114c01783cb0a96 0x18f434c8ab708aa) (w 0x18bc31488550b5a 0xfd421985470c56 0x1e6c289851506c6 0xf6421983f50072)) (q (w 0x10e2be86d50f7e 0x15f4021889b0fa5 0x205401b806f0bb2 0xb6c106805500da) (w 0xde2be804b00b6 0x1aec03782b3132d 0x48416d83eb0602 0x1fbc39c404385aa))) (q (q (w 0x2dc00c40558e66 0x10c14d8055008e 0x1a3c32282d50242 0x136c0968557040a) (w 0x16c16d820d0a8e 0xbc200cc0370096 0x99201bc14505fe 0x109c19e89d5042a)) (q (w 0xc040378161003a 0xf8c2be82db05fe 0xdb418383ed0096 0x12342be80db0032) (w 0x10e09a81948033 0x200a00cc4070031 0xf5416d80190256 0x11e2bb80190e8a)))) (q (q (q (w 0x143451380290019 0x12e22f82791456 0x1aec2a8827b0451 0x12344018433082a) (w 0x6410685770f2e 0x11c025804703ca 0x28ac106801901b6 0x1b2c177404b8032)) (q (w 0x16e16d820480ab 0x12e00c804b0792 0x15dc3eb889b1031 0x12e00c804b05b6) (w 0x1764036ca771005 0x15f410688271032 0x101c00c848d05b6 0x522039c5770096))) (q (q (w 0x179c34986450b82 0x2661fa85e30bd2 0xacc107815d01e9 0xa6c45680a50202) (w 0x2dc06a8796816f 0x200c53b82fd0132 0x209c3e186dd00e6 0x15dc24682db0afa)) (q (w 0x101c023820d0032 0x1aea039c06f0096 0x15dc1448073096e 0xfd442987ee80e7) (w 0x104406388030866 0x209c203801d132e 0x123403982db0afa 0x64106804b0aee))))) (q (q (q (q (w 0x1f5a00cc04703ca 0x641f1401d80da 0x11e54187328033 0x1772025c02f0909) (w 0x2c2036c09507a6 0x6c36b407386a6 0xf142bb83de8037 0x157c31a40958d76)) (q (w 0xa544908293018a 0xbb204ac2d1012a 0x2543a14099848e 0x2c62be83d8812b) (w 0x6841b340b78e86 0x98c0d0822a81b3 0x3ee188858081eb 0x40623084d908e1))) (q (q (w 0xabc15881dd0271 0x46e135833c820f 0x134200dc4050035 0x88435d412b8486) (w 0xc04096c06f05ee 0x4e6152839c826b 0x1c120a2c2f5103d 0x4ec35d414980c2)) (q (w 0x1bc10182f7026a 0x21042cd80e0826b 0x29c188863d0c92 0xf0c1c68a610156) (w 0x106c21983f701a2 0x38617f82028157 0x1a1a09dc1990405 0x1ba0cac3a50746)))) (q (q (q (w 0x1342c641238246 0x69449e404d913e 0x662b88018832f 0x696013802b03d9) (w 0x8ca0eec21509a1 0x1ec13180630342 0xac49b86b480c7 0x10941d6407b8052)) (q (w 0x1f042be87be8343 0x1c0c2be870083c3 0x886332820c83ef 0x16603780c100b1) (w 0x1b52121c7111001 0x1f4a12dc6d90afa 0x85a130c7d50afa 0x15f427a407d80fa))) (q (q (w 0x3ce20280f2842f 0x127a043c087039d 0x3c02241cf82e6 0x11624e8218801f) (w 0x6d210cc33f0b3d 0x105c0ca41b582fe 0x8060178200832b 0x8320fac18b03e9)) (q (w 0x15bc10642638ae2 0x9de2b9820c84cb 0x832140c32b0419 0xc7410642858646) (w 0xa96192820c852f 0x832154c3270419 0xcb410642b1865e 0xb5628e820c857b)))))) (q (q (q (q (q (w 0x832177c4950419 0x1574290420d8ada 0xc8e2ae843e863b 0x1ba087c10f00dd) (w 0x45403740ff81fe 0x44e089806e822b 0x1ba088c11100dd 0x1a40374325884e)) (q (w 0x2d605a806e80d3 0x1ba193c42900dd 0x57c037416182c2 0x58e0b1806e82bf) (w 0x1ba086c10d00dd 0x2cc03740c18182 0x19e033806e8167 0x1ba08bc11700dd))) (q (q (w 0x56c037406580ca 0x5660ac806e82b7 0x1ba08ec11d00dd 0x464037411f823e) (w 0x1ae082806a80df 0x92c18e84cb0f75 0x15f424b84911072 0x118c2204105893a)) (q (w 0xc2c4c081ed039a 0x1a4c2de859904da 0xa342f185e90bce 0x9ec1fd80410316) (w 0x2acc52b41198aa2 0x106432686411376 0x246c12485b70b7e 0x62c056814f122a)))) (q (q (q (w 0x2b9a0e6c3fb0082 0x30c14a424b8c52 0x250218ec30304db 0x10c4c9432b87f2) (w 0x1a4c2e081cb137a 0x1434342868d1086 0x175c0b783bc8087 0x23c412f81c90bbe)) (q (w 0x117c420884303ae 0x3c075416f8a5a 0x27d4007c46f0516 0x11440b785b50c96) (w 0x117c29583d3089e 0x86c2a482f705fe 0x19a2075c4db0aae 0x89c176416f8cea))) (q (q (w 0x40c037411f823e 0xaa415280828207 0x72e193855a8393 0x89e0ec80670cf1) (w 0x83c174425f8246 0x12442658008854b 0xcb600c882a8553 0x4ae16a812b0935)) (q (w 0x8bc116801f00d5 0x1ae0328082803f 0x8ba16ac0ff05d5 0xe84323821500ce) (w 0x48c033864685d7 0xa9615e82a4865f 0x65a158c2b105a9 0x7a440c40c5818a))))) (q (q (q (q (w 0x65e168826d0aee 0x48a15ec1630105 0x205a034c32500d2 0x29c0294197832e) (w 0x17542cd817b13c2 0x29e2bb881680a7 0x5ee060839b0c8d 0x19c00342d58246)) (q (w 0xd16091839b0667 0x47a16ac06505a9 0xb54123411f81fe 0x5940cb87750c76) (w 0xb5610f80a71032 0xcbc1a4c0c10c8d 0x87c0b28319065f 0xb0419e42d585aa))) (q (q (w 0xb5431d436d84d6 0x29c40c81970eea 0xdc6152808285ab 0xfc21b9c16302b6) (w 0xc641a48069052e 0x65c3ba863b052e 0x18ea1bdc0a71032 0x58c0ad8083054a)) (q (w 0x1dd4053881906f6 0xe343fd437b832e 0xe161bd82d5060e 0x1bf21c3c24b0c79) (w 0x8541748019070a 0x1e3c1a480690742 0xc941d0821508ba 0xbaa197c1d9065e)))) (q (q (q (w 0x5cc1d082750736 0xcbc191817b00d2 0x5ee1bd82d5014e 0x234452b83870f1d) (w 0x1fec06b87cf0866 0xfcc40a83230806 0x43411580f9063e 0x83c1768111021e)) (q (w 0x58c0ad86fd0106 0x58419c83350676 0xb54053817b028e 0x65c3ba863b06f6) (w 0xb2a06bc0a71032 0x5641b8417b8502 0xbfc3ba415982be 0x35c0538819032e))) (q (q (w 0x20640cb87750602 0x53c58c40a7814e 0xa94035812281af 0x3f4101406b8562) (w 0x65e1fc891882bf 0x2d605a82cf0521 0x1c0a140c2b106e1 0x1e5205ec3c5017a)) (q (w 0x80a147c28f05a2 0x90c3ea42b18602 0xbae11f876685ab 0x2a52197c66305e1) (w 0xbf4101434985ae 0xdee47c80a686e3 0x20021c2c0691535 0x5640354387943e))))))) (q (q (q (q (q (q (w 0x49c150406b8822 0x9e40eb81550252 0x4a6033889e824f 0x1cf2059c0b3113d) (w 0x9bc1d541558186 0xd220ebc16102b3 0x662001c00302ce 0x59e101826304ca)) (q (w 0x59a0ccc2770ef1 0x9dc1ec42a18702 0x1f540d9882a8693 0xe2618187968367) (w 0x80a1c9c0190fa9 0x98c3a143a3800a 0x5561668154874b 0x1fa147c289051d))) (q (q (w 0x21f402f43a784c6 0xeec10485a3044a 0x14241e6829705d2 0xab404085330d76) (w 0x1a2c33682f90a92 0x195432785db0baa 0x20944a3830304b2 0x1f04381882b02ee)) (q (w 0x9dc1d3818704c6 0x59c15082ef014e 0xb6c3a1405f84ca 0x56c15e408185ae) (w 0x5560aa816682ef 0xc0c104c2cd06b5 0x254132815502ce 0x15f4413415582ce)))) (q (q (q (w 0x98c41242259056 0x99441542a184ee 0x105c10c42bd84c6 0x6144dd84770a92) (w 0x175432688470122 0x137c0c386730cd6 0x28f4095418584b2 0xc940488a9b0c56)) (q (w 0x10b40a0811d0822 0xce4106880103ca 0x34413682630662 0xab4283880107ee) (w 0xdbc1318703030a 0x24606189cd051e 0x4763818ab90fa9 0x30c1c080910dbe))) (q (q (w 0x137c0c3816700be 0xbbc053815504b2 0x148c15e8553027e 0x17e15e83030542) (w 0x2642048c0650205 0x179c421883f145a 0x62c45685d10bc6 0x40e0e3845f04f2)) (q (w 0x16642d88ae508e1 0x117c2f785f30c9a 0xbcc152815c8257 0x1c0a09fc2eb052e) (w 0x20604086e705b2 0xf5c0e48065129d 0x9bc0ac833d00d2 0x1d0c381826b02c2))))) (q (q (q (q (w 0x506040826304ee 0x55614b83730679 0x50602f814105dd 0x1baa0acc22108ad) (w 0xbec15e41678602 0x17c180872d027e 0xaf40a08167057a 0x50613b8824827f)) (q (w 0xbc407f812900dd 0x1a04008893681ff 0x62c0e388a10256 0x85402a80f28023) (w 0x2cc0348a9b113e 0x3ce17b86bb03b2 0x974283812702b1 0x210433681b30a56))) (q (q (w 0xf3c36c864b0c9e 0x6fc05141298faa 0x17542e088ad0a56 0x1a4434688410bd6) (w 0x11c429c85570d0a 0x130c1e7812913a2 0x15d432280f30faa 0x1f040c581e50aa6)) (q (w 0x4435d82970a46 0x50426d82ef05ee 0x1b643ca805f02c2 0x2cc03580a7057a) (w 0x17c17b86bb03b2 0xc0415e4011857a 0xc04008406b8406 0x4fc15e82db0586)))) (q (q (q (w 0x98c38140118406 0x3fa008c0110147 0xa5c0ec833d0166 0x98c0b082f70d76) (w 0x80c03582bd00be 0x147a008c0110146 0xcbc19e406b908e 0x2ce14b88828147)) (q (w 0x122079c2f70579 0x2a5c0314129858a 0x19410a889f1536 0x9ac16c828105d2) (w 0xdcc1d2805f03b2 0xaf405980f30d76 0x9ac3a1406380be 0xa5c1b9833d04c6))) (q (q (w 0xaf403182f70d76 0x304034406380be 0xa0454d8163113e 0x2ce0ec82df02f6) (w 0x1ac03d841702d9 0x19cc33588410bd6 0x3ce26d818b0cd2 0xbdc35d82630165)) (q (w 0x79406d82bd00be 0x227a008c01100c6 0xcec07f80638182 0xbdc35d815503b2) (w 0x17c15e801104c6 0x2ce08782ec8023 0x3fe2f485bd15ad 0x42095c2d90e5d)))))) (q (q (q (q (q (w 0x4610182bd0602 0x4c205ac19f0169 0x2d605a86e70186 0x4c602f80fd0021) (w 0x25209fc3c500fd 0xa5c1634141859a 0xbec18c86ba82ab 0x55407783c51596)) (q (w 0x17c00882bd0262 0x17e01189ce8023 0x5a098c0c10cf9 0x80c17f82251456) (w 0x5660e0858482ab 0x5520b3c32902ed 0x15e4112417b8702 0x5542be807e833f))) (q (q (w 0x6fe2d988008367 0x44342862915aa 0x2b540df80108383 0x13da0dfc57d0c52) (w 0x95c08083bd0ad6 0x105c0df85cb0c96 0xc40e085570a92 0x6cc0c380c3139a)) (q (w 0x7dc12d81e102aa 0x29c273857d02f6 0xc0c008819f0a8e 0xb441364101833e) (w 0x554080882502f7 0x404515882482ab 0x128c080c1550606 0x404246882482ab)))) (q (q (q (w 0x10dc4de410182aa 0x183c1de83b90a9a 0x4a409541558c16 0x67e2bb87048257) (w 0x1d0c04081d70e05 0x80c002882a8367 0x75e2bb8744837f 0x67a106c20505b2)) (q (w 0x10cc310822307ee 0x25c2c7815506ca 0x1a4c14f8923116a 0x94c32586291086) (w 0x93453c83d3079a 0x834453850d08be 0x80c080836f014e 0x67e00881bf0032))) (q (q (w 0x67c0f285770291 0x441b781bf0032 0x2a6c1da81228293 0x1aec14a8a9d0672) (w 0x1c0c1c689a3060e 0x103440083810ab6 0x30c4e6828f1056 0x30c36f80110292)) (q (w 0x5ec10141498292 0x123c246882a82f7 0x3820a4c149033f 0x3ea0dfc14900fe) (w 0xab41c685490a22 0x1e540c288010382 0x30c1c089cd0e06 0x6fc12c82ff0406))))) (q (q (q (q (w 0xdbc26f87c10db2 0x4040088149014e 0x3ec17f817a81f7 0xcc407c40fb8292) (w 0x80c061826d0532 0x87c17c82ff0d76 0x3ee07d814907fa 0x5ee03f814986e2)) (q (w 0x5ec0c2c857014d 0xb720dfc0110202 0xd3446780530c66 0xe3424c830f0622) (w 0x10cc1fb80d1029e 0x137c1c088010e06 0x1b643e080fb06de 0x123c053817b04b2))) (q (q (w 0x44080882b0292 0x1f9c5654053837e 0x1e5415c89cd0036 0xc0c0a481bf00a6) (w 0xc0c07d401b81f6 0x5ee2bb820880a7 0x52600d8149012a 0x61600881850201)) (q (w 0x3ec10282d106e1 0x14c0a481850036 0x14e2b589428037 0x3ee46d88890fdd) (w 0x526415807f0745 0x200421983f510c1 0x61c04284710a72 0x193433481e50986)))) (q (q (q (w 0x96400885330cd6 0x1f541e785230292 0x29c08084df0036 0x9641c0811c810b) (w 0x4040a4818709be 0x21410180a70036 0x384042c82b091e 0xbfc042414980fe)) (q (w 0xc440468156830b 0x3440e1819711ea 0x200409783030cda 0x25fc2e585cf06d6) (w 0x1f5438181e50986 0x6141018381023a 0x215c0c382590db2 0x6c29180850292))) (q (q (w 0x4408080a709be 0x29fc0b88aca811b 0x1e5415c89cd139e 0x1aec0c28203011a) (w 0x27ba042c08505f2 0x1adc238834d0152 0x1b441878311051a 0x16d42f1863d0c96)) (q (w 0x10cc12580d1071a 0x1f5c38283fb1006 0x9e41d186dd0f86 0x80c053818f09be) (w 0x40404280190036 0x229c07b408d8022 0x1d143eb8797079e 0x29c046812b0746)))))))) (q (q (q (q (q (q (w 0x80c00d80110202 0x384042848d010a 0x99c0628630811b 0x2540bd8084818b) (w 0xb4418e4095811a 0x254046808501c3 0x21400d83c8811b 0x40401080a68037)) (q (w 0x21400c801b0576 0x6e042848d011a 0x21417f80e10405 0x314399401b8036) (w 0x2161e487d48043 0xd941e683d302a9 0xa7c1cc809711da 0x1a4c3368923116a))) (q (q (w 0x7e4325864f1086 0x117c008850d11f2 0xf1c153408d814e 0x20c10782ec812b) (w 0x117c0b78a64818b 0x9e426d80110a8e 0x25cc05f40e1814e 0xf61fd803d02a6)) (q (w 0x14ac335828b134d 0x6c0d540bf89b6 0x406107841e81ef 0x19e2097c0c10ce1) (w 0x5560ec81498182 0xe820abc01b0705 0x123c415416f80d2 0x5ee03489d482e3)))) (q (q (q (w 0x1e5a0c2c01b01f9 0x67a0c3c7950aee 0xb42c4418f8602 0x193c51f86930cda) (w 0x19f20cbc50d0c96 0x227a0d5c0c10736 0x3dc10141bf8736 0x3de0cf82c7031e)) (q (w 0xbdc35d80590689 0x59400d821f033e 0x16607b81850406 0x6fa07bc3810561) (w 0xbc20c2c12300ce 0x2b8c146411f823e 0x1a4434585eb0c9e 0x151c05384db0aae))) (q (q (w 0x24b451b418f8022 0xec12e816a837f 0x12a01dc5c7072e 0x7d4208863f0d2e) (w 0x101402d81350097 0x80c13c8059014e 0x442a3801b017a 0x12c1a2405b8726)) (q (w 0x81431b84030672 0x25e402d87030de6 0x4402c854709b6 0x2f410182790d76) (w 0x1c12025c0a70036 0x6409a405b865a 0x175449d416b8036 0x2c6c01f86730383))))) (q (q (q (q (w 0xfe053805904ba 0x152c34e80d3140d 0x142c1de803f00a6 0x1a1c5008413082e) (w 0x12c26d8979079e 0xbdc13c84330a8e 0x4405e8203014e 0x2a6a025c01b00b2)) (q (w 0x6419288250716 0x1aec02581f702d6 0x6c05e820305ee 0x64376404b80b6) (w 0xe2c19140d38f2a 0x6419281c39536 0x4400d805902d6 0x4c1e6834a82d7))) (q (q (w 0x63c328860308ae 0x2c6c2088053024e 0x18fc3358697068a 0x8140fa83390bde) (w 0x7dc379863709b6 0xfcc1fa816b0e06 0x9e42a384330096 0x29c0c582f70d76)) (q (w 0x34c00880bd0406 0x4e00d805b00b2 0x4c37c80191001 0x1b6400c86a08027) (w 0x129c2d040138026 0x18e412388828097 0x12c0de8095018e 0x9e402c801107ea)))) (q (q (q (w 0xc1c13580190faa 0x6c137816105e6 0x6cc3a183231002 0x16c02c80110032) (w 0x6c05a82030102 0x1be41e782aa8097 0x81426d82450de6 0x1c0c0fb86e70956)) (q (w 0x34c04085470096 0x4c02c80a700b6 0x91c05d40138022 0x12e0ad81630106) (w 0x4c029c32702ad 0x1b1c19080908027 0x2461918173067a 0xb0c13780d50032))) (q (q (w 0x6c02c801102c2 0x58c1648082812b 0xc5c165816f02b6 0x273437582f70dde) (w 0xe5431b40b58036 0x1c1400d80b50186 0x14c0098095016b 0xc7c03381b88027)) (q (w 0x85c10a839b045a 0x5cc35d80679536 0x7940fd882505ee 0x9bc0348019014e) (w 0x44101801b02c2 0x85c172806e812b 0x9bc0b0824700ca 0x1d0c17983231106)))))) (q (q (q (q (q (w 0x16c0698203012a 0x6c02c8011017a 0x256009801902c2 0x9e437c84330451) (w 0x6c05e820303ee 0x1640088547014e 0x4c04a87050dda 0x9bc048401380a6)) (q (w 0x58416182e30032 0x4c00d80590022 0x4e0298013016a 0x15fc0f389d102d1) (w 0x1a2c2f785cd0c9e 0x155c03580a9015e 0x29c0c584db031e 0x442a3827912f2))) (q (q (w 0x164c4dd83bc8123 0x178c2f38693107e 0x25602c8011014e 0xbdc19281c30d75) (w 0x164008801b026a 0x17340d240b58512 0x136c0c5809100d6 0x6c1a24091814e)) (q (w 0x254420807a8177 0x25600885470bc6 0x15fc0f3829d00e9 0x25e40b685ef0b9a) (w 0x105c008854704f2 0x9fc04d80590122 0xac21c4075814e 0x25403a8029004e)))) (q (q (q (w 0x25e40488413082e 0x2c6c0c5854704f2 0x4405384db01e6 0x193c4e8402780b2) (w 0x2bc0ca868b0b0a 0x19442ab85a70152 0x1640088547031e 0xa605384db0316)) (q (w 0x56c0b181010105 0x10cc01484110176 0xcc097878b07ee 0xbdc35d80270d6a) (w 0x4c02c80110036 0x9fc55381e6804f 0x17ac2cd85f70136 0xe3406889fd0d3e))) (q (q (w 0x442a380a707ee 0x77428387ff00b2 0x5ea014c57d0036 0x8ba015c57d0036) (w 0x91c041820f0166 0x1d60ad816305e2 0x1d40d580290055 0x96c17b86bb00f2)) (q (w 0x2d42be80270062 0x6c0af80130036 0xc940b98066804f 0x79400d8135104a) (w 0x16407380108053 0xac3ff801b042a 0x7ec2be807900ea 0x44053801305ee))))) (q (q (q (w 0xa42be81ab0036 0x6c0fd82f70d76 0xa605382890022 0x143423888650b11) (w 0x1ad426d80f305ee 0x4c0c580290062 0x4422f80590a8e 0x6c013815f014e)) (q (w 0xc1c1c68802804f 0x97c1f2821505d2 0xa600d80590022 0x1f5a033c01b02a9) (w 0x200c07c846d0806 0x83c11582ed0222 0xbc4123808309a6 0x51c0ad816300ea))) (q (w 0x1aec11380670052 0x16411286dd014e 0x20ac1e2812104f2 0x200a014c7970036) (w 0x1e5c01480679346 0x4c013801100b2 0x4f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(1,118758598451345),(2,16978976813),(3,1327236),(4,1121524964639948902),(5,14832738400),(6,2231320102577810059113947012988934),(7,266416403922609358589608303694592245310829168752271376),(8,1867902),(9,125348754980888),(10,16711630906),(11,16980574320),(12,2039961),(13,1867821),(14,76169705905376451808256097),(15,71334150421572197374328861),(16,109963310071848),(17,12148056108),(19,9298185933924642136092),(21,75264266374145848099340316),(23,945892580172179104599559045151),(24,12214730806),(25,6715348961458999623708),(26,1121522214451314790),(27,6789226065828458242101),(28,12618036868861905264713),(29,65138175666508837146083697596767084550),(30,3578997151557035917329),(31,68912941168623416804450321),(33,518611431156677082596845137583963453587462),(34,9187509981886025072742),(35,60452489658759507140681768),(36,16644497448),(37,596743622711635387215614672924),(38,614083548896227686354506686612),(41,16980410396),(42,102816552403095),(43,9187509983536232071320),(44,1867872),(45,16912449560),(46,15906676780),(47,12282404908),(48,623997041630780703308922593305),(49,136350314700828),(50,79724055724060),(51,76167012667216044300361753),(52,923325894473646108),(53,15385147566807594008612),(54,3991987215282628168577179437186102032840507398),(55,720660612707876892),(57,125907571597356),(58,1062952327201521692),(59,33851730937318614556082182),(60,131957301051450),(61,170436516552711),(62,12550791331),(63,16644481064),(64,12415467544),(65,11678236816),(66,13422788680),(67,8855337975371818467431),(68,828762948092756070),(69,31133492715769044853112836),(70,564534814053498162643154305060),(71,15369429173),(75,1720444884026663003),(76,102815746965648),(78,136901748514982),(79,1135039055009325101),(80,102816619503718),(81,7010591510957118398508),(83,1867876),(85,21104029974472660134309260254442102790),(88,16711024680),(91,11275206696),(92,1080989816798257264),(93,8412706192344652873756),(94,12147064856),(95,309519166034487795658871185429),(96,10000310300),(97,12147925020),(98,7010605008011702435884),(101,84628054391811776824156179),(102,279803768724151286813908172808),(107,279803768724151298359854080025),(108,6899870506420291018796),(110,136354811256985),(111,8560190070193539817574),(112,564538441015424447266901385269),(117,2329668603827992445039621985772342926555712056540717711385),(118,842274297670336615),(119,12147916844),(120,125906229305388),(122,6272654180269088088108),(123,10268680221),(124,8117540274417870086292),(125,314473646385385896419793641534),(126,12147064860),(127,93398669587170067665362969),(129,34155954888286260844371988),(130,616563357873022722258257305702),(131,7010591510957185433702),(132,7140170780869507293366392530960413),(133,108203546837467422882455593),(134,88521089130524),(135,88521089064988),(136,121506840666140),(137,85222151528476),(138,121506437898268),(139,121506035245084),(140,1416251144686248543483082448402853336099004436),(141,855785095612858412),(142,5030532803664679013207534257643556),(143,66497930683823062073573404),(144,16711581748),(145,990879888884989980),(148,12416639016),(149,136901613240360),(150,74961518104144104447639580),(151,819744202622943260),(152,1080952981010907164),(153,84931208228989204689395744),(155,15238055509823473541175),(156,129207985283116),(157,138555109572653),(158,990910678767517844),(159,12147064872),(160,12416622632),(161,136901681381501),(162,125907571097644),(164,1134996176539451420),(166,84628054184644544429195281),(168,124826276857168573766492198),(172,2089276377825304019882875019116548),(173,10805829660),(174,11678261401),(176,10805780508),(177,10805714972),(178,10805313564),(179,6899911046515465134108),(182,567642165837544081752308896625941587107846),(184,16644014176),(185,16174686252),(186,57430876338229554359500903),(187,11678261276),(190,1338770269389334223521617679613958),(191,125905155678252),(192,119989614136321549866778630),(194,74961518225760542215471132),(195,12214829110),(198,38387896273768300467904562),(199,68913383913009629330964500),(200,1121526064956866662),(201,9150485850311984210017),(203,485944323932266990104361188782962526036009),(204,98964503134260),(205,302086991847196984601066487833),(207,1015904),(208,16980221996),(209,125905424130092),(210,162730472669191),(211,125906229436456),(214,1058471819668267052),(215,125905155432492),(218,1062975418691510316),(219,13208440776058034528291),(221,12550856858),(223,1416251146015577966178854239593146896171466800),(224,15975335260535115816968),(228,12818972798),(229,16980475932),(230,172882219790040753777870560340101805842438),(231,8117364591142791118876),(232,11437445226701668032534),(233,1416267480067589807552795577226513294922268678),(234,567611759503721874787141960905917011795974),(235,136900472963112),(236,102815276302364),(237,100616522457190),(238,1071986469458370604),(239,21104030014091577094719889767741464582),(240,917571),(241,129665448186568840202346569),(244,136901345386525),(249,16643440680),(251,10201464856),(255,9187302804207531491430),(256,65139920545477648263511426641215291398),(257,1474612),(258,136902688047206),(261,10920927384338698674214),(263,102816082649132),(264,102815814148140),(265,1058437182904361004),(266,129205167022124),(267,16175177772),(269,14020088513050473930829),(270,111225787599524400567001129),(271,14831845404),(274,16912449648),(275,9298001263803823915036),(276,38387896287281850947977266),(277,792727003912568876),(279,1062946280492335148),(280,10330573032681254363156),(281,1062946280089681964),(283,16978903068),(284,1657386792527724591),(285,1080994211086336053),(286,16980484140),(287,12482682909),(288,842266049990410284),(289,9150048971457422499865),(290,136904768544952),(291,12819325072),(292,279803768724151291762180300820),(293,15237582615368918556697),(295,19042721724462630468452358),(301,917511),(304,13422690376),(305,2039934),(306,2072702),(308,68623971428221527998218611217848934406),(309,11879653420),(311,10268876828),(312,314466089676631044961043947540),(313,1387163114612752404),(314,132507057872940),(315,1974398),(318,107599010140683813456879657),(319,11363649242107258019859),(321,130307497500716),(322,12819292286),(323,1878068121601269795),(327,100067705274396),(331,12819325054),(335,196819494387719),(337,139100973129772),(340,9187546029376956579942),(341,38551628109337729730389787817808683088),(344,12080619549),(345,12550848663),(346,16979787800),(350,1032316),(351,139104127385644),(355,12483272733),(357,129205368479788),(361,6899875010021461950508),(362,9150485837113951854617),(376,11879563308),(377,855776848671612972),(378,15369281580),(386,75264081708555524902273068),(389,1720444884227678255),(390,125907840032812),(394,436896994691325960),(396,104466155331628),(401,1135043461646377057),(402,14832738332),(403,16980353052),(405,84628017435285878737109000),(409,89069904560156),(419,9335110950025614884908),(420,8456634408),(423,1139536611148349484),(424,16175112393),(426,1058473471150161964),(427,136350314733717),(428,15705350341),(431,12147793964),(432,124526701733408231509270536),(435,6899870506421901688876),(436,179227241136199),(438,855784545857044524),(440,12079964189),(443,2292179710790117344050798605680708),(444,129757741654118),(445,1603406818918064164),(446,1783483732595408962),(448,1482905),(449,16980344876),(450,9150638990843604992028),(451,917590),(452,1135007165279739933),(453,1085496715362746412),(454,4685909891718998056985),(455,125905088454700),(456,16711590052),(459,1765436344710070278),(461,12550692908),(462,129757741097004),(463,314473646385412901522735800361),(464,1917132),(465,16980017197),(472,76169706153098623186862183),(473,123615100264523036400721926),(475,990910678767673506),(477,1837526928123854914),(478,1769972933713297474),(479,1806001730732261442),(480,16980025388),(482,16711589932),(488,1891573973285437520),(492,16107044904),(493,127558718529717),(498,128657692524572),(501,16711131195),(502,16711630973),(503,3800421132487614578713),(510,14564270176),(517,12147064853),(518,136354273919004),(526,37480611536681379310354460),(527,12550750352),(528,16980476000),(544,1860056471669530677),(549,943348697831747054072993947737),(581,1117018614018777236),(582,2039904),(583,2072672),(584,130857454583910),(590,136904835899494),(594,8892402610752518905958),(597,136904835407974),(607,1121524407165583400),(608,9150666052577034305639),(610,72542928694232192385818678),(633,136901479964774),(651,63473212966840620113051787593081520194),(666,13355991172),(677,262470491963644309505084358662),(690,10330613570575056158737),(698,15790975939177983213604),(708,520012603719168189491750926139030526828550),(714,139104865829085),(717,3547417),(718,1860038329056813078),(722,1416267480067549242739936130675419320674287622),(723,172884213875435734259517426033762584698886),(736,3481969),(738,3514697),(744,16020112000496532172603412),(746,3547433),(750,14811038588914364519153670),(754,12986944725439259844629),(757,3547445),(758,30529029805961730265759748),(763,3547447),(765,125907571646627),(770,3300600133066815493287998084172159690492493830),(771,262470491963644302907209203716),(772,279803768023161510011229995033),(774,3252551),(778,3449161),(779,3514711),(780,100067035111527),(782,1062975417483550822),(784,63473212937124617897047596412019277830),(787,2292174755704602402217194485432326),(788,3383639),(794,92369849450536),(796,761192459732680849),(802,3514721),(806,3416421),(807,3449189),(823,10872717398),(824,100066430844982),(827,89070643478552),(828,138549337817212),(841,3383679),(860,106389641527148872808988745),(861,1523770),(880,196271013642290),(891,12148088997),(895,89464311009554755215458329),(904,3800421132487614603289),(920,125906430894243),(934,139104865853669),(941,15369412756),(955,12349513890),(972,125732454640982939335729184),(973,4685968447312595968073),(977,138550948053045),(986,10330573032681254363144),(996,139104865853484),(1005,139104865714220),(1009,136355348521004),(1015,106390158108042179981795401),(1041,1121526064956604518),(1052,8560181062994285052006),(1056,3383607),(1057,3383655),(1058,2941285),(1059,3416445),(1064,13208364209366475661353),(1066,3449175),(1071,106390158035981836828803097),(1076,65289410679057909309161617),(1077,125907571744937),(1083,314473646385444452011713732697),(1089,12483272757),(1093,314473646274705433077383626832),(1095,574464024742509861653361123381),(1100,125907571646628),(1103,16644325508),(1105,3023145),(1110,11363649243207575085076),(1114,196819964190787),(1116,1387138925356941332),(1119,1607853794636169308),(1122,136354811256997),(1128,102816686727318),(1129,16711753897),(1130,14056991008397147824190),(1131,136902688047273),(1133,14093884496543493054526),(1138,7010605022307299950695),(1140,1337631218984419376),(1141,16980344941),(1142,13577375657532561612880),(1149,115457101755155197662519358),(1153,10920936392636995239944),(1160,1062975417483559014),(1169,13208440776058035019846),(1185,1720444885033271358),(1197,8449581673792694198408),(1198,108203546837467420802080809),(1202,15237582624166085640230),(1203,13208440776058035019814),(1210,136350516134029),(1212,38387896287255459245973545),(1215,10920801280799883427865),(1216,84628386437713650757304337),(1221,1950150450624102408),(1225,14093884496544566927422),(1231,1121523865061089461),(1233,4685909891718796730393),(1244,10330856773201741160468),(1245,1603343596932341796),(1246,14093884496544566927454),(1247,1630311),(1249,128656552034344),(1255,12282405028),(1256,1603340847750127651),(1259,1720444883154198590),(1262,10920927381589449711621),(1274,13134644792563942072356),(1278,14093884496544365551703),(1280,38387896287285699708436560),(1287,2941239),(1295,16711024726),(1304,10920801280799883444249),(1306,13577312605487772540976),(1312,129757943210201),(1323,106389641527148872540430368),(1326,684603773108674584),(1329,2924887),(1330,111225861386506744732852297),(1332,84628386433217749590450201),(1333,1720444885033402462),(1337,195720318328899),(1339,4685981958111478079561),(1347,12618144956902229598230),(1351,9150157079841933631561),(1352,136354811158693),(1357,16644915404),(1360,837769594638090293),(1363,84628386437713650757320721),(1364,1720444884831944751),(1365,9297974253752878801020),(1368,2068969203979851894350259825983492),(1369,21103786607843360405955800021114101766),(1371,99135496273106796059893777),(1372,279807093454622676578401026073),(1376,1477229061658451975),(1378,12618144960201368461385),(1381,136351589875861),(1409,138555109621940),(1410,1135007165279805469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446505 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x42014c0d9000d 0x24602c85230646 0x92c39c88d30f95 0x1a14420807b0b4e) (w 0x151c05d84110aae 0x136c00980590022 0x8544e14095814e 0x151419b82d90456)) (q (w 0x22e42d38179097e 0x1a4442085eb00f6 0xf9c08b85570d0a 0x151c00d8411064a) (w 0x136c00980590022 0x18d204dc0a5014e 0x47c19e82d90736 0x164008838d060e))) (q (q (w 0x90433740b38036 0x30404d80b30e72 0x256009801b012a 0x1694324859b0ac9) (w 0x1ccc2d383cf14ae 0x26e02c8011014e 0x26a014c2410051 0x10cc1c680d10622)) (q (w 0x100c01486a90e72 0x44411580f907e6 0x83c176810d021e 0x58c17882470106) (w 0x6c04a814702b6 0x220c00980590022 0x9c09f82030122 0x12c1c240298036)))) (q (q (q (w 0x5cc1c5824100c6 0x2c41ec80b71106 0x9c09f82030052 0xa2c07240298036) (w 0x27d414e84450892 0x19344b38993137a 0x19ac42186930b36 0x155c07586690ce6)) (q (w 0x151c00d80e10086 0x29c26d845f00b2 0xa7a021c0110a1a 0x117c021807b141e) (w 0x45404c4043814e 0x9d410a822f00ca 0x12e0b98185070a 0x18c025821700e9))) (q (q (w 0xf64025c88303b2 0x80c01480430162 0x6c0098027027e 0xf3c155878a8053) (w 0x8142558785048a 0x136c02c80110a8e 0x23542ab4043814e 0x2ec19e8411060e)) (q (w 0x29c26d80110a8e 0x43c06c867080f7 0xcd4041820f05da 0x4bc03d815b02c6) (w 0x9ac01882e10066 0x1cbc0218aa10036 0xa401887950256 0x6c013813f0406))))) (q (q (q (q (w 0xb9c07a80068053 0xb6419e806f0636 0xce00d826b05a6 0x58c04180d90cf1) (w 0xb4c0a4803302b6 0xce00d826b044e 0x1d1401980670029 0x9c01487971056)) (q (w 0x9e00980590022 0xb0418b816706d9 0xc1c0a3836c8053 0x4421889d708aa) (w 0x8ba021c0590036 0x48c08f81490422 0x1ce2033c22700ea 0x31c02c8011150e))) (q (q (w 0xfac35d80a111a2 0x2342037c0490252 0x1ee35d859b1372 0x20e11c830b0ce6) (w 0x20c2a5803d0f95 0x10dc223844906d2 0x81400880b10866 0x183402480590252)) (q (w 0x4cc399403d86fa 0xc4c050814b0462 0x124058829b0d76 0xf44a18aa905ee) (w 0x29c26d81210a8e 0x4400d813f0162 0x17fc0948049040a 0x16420b8413077e)))) (q (q (q (w 0x1bc5318470807b 0x2a405781810bda 0x6c09f8121007a 0x12405380b109b6) (w 0x164209841706fa 0x1aa401483ec807b 0x185c03740838036 0x151201ec03d0d3a)) (q (w 0x1be1f983fb097e 0x4a403780830079 0x16400980270092 0x19cc1f5807a807b) (w 0x111c224852b017e 0x29c26d81210252 0x16409f80490162 0xa435d407b8036))) (q (q (w 0xf3c399802985ee 0x1184285807b1402 0x4c102806f007a 0x48409480110a8e) (w 0x136c00d8059027e 0x29c01380490162 0x19340078470807b 0xf4c22883cf0b36)) (q (w 0x26f4500869f0d2e 0x136c090854700f6 0x16420b801b027e 0x2c428680a708be) (w 0x143443b80110092 0x442a38013007a 0x12405884db00b2 0x1f2a007c0a7004e)))))) (q (q (q (q (q (w 0x20c2d382010866 0x19143428693077a 0x442a385570d1e 0x81405380b109b6) (w 0xf602c801300de 0x10c402186b90e65 0x1af2021c0590022 0x14cc0a985dd1582)) (q (w 0x16400d845b0472 0x9ac0bc81fe80f7 0xf3c01e87331376 0xbc021807b079a) (w 0x4c00d820500de 0x193c30a86850d26 0x191434685c10d16 0x442a385570d1e))) (q (q (w 0x29c05884db00b2 0x14b4017806c807b 0x112c4c988ed053e 0x191401e845f0a1a) (w 0x1a3c42186930b82 0x3c2ab86850d1a 0x12409480b109b6 0x151c05380270036)) (q (w 0xe1a007c0590022 0xf602c80110866 0x274423883b304e5 0x1a7c34b85eb0c9a) (w 0x441dd803d0a2e 0x10e12d80a70316 0x2a6c031807500d1 0xb2c41284a5042e)))) (q (q (q (w 0x812034c01b062e 0x141c034806d858a 0xf6008803d14d6 0x2a9c074814b00ed) (w 0x8d40de82b7018e 0x98402081f103da 0x1a4c2cd85d5007a 0x1184238864b0caa)) (q (w 0xbdc35d83170086 0x442a3825b0aaa 0x4c02c84170826 0x9c02f82030316) (w 0xf6053800f0036 0x164008806d0645 0x1f5455986088087 0x1a602c80110db2))) (q (q (w 0x41a037c8e90415 0x1ee19e807782c6 0x2740de806f04a2 0x111c1b48069058a) (w 0xc5c26d818b0866 0x4c00882f70d76 0x183401380a7001e 0x16420b841306fa)) (q (w 0x1640ea879880d3 0xda037c0a70316 0x1bc3ea82c500ee 0xc4c03881250296) (w 0x10c03489431552 0x151c14d83bf0bfe 0xc5c29184170826 0x4401e82f70d76))))) (q (q (q (q (w 0x80c007801300b2 0xde013801b00be 0x29ac327844707a1 0x4401b850b1376) (w 0x17c101818b00b2 0x136c007801b004e 0x5b201bc0a7007a 0x1a5c2f585d5034a)) (q (w 0x62c01e80370d3e 0x6c053805f0406 0x105c00780270026 0x1b43e5403780b2) (w 0xdc1fd83f71002 0xde01380590026 0x8441768113045d 0x20941c2817300c6))) (q (q (w 0x76c098403d80ea 0xf42be809d0056 0x6c18b82cb00ea 0xac10b80788057) (w 0xba015c6bb0036 0x2ac401d81ed01c6 0x16244e885110002 0x19ac34b864f034a)) (q (w 0x2a4057868b0b9a 0x63c2ab806b0c8a 0xbdc01584db0aea 0x6c02f82030316) (w 0x29c013829b0026 0x3c02c80110a8e 0xb2c01e402b806e 0x209410b802f862e)))) (q (q (q (w 0x1d419e40378036 0xdc2be82c500f2 0xbdc35d81cf062e 0x9c02f82030822) (w 0xbdc0cb403b8036 0x80c01d84db04fa 0x9c14d801b00be 0x3c01580110a8e)) (q (w 0xb14472403b814e 0xda017c317005e 0x6c01780790afa 0x9f2017c6bb03ca) (w 0xbdc01784db117e 0xac02f803b0406 0x440538547001e 0x222007c0270036))) (q (q (w 0xcc00a827b0452 0xae0538011058a 0xdfa017c31700cd 0x174c22085c508d6) (w 0xce05380110b96 0x2ac431082870d2d 0x7b412a825d0a4a 0x2a4057803312fe)) (q (w 0xf3c4018119062a 0x1b43eb83fb0082 0x4402c86dd0536 0x9ec11480a70316) (w 0xac3a2802f002a 0x135420e854f0862 0x89406d84d30752 0x484009801100b2))))))) (q (q (q (q (q (q (w 0x9c007805f1056 0xae20880a70036 0xb1446b801d09e5 0x1ea019c01100b2) (w 0xde41582c5062e 0x423186e113a1 0x1640538315072e 0x200c08c80a9015e)) (q (w 0xdc00a855104f6 0xfc55c825104aa 0xa6c03687d70082 0x4c00880590dba) (w 0xac01987450316 0x17c4158121044a 0x29c00d8027001e 0x23b422782688003))) (q (q (w 0xdec325864f0cda 0xcc3a2818b0002 0x1b7402c80110056 0x17c4158121044a) (w 0x29c00d8027001e 0xbc16583e48003 0x14940e0402b862e 0x10cc3f7888b0c92)) (q (w 0x1641e78011014e 0xac00a85511006 0x1041fd801109a6 0x48400080330e8a) (w 0x9c415801b00be 0x16400782250026 0x19244c582ae805f 0x200c07d87ef060e)))) (q (q (q (w 0x542a880590022 0xbc55c8251006e 0xb1403687d70082 0x1d140c5801100b2) (w 0x4c11280010066 0x3c02f882b0242 0xde053801b004e 0x1644458ab3037d)) (q (w 0x4428680a708be 0x9fc0ac84728077 0x178c32581eb13ba 0xec13485290b96) (w 0x117c0c580590022 0xee05384d509ba 0x154401d83f71005 0x134c017802b002a))) (q (q (w 0x1d1400880590dba 0x4c11280010066 0x3c02f882b0242 0x601b801b004e) (w 0x23b404683f704d1 0x192c327866d14ca 0x62c01b800106f6 0x17c09080330e8a)) (q (w 0x3c36e882b044a 0x6c00880a7004e 0x6029801300b2 0x4dc1fd804106c1) (w 0x151c0cd400f911e 0x1641a183410f86 0x1e0c13c86f10022 0x4e00d83c50242))))) (q (q (q (q (w 0x1b43d983fb06ed 0xd0c19f834100b2 0x9e05380190de2 0x9c491884514e5) (w 0x15dc3e1801309b6 0xd043e081e10032 0x600880a70002 0x1b64009c0ab1001)) (q (w 0xf1403f80590002 0x9e008801b017a 0xba40d082151535 0x268c1c686bb060e) (w 0x164013882b1002 0xf143ca80bd0022 0x1fbc37c40278036 0xbe18080008057))) (q (q (w 0x2b440083f704e1 0x80c02c8001029e 0x7a019c011004e 0x2a6c10a80550c72) (w 0xcc38183570f92 0x20ac13582410342 0x80c01780010e86 0x16d200fc01b004e)) (q (w 0x1644018a690496 0x1c1401bc0110002 0xbc00f80190aee 0x411f80270406) (w 0x22b200fc0270406 0x16405380ad01fe 0x9c101801f0002 0xd1c4ba822e8077)))) (q (q (q (w 0x4f42ca8559042a 0xcdc198831906ae 0x13201ec4050036 0xf4202803f86ae) (w 0x574434841e8087 0x10c03e82110566 0xf600d8405007a 0x68420882bf0ab5)) (q (w 0x6c3ed40438036 0xc4426e8626809b 0x15a404b852b0a62 0x15644dd81dd0a0e) (w 0x13432685c10b2a 0x10c3f7863f0c86 0x29c36c818b0d26 0x20ac00b83cf0866))) (q (q (w 0x16400d8011005e 0x178c31e81088087 0xfd4021800100b2 0x2004219803d0faa) (w 0xbc41580590316 0x29c00880270406 0x8fc01d8703003e 0xee01382030002)) (q (w 0x22b42f1824b1005 0x1640538705015a 0x15dc00880190002 0x80c017801f0076) (w 0x15dc582401f804e 0x80c00f87950002 0xc04415401f804e 0x9c10180010077)))))) (q (q (q (q (q (w 0x91c18c803e807b 0xe202801b0006 0xc35d85510319 0x1d0c13c80a708be) (w 0x5c28680270406 0x44040801f007a 0x5c0c980330e06 0x7c0088059007a)) (q (w 0x11cc1ba85e48007 0x193432283cf1206 0x196432f800d0baa 0x42c28680ad0cc2) (w 0xc0441580170206 0x16436c80030316 0x9c10180110002 0xe053801f08be))) (q (q (w 0x360008301006d 0x4006830100b5 0x9c10180030aee 0x2c142bb87948007) (w 0x401382030006 0x13cc01781d68007 0x12400d805f0406 0x1d1446b801c801b)) (q (w 0xc0405880590022 0x124094800d0aee 0x6c02f82030002 0x6c18b82a2801b) (w 0x80c11f8000803f 0x9e001801b00be 0x4180882b003e 0xc00d805f0406)))) (q (q (q (w 0x8940e687d6803f 0x402c83010dba 0xc02f8203001a 0xce053801b0022) (w 0x106c035863f0055 0x7dc379805b09b6 0x62c00080590066 0x6c02f8203001a)) (q (w 0x7c0368019014e 0x7c2bb80110006 0x79407680268003 0x7c1628001001a) (w 0xbc3e140018006 0x1f0400d83c50242 0x43e085770002 0xe061875b0003))) (q (q (w 0xc0c07780f10001 0xc0c077400d8006 0x2b2c0ce838e8023 0xc00883030002) (w 0x6e20582488023 0x122a008c0110405 0x20aa00fc0010186 0xbd400040118022)) (q (w 0xae0d38000804f 0x2017c3530001 0x120400040338966 0xf623e8000806f) (w 0x201fc47b0001 0xa0c000404386ba 0x14e0d88000809b 0x202ac1a90001))))) (q (q (q (q (w 0x1d34000405988fe 0x18e398800080b7 0x2033c30d0001 0x256c000406986b2) (w 0x1b6462800080d7 0x202bc0570001 0xd54000406f90d6 0x1d6520800080e3)) (q (w 0x201ac0350001 0x208c0004077893a 0x1ee30e800080f3 0x203ec9110001) (w 0x2264000408187b6 0x2261a880008107 0x2046c3790001 0x2a4400040918bf6))) (q (q (w 0x26605c8000812b 0x204dc1ad0001 0x5fc000409d8322 0x17602e80008143) (w 0x2053c39d0001 0x1f8c00040b381ba 0x2de1a78000816b 0x205cc3050001)) (q (w 0x6bc00040bb8346 0x1ce0398000817f 0x2022c0450001 0x6d4000408f811e) (w 0x31e0a280008183 0x2069c1050001 0xac14940018272 0x35610983a08057)))) (q (q (q (w 0x98c02286f701a5 0x34e03b82d1048a 0x1dc0698081133d 0x4600881210103) (w 0x166038806900b1 0x227a034c043000d 0x220a069c0b5014e 0x34c05a80110182)) (q (w 0x29c060889e81a7 0xbfc069882a8183 0x8aa008c82b0022 0x154c00840938126) (w 0x15602a800681a7 0x8f401b83e10705 0x53c05680cc81b3 0x10400b8411064e))) (q (q (w 0x1d0c3ea82030706 0x364011870302e2 0x34c11e80b7011a 0x33602d808c816f) (w 0x47203ec05b00f9 0x60c12c840d11d6 0x80c412874306e2 0x36404a807c81b3)) (q (w 0x15e405b80d3019a 0x53c099407d8022 0xa6405280c30656 0x15e441288010866) (w 0x3343ea804107f6 0x78c400409580fe 0x4744bf88eb0ba6 0x3343ea809502f2)))))))) (q (q (q (q (q (q (q (w 0x2dc03e807f04b2 0x15e441287030f2a 0x16c210407d8022 0x34c15e801100fa) (w 0x76c05080d480fb 0x104406b406780ce 0x8f41c181710396 0x80c41280050aa6)) (q (w 0x33404785790faa 0xa6c00882b503e6 0x19c003407d80fa 0xe82033c05d014e) (w 0x914022404d809a 0x11603b80bb05b2 0xd602180bf0069 0x1dc1cd85351071))) (q (q (w 0x3a01ac035008a 0x8943eb87450612 0x1dc24681430f2e 0x15440408121008a) (w 0x1f406380350d76 0x9403d8006801f 0x1e406f8079013a 0xd603e8077011a)) (q (w 0xb6412282a90a89 0x2ae4030404380ee 0x8943a2818304b2 0x10c269848d0242) (w 0x3c01a82ff0102 0x98c03e80810242 0x132c03a400f80fa 0x9142a284910012)))) (q (q (q (w 0x19da004c077058a 0x94004800f0142 0xbfc03e809d00f2 0x2400787050242) (w 0x172012c07d0102 0x3c382802505fe 0x1f404081210012 0x242bb807c8013)) (q (w 0x3e05d80588013 0x6000804d014d 0x96008823d0181 0x154418480fb1001) (w 0x20943ea80250d76 0xe0c21084110f2a 0x8f4046857904ca 0x42012c0670022))) (q (q (w 0x22008c0250746 0x2400c80110166 0x56c12380c48013 0x14c33c401182c6) (w 0xb3c0318aab0522 0xd603689ce804b 0x10e04880550105 0x617f8001000d)) (q (w 0x80c00082ff00e5 0x5d40dd40019056 0xc00040458012 0x14e0ef8008809b) (w 0x1a02ac2d90235 0x15c0358091009e 0x134003c9bf0806 0x13602680190012))))) (q (q (q (q (w 0x227a027c06f0001 0xa5c181835f0632 0x1b643e080ab058e 0x1e54181805e80af) (w 0x2004381874300ae 0x20ac0278001009a 0x407b804c8003 0x1c00440019056)) (q (w 0x600080190002 0x2a6a003c30300e5 0xac4026404f8136 0x13400383b680af) (w 0x1e00083fd00ae 0x1c0058303009d 0x402b802f009a 0x6000848d1056))) (q (q (w 0x54411b85b514d1 0x1e543a181c7000a 0x209440087030406 0x2404480430002) (w 0x2e02d81ca800f 0x33c0a68551049d 0x166c47d89fd038a 0x192434981510b3a)) (q (w 0xfdc219850d0c7a 0xbf41c140438012 0x2b4021885f0822 0x80c024800b029e) (w 0x209436c88010e06 0x404480070536 0x32a003c00104ca 0xc44187860507ee)))) (q (q (q (w 0x5441c685b50b96 0x1f0436c81c71002 0x1fc12c8553057a 0x53c1e08579104a) (w 0x2e00480010006 0x1c0c00580350f29 0x123c0004007800e 0x140134007800e)) (q (w 0x4017805b006e 0x1e00383810406 0x600385770001 0x5dc008810f06cd) (w 0xec10140078176 0x12c54788248017 0x20ac10187d505fe 0x2b12008c0090002))) (q (q (w 0x2c008402f8c52 0x240008193002e 0x46050803c8017 0x8ec0088069007d) (w 0x79413b88270982 0x2c00081990692 0x2c13b40118012 0xde0058198802f)) (q (w 0x4401b8017013d 0x5e00582648023 0x186411540118022 0x724028806503fa) (w 0x2ec16b816105e6 0x8ca01bc00904d6 0xc6413580bb0666 0xf614280448077)))))) (q (q (q (q (q (w 0xfe0b082c30145 0x2c14b80b50075 0x1d0a01dc13b1606 0x1e54180803b0486) (w 0x80c00087d50e06 0x220a01dc0091056 0xec02481e5007a 0x994101800b1056)) (q (w 0xbfc01b403b8016 0x1c201bc82b0e86 0x5841378385004e 0x148c01b81e50982) (w 0x20ac17f80090002 0xa1417f803e804f 0x20ac180882b004e 0xec00882030016))) (q (q (w 0x87c096400b802e 0x2c101830105fe 0x4418081648023 0x2c0b882030016) (w 0x1ccc00380548017 0x5434f85f703a2 0x3444d189fd060e 0x437987cb071a)) (q (w 0x24286800b0242 0x6dc04b86068023 0x2428688430d26 0x3e019800e802f) (w 0x214404b821b0115 0x17344218693108e 0x3c02386ff0b96 0x131405780a90516)))) (q (q (q (w 0x1b142a3850d0afa 0x48453b8001003a 0x3e00482370016 0x81c30c8093048d) (w 0x2ec00380b9067a 0x2401982d904d6 0x2acc0c485d0800f 0x5e0048965002e)) (q (w 0x138434685c114c9 0x9e00485470436 0x210c00b846510a1 0x240e3850d04f2) (w 0x26040be86fe802f 0x9c00b85b50b96 0x25e40e983110192 0x3c0038047073e))) (q (q (w 0x1edc36283fb0f46 0x151c0088a770df2 0x131413c8237003a 0x2c2be80870242) (w 0x72003c0090002 0x1c180800f8aee 0x2c2be80870242 0x3a003c0090002)) (q (w 0x15f4043812105fe 0x2400380010016 0x3e0178008800f 0x236c3da82f7049d) (w 0x2adc01c88550d32 0x145400785b50c22 0xa6c112879b0a8e 0x2c4020857d0daa))))) (q (q (q (q (w 0x241b1843307f6 0x15f438087d30ffe 0x400580070242 0x2c0148120801f) (w 0xfac07680148023 0x3c00e83010022 0x400382c50aee 0x1e004800b0242)) (q (w 0x3e0058577001d 0x3c17f80050039 0x2c0908001000e 0x16005848d0012) (w 0x1e004801d0449 0x98c00580190009 0x2e07e80058016 0x1f5413081df0789))) (q (q (w 0x140008020801f 0x77c1e287d48023 0x1400786f2802b 0x1e1400886bd0f66) (w 0x141c080090002 0x5040158004801f 0xe040024011800a 0x661f78800802f)) (q (w 0xfbc00282d11001 0x7a00ec009038e 0x7dc1f7801d143e 0x3c0088031038e) (w 0x1be200ec009000a 0x22d44ae802d00a6 0x8743348843051e 0x742868a770016)))) (q (q (q (w 0x240078011000a 0x96c00980308017 0x141e280bd03c2 0x2c181800b0022) (w 0x2f40a7801a8027 0x106c008800f000a 0x2c18180130016 0x12005c0050702)) (q (w 0x15f404340038006 0x1c4440080090002 0x4130803103ee 0x3e00b80090022) (w 0x1ecc35e80150de5 0x4e00480050002 0x17541c88a310e05 0x138c12c852d0ce6))) (q (q (w 0x4c0e3850d000a 0x6405e40158012 0x71c0028015078a 0x24008800f0026) (w 0x257437f8a5c802b 0x19a433988430baa 0x8c27182590a5a 0x14009801502f2)) (q (w 0x24008800f0a1a 0x1e540f4828e801f 0x2ca007c005001e 0x14005800f091a) (w 0x8942bc80868017 0x3e004800b0002 0x1401285790131 0x212007c00b001e))))))) (q (q (q (w 0x228c51a40138002 0x56020825903de 0x71c4158705078a 0x541e040198012) (w 0x140e3850d0e06 0x18c3bb40158012 0x4c00c801505a2 0x4e004850d000a)) (q (w 0x123c00480010761 0x2c00881e50026 0x5c0058187001e 0x1e2bb80068017) (w 0x2f4004800105a9 0xc0c0088005078a 0xe00582bd0006 0xf141c4800b04c9))) (q (q (w 0x140018795051e 0x2600680048007 0xe00280350005 0x240018001000d) (w 0x400482bc8003 0x9033e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h30 h52 h58 h59 h64 h73 h96 h105 h107 h109 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u60 := (R (R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4144 u60 60) u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u106 Z2262 106),Z3613⟩,⟨(R u71 Z330 71),(R u57 Z1248 57),(R (R Z2592 u113 113) u122 122),Z3866⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u30 Z1519 30),Z2801,Z3956⟩,⟨Z873,Z1850,(R u128 (R u96 Z3310 96) 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u106 Z2367 106),Z3665⟩,⟨Z386,(R (R Z1364 u28 28) u59 59),Z2677,Z3895⟩,⟨(R Z703 u94 94),(R u96 Z1585 96),Z2856,Z3975⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3353,Z4055⟩⟩,⟨⟨Z161,(R u71 Z1163 71),(R (R Z2434 u107 107) u109 109),Z3760⟩,⟨(R u106 Z484 106),(R u96 Z1425 96),Z2698,Z3918⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u128 Z3095 128),Z3995⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),Z3467,(R Z4097 u60 60)⟩⟩,⟨⟨Z284,(R Z1206 u32 32),(R u57 Z2493 57),Z3792⟩,⟨Z557,Z1447,Z2767,Z3937⟩,⟨(R u96 Z796 96),Z1765,Z3231,Z4015⟩,⟨Z966,(R u106 (R u105 Z2148 105) 106),Z3550,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4148,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1023,Z2269,Z3635⟩,⟨(R u7 Z340 7),Z1288,(R (R Z2616 u52 52) u59 59),Z3875⟩,⟨(R u30 Z664 30),Z1566,Z2807,Z3960⟩,⟨Z878,Z1866,Z3319,Z4040⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4164,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,(R u106 Z2374 106),Z3716⟩,⟨Z443,Z1373,Z2681,Z3899⟩,⟨(R u7 Z713 7),Z1590,Z2875,Z3979⟩,⟨Z906,(R u37 Z1913 37),Z3385,Z4060⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2439,Z3764⟩,⟨Z496,Z1429,Z2722,Z3925⟩,⟨Z762,Z1728,(R u57 Z3111 57),Z3999⟩,⟨Z932,Z2011,Z3501,Z4104⟩⟩,⟨⟨Z293,(R u96 Z1213 96),Z2541,Z3826⟩,⟨(R Z571 u28 28),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2780,Z3941⟩,⟨Z811,Z1791,(R (R Z3236 u59 59) u64 64),Z4020⟩,⟨Z973,(R (R u106 Z2169 106) u122 122),Z3569,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1054,Z2329,Z3652⟩,⟨Z360,(R (R Z1335 u89 89) u94 94),(R (R Z2641 u113 113) u123 123),Z3879⟩,⟨Z682,Z1572,Z2815,Z3964⟩,⟨Z884,Z1870,Z3327,Z4045⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1127 u94 94),Z2385,Z3722⟩,⟨(R Z462 u42 42),(R (R Z1390 u89 89) u123 123),Z2687,Z3903⟩,⟨(R u7 Z722 7),(R u128 (R u96 Z1639 96) 128),(R (R Z2884 u52 52) u64 64),Z3983⟩,⟨Z910,(R u101 Z1939 101),Z3397,Z4064⟩⟩,⟨⟨Z184,Z1182,Z2450,Z3780⟩,⟨Z503,(R u96 Z1433 96),(R (R Z2748 u113 113) u125 125),Z3929⟩,⟨Z773,Z1750,(R u57 Z3118 57),Z4005⟩,⟨Z945,Z2029,Z3512,Z4109⟩⟩,⟨⟨(R u7 Z311 7),(R u96 Z1223 96),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z593,(R (R Z1499 u89 89) u125 125),Z2788,Z3946⟩,⟨(R u65 Z840 65),Z1819,(R u128 (R u96 Z3297 96) 128),(R Z4026 u107 107)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2195 u59 59),Z3575,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4156,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1064,Z2344,Z3658⟩,⟨(R u71 Z366 71),(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2645 u123 123),Z3883⟩,⟨(R Z699 u94 94),(R u96 Z1581 96),Z2833,Z3970⟩,⟨Z895,(R u37 (R Z1888 u5 5) 37),Z3335,Z4049⟩⟩,⟨⟨Z155,(R u7 Z1139 7),Z2394,Z3754⟩,⟨Z480,(R u96 Z1421 96),Z2691,Z3907⟩,⟨(R u71 Z736 71),(R u128 (R u96 Z1651 96) 128),(R u57 Z2923 57),(R Z3991 u107 107)⟩,⟨Z914,(R u37 (R u7 Z1962 7) 37),Z3434,Z4089⟩⟩,⟨⟨Z189,Z1195,(R Z2460 u64 64),Z3786⟩,⟨(R (R Z545 u73 73) u107 107),(R u96 Z1438 96),Z2760,(R Z3933 u60 60)⟩,⟨Z785,(R u106 Z1755 106),(R u128 Z3198 128),Z4011⟩,⟨Z952,Z2061,Z3524,(R Z4116 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1239 57),Z2580,Z3837⟩,⟨Z597,(R u30 Z1509 30),Z2797,(R Z3952 u107 107)⟩,⟨Z864,Z1840,(R u128 (R u96 Z3305 96) 128),Z4030⟩,⟨Z1001,Z2232,Z3596,(R Z4140 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4145 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u106 Z2263 106),Z3620⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1250 57),Z2594,Z3868⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u30 Z1520 30),Z2802,(R Z3957 u60 60)⟩,⟨Z875,Z1852,(R u128 Z3311 128),Z4036⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4161,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 Z1078 30),(R u106 Z2368 106),Z3666⟩,⟨(R u1 Z389 1),(R (R Z1365 u28 28) u59 59),Z2678,Z3896⟩,⟨(R Z704 u94 94),(R u96 Z1586 96),Z2859,Z3976⟩,⟨Z903,(R u37 Z1906 37),Z3380,(R Z4057 u107 107)⟩⟩,⟨⟨Z163,(R u71 Z1167 71),Z2435,Z3761⟩,⟨(R u106 Z485 106),(R u96 Z1426 96),Z2699,Z3920⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1678 1) 37),(R u128 Z3096 128),(R Z3996 u60 60)⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),Z3469,Z4099⟩⟩,⟨⟨Z285,Z1209,(R u57 Z2497 57),Z3801⟩,⟨Z561,(R u30 Z1450 30),Z2768,Z3938⟩,⟨(R u96 Z798 96),Z1773,(R (R Z3232 u59 59) u64 64),Z4016⟩,⟨Z969,(R u106 (R u105 Z2150 105) 106),Z3563,Z4121⟩⟩⟩,⟨⟨⟨⟨Z35,Z4149,Z35,Z35⟩,(R Z1044 u5 5),(R Z2274 u107 107),Z3644⟩,⟨(R u7 Z341 7),(R u30 Z1305 30),(R (R Z2618 u52 52) u59 59),Z3876⟩,⟨(R u30 Z671 30),Z1568,Z2808,Z3961⟩,⟨Z879,Z1867,Z3321,(R Z4042 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4165 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1123 u94 94),Z2375,Z3718⟩,⟨Z451,Z1384,Z2682,Z3900⟩,⟨(R u7 Z714 7),Z1592,(R (R Z2880 u52 52) u64 64),Z3980⟩,⟨Z907,(R u101 Z1934 101),Z3386,Z4061⟩⟩,⟨⟨Z181,(R u71 Z1174 71),Z2440,Z3775⟩,⟨Z497,Z1430,(R u101 Z2729 101),Z3926⟩,⟨Z765,(R Z1734 u42 42),(R u57 Z3112 57),Z4000⟩,⟨Z935,Z2022,Z3508,(R Z4106 u107 107)⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1219 96),Z2547,Z3827⟩,⟨(R Z572 u28 28),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2783,Z3942⟩,⟨(R u1 Z814 1),(R (R Z1813 u97 97) u107 107),(R u128 Z3246 128),Z4022⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2191 u41 41) u59 59),Z3570,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4153,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1056,Z2332,Z3653⟩,⟨(R u71 Z361 71),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2642 u113 113) u123 123),Z3880⟩,⟨Z683,(R Z1574 u32 32),Z2817,Z3966⟩,⟨Z891,(R u37 Z1873 37),Z3328,Z4046⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1128 u94 94),Z2388,Z3724⟩,⟨Z477,(R (R Z1391 u89 89) u123 123),Z2688,Z3904⟩,⟨(R u7 Z723 7),(R u128 (R u96 Z1641 96) 128),(R (R Z2885 u52 52) u64 64),Z3987⟩,⟨Z911,(R u101 Z1940 101),Z3412,Z4079⟩⟩,⟨⟨Z185,Z1186,(R Z2456 u64 64),Z3782⟩,⟨Z512,Z1435,Z2753,Z3930⟩,⟨Z776,(R u106 Z1752 106),Z3158,Z4007⟩,⟨Z947,Z2031,Z3514,Z4110⟩⟩,⟨⟨(R u7 Z315 7),Z1224,(R (R Z2565 u52 52) u58 58),Z3832⟩,⟨Z594,(R u30 Z1505 30),Z2791,Z3948⟩,⟨(R u65 Z843 65),Z1822,(R u128 (R u96 Z3299 96) 128),Z4027⟩,⟨Z997,Z2223,Z3577,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,Z2345,Z3660⟩,⟨(R u71 Z367 71),Z1341,(R (R Z2646 u113 113) u123 123),Z3884⟩,⟨Z700,(R u96 Z1582 96),Z2839,(R Z3972 u107 107)⟩,⟨Z897,(R u101 Z1889 101),Z3339,Z4051⟩⟩,⟨⟨Z158,(R u7 Z1146 7),Z2401,Z3756⟩,⟨(R u106 Z481 106),Z1422,Z2693,Z3908⟩,⟨(R u71 Z739 71),(R u128 (R u96 Z1652 96) 128),(R u57 Z2925 57),Z3992⟩,⟨Z916,(R u37 (R u7 Z1971 7) 37),Z3436,Z4091⟩⟩,⟨⟨Z190,Z1198,(R Z2461 u64 64),Z3787⟩,⟨Z546,(R u96 Z1439 96),Z2764,(R Z3934 u60 60)⟩,⟨(R u96 Z787 96),(R u106 Z1756 106),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4012⟩,⟨Z958,(R u106 (R u105 Z2144 105) 106),Z3534,(R Z4117 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1242 57),(R (R Z2588 u113 113) u122 122),Z3840⟩,⟨Z598,(R u30 Z1510 30),Z2798,Z3953⟩,⟨Z865,(R Z1842 u52 52),(R u128 (R u96 Z3306 96) 128),(R Z4031 u60 60)⟩,⟨Z1002,Z2241,Z3598,(R Z4141 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,(R u106 Z2264 106),Z3632⟩,⟨Z334,(R u57 Z1251 57),Z2606,Z3873⟩,⟨Z652,(R (R u30 Z1524 30) u32 32),Z2805,Z3958⟩,⟨Z876,Z1860,Z3317,Z4038⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4162 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1099,(R u106 Z2372 106),Z3668⟩,⟨Z440,(R (R Z1366 u28 28) u59 59),Z2679,Z3897⟩,⟨Z705,(R u96 Z1588 96),Z2863,(R Z3977 u60 60)⟩,⟨Z904,(R u37 Z1911 37),Z3382,Z4058⟩⟩,⟨⟨Z164,(R u71 Z1169 71),Z2436,Z3762⟩,⟨(R u106 Z486 106),(R u96 Z1427 96),Z2700,(R Z3923 u107 107)⟩,⟨(R u71 Z749 71),Z1712,(R (R Z3102 u122 122) u123 123),Z3997⟩,⟨Z924,(R u101 (R u71 Z1999 71) 101),Z3477,Z4101⟩⟩,⟨⟨Z287,(R u96 Z1210 96),(R u57 Z2499 57),Z3820⟩,⟨(R Z569 u28 28),Z1473,Z2769,Z3939⟩,⟨(R u96 Z800 96),Z1787,(R (R Z3233 u59 59) u64 64),Z4017⟩,⟨Z970,(R u106 (R u105 Z2152 105) 106),Z3564,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4150 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1047 u5 5),(R u37 Z2278 37),Z3645⟩,⟨(R u7 Z343 7),(R (R Z1312 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3877⟩,⟨Z679,Z1569,Z2811,Z3962⟩,⟨Z880,Z1868,Z3322,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4166 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1124 u94 94),Z2382,Z3719⟩,⟨Z452,(R Z1388 u89 89),Z2683,Z3901⟩,⟨(R u7 Z716 7),Z1594,(R (R Z2881 u52 52) u64 64),Z3981⟩,⟨Z908,(R u101 Z1937 101),Z3388,(R Z4062 u60 60)⟩⟩,⟨⟨Z182,(R u71 Z1175 71),Z2444,Z3776⟩,⟨Z499,(R u96 Z1431 96),(R u101 Z2736 101),Z3927⟩,⟨Z769,(R Z1737 u42 42),(R u57 Z3116 57),Z4001⟩,⟨Z943,Z2025,Z3509,Z4107⟩⟩,⟨⟨(R Z296 u69 69),Z1220,Z2560,Z3828⟩,⟨Z579,(R (R Z1497 u94 94) u125 125),Z2784,Z3943⟩,⟨(R u1 Z827 1),(R (R Z1817 u97 97) u107 107),(R (R Z3263 u123 123) u125 125),Z4023⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2193 u41 41) u59 59),Z3572,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1058,Z2333,Z3654⟩,⟨(R u71 Z363 71),(R (R (R Z1337 u89 89) u94 94) u122 122),(R Z2643 u113 113),Z3881⟩,⟨Z687,(R Z1577 u32 32),Z2824,Z3968⟩,⟨Z892,(R u37 Z1879 37),Z3331,(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1135 7),Z2389,Z3735⟩,⟨Z478,(R Z1392 u123 123),Z2689,Z3905⟩,⟨(R u7 Z725 7),(R u128 (R u96 Z1642 96) 128),(R u128 Z2887 128),Z3988⟩,⟨Z912,(R u101 Z1941 101),Z3432,Z4082⟩⟩,⟨⟨Z187,Z1189,(R Z2458 u64 64),Z3783⟩,⟨Z525,Z1436,Z2754,Z3931⟩,⟨(R Z779 u32 32),(R u106 Z1753 106),(R u30 Z3178 30),(R Z4009 u107 107)⟩,⟨Z948,Z2055,Z3515,(R Z4111 u60 60)⟩⟩,⟨⟨(R u7 Z316 7),(R u96 Z1225 96),(R Z2566 u58 58),Z3833⟩,⟨Z595,(R u30 Z1506 30),Z2795,Z3949⟩,⟨(R u65 Z849 65),Z1833,(R u128 (R u96 Z3300 96) 128),Z4028⟩,⟨Z999,Z2228,Z3578,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R Z2354 u42 42),Z3661⟩,⟨(R u71 Z368 71),Z1358,Z2675,Z3885⟩,⟨(R Z701 u94 94),(R u96 Z1583 96),Z2843,Z3973⟩,⟨Z899,(R u101 Z1892 101),Z3341,Z4053⟩⟩,⟨⟨Z159,(R u7 Z1148 7),Z2404,Z3758⟩,⟨(R u106 Z482 106),Z1423,Z2694,Z3915⟩,⟨(R u71 Z742 71),(R u96 (R Z1653 u94 94) 96),(R u57 Z2927 57),Z3993⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z3437,Z4093⟩⟩,⟨⟨Z191,Z1201,Z2483,Z3789⟩,⟨Z548,Z1440,Z2765,Z3935⟩,⟨(R u96 Z790 96),(R u106 Z1758 106),Z3211,Z4013⟩,⟨Z961,(R u106 (R u105 Z2145 105) 106),Z3545,Z4118⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1244 57),(R (R Z2589 u113 113) u122 122),Z3854⟩,⟨Z599,(R u30 Z1517 30),Z2799,Z3954⟩,⟨Z866,(R Z1843 u52 52),(R u128 (R u96 Z3308 96) 128),Z4032⟩,⟨Z1017,(R u106 Z2260 106),Z3608,(R Z4142 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u106 Z2265 106),Z3633⟩,⟨(R u7 Z339 7),(R u57 Z1253 57),(R (R Z2615 u52 52) u59 59),Z3874⟩,⟨(R u30 Z655 30),Z1553,Z2806,Z3959⟩,⟨Z877,Z1865,Z3318,Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4163,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R u106 Z2373 106),Z3670⟩,⟨Z441,(R Z1367 u59 59),Z2680,Z3898⟩,⟨(R u7 Z710 7),(R u96 Z1589 96),Z2869,Z3978⟩,⟨Z905,(R u37 Z1912 37),Z3384,Z4059⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2437,Z3763⟩,⟨Z493,Z1428,(R u37 Z2712 37),(R Z3924 u107 107)⟩,⟨Z758,Z1724,(R u57 Z3106 57),Z3998⟩,⟨Z926,(R u101 (R u71 Z2000 71) 101),Z3500,Z4103⟩⟩,⟨⟨Z290,Z1212,(R u57 Z2503 57),Z3823⟩,⟨(R Z570 u28 28),Z1487,Z2771,Z3940⟩,⟨(R u96 Z801 96),Z1788,(R (R Z3234 u59 59) u64 64),Z4018⟩,⟨Z971,(R u106 Z2156 106),Z3568,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1051,(R Z2299 u41 41),Z3651⟩,⟨(R u7 Z344 7),Z1328,(R Z2620 u59 59),Z3878⟩,⟨Z680,Z1571,Z2813,Z3963⟩,⟨Z882,Z1869,Z3324,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4167,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1126 u94 94),Z2383,Z3721⟩,⟨Z454,(R (R Z1389 u89 89) u123 123),Z2685,Z3902⟩,⟨(R u7 Z720 7),Z1595,(R Z2883 u64 64),Z3982⟩,⟨Z909,(R u101 Z1938 101),Z3390,Z4063⟩⟩,⟨⟨Z183,Z1177,Z2446,Z3778⟩,⟨Z500,(R u96 Z1432 96),(R u101 Z2742 101),Z3928⟩,⟨Z771,(R u106 Z1749 106),(R u57 Z3117 57),Z4003⟩,⟨Z944,Z2028,Z3510,Z4108⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1222 96),(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨Z581,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2786,Z3944⟩,⟨Z833,Z1818,(R u128 (R u96 Z3294 96) 128),Z4024⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2194 u41 41) u59 59),Z3574,(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4155 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1060,Z2343,Z3656⟩,⟨(R u71 Z365 71),(R (R Z1338 u89 89) u122 122),(R (R Z2644 u113 113) u123 123),Z3882⟩,⟨Z696,(R u96 Z1580 96),Z2829,Z3969⟩,⟨Z894,(R u37 Z1880 37),Z3333,Z4048⟩⟩,⟨⟨Z141,(R u7 Z1137 7),Z2392,Z3742⟩,⟨(R u106 Z479 106),(R (R Z1393 u89 89) u123 123),Z2690,Z3906⟩,⟨Z728,(R u128 (R u96 Z1650 96) 128),(R u128 Z2896 128),Z3989⟩,⟨Z913,Z1958,Z3433,(R Z4087 u107 107)⟩⟩,⟨⟨Z188,Z1194,(R Z2459 u64 64),Z3784⟩,⟨(R (R Z541 u73 73) u107 107),(R u96 Z1437 96),Z2757,Z3932⟩,⟨(R Z782 u32 32),Z1754,(R (R Z3179 u58 58) u64 64),Z4010⟩,⟨Z950,Z2058,Z3519,Z4112⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1226 96),(R (R Z2567 u52 52) u58 58),Z3835⟩,⟨Z596,(R u30 Z1507 30),Z2796,Z3950⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1839 u52 52),(R u128 (R u96 Z3303 96) 128),Z4029⟩,⟨Z1000,Z2230,Z3579,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4159 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),(R u106 Z2366 106),Z3663⟩,⟨(R u71 Z370 71),(R (R Z1363 u28 28) u59 59),Z2676,Z3886⟩,⟨(R Z702 u94 94),(R u96 Z1584 96),Z2855,Z3974⟩,⟨Z901,(R u101 Z1896 101),Z3352,Z4054⟩⟩,⟨⟨Z160,(R u7 Z1149 7),(R (R Z2430 u107 107) u109 109),Z3759⟩,⟨Z483,Z1424,Z2696,Z3916⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3994⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),Z3439,Z4095⟩⟩,⟨⟨(R Z269 u5 5),(R Z1203 u32 32),(R u57 Z2490 57),Z3791⟩,⟨Z551,Z1444,Z2766,Z3936⟩,⟨Z795,(R Z1761 u97 97),Z3226,(R Z4014 u60 60)⟩,⟨Z964,(R u106 (R u105 Z2147 105) 106),Z3546,Z4119⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1245 57),(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z628,(R u30 Z1518 30),Z2800,Z3955⟩,⟨Z868,(R Z1844 u52 52),(R u128 (R u96 Z3309 96) 128),Z4033⟩,⟨Z1018,(R u106 Z2261 106),Z3610,(R Z4143 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
