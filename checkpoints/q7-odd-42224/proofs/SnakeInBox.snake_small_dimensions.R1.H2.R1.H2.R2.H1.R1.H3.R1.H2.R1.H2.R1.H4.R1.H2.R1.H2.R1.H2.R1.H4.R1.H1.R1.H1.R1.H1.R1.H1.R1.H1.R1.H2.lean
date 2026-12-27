import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1450111 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 68723570810909) (lf 16980484269) (lf 17314234372)) (node (lf 10671562903) (lf 55531042021381) (lf 3187075) (lf 10671562903)) (node (lf 106113677910169) (lf 1540282755513466902) (lf 3547567) (lf 106113677910169)) (node (lf 16040583343) (lf 1843297) (lf 3441021) (lf 16040583343))) (node (node (lf 112711552966797) (lf 139100905971869) (lf 1153052362061512880) (lf 112711552966797)) (node (lf 1269787) (lf 99135754527527676485877768) (lf 3260687) (lf 1269787)) (node (lf 55528894341157) (lf 123159866671304) (lf 3375445) (lf 55528894341157)) (node (lf 1450129) (lf 13134568226422340206660) (lf 1277980) (lf 1450129))) (node (node (lf 10805715085) (lf 12953575599) (lf 2072701) (lf 10805715085)) (node (lf 103914386186389) (lf 14832738501) (lf 3326235) (lf 103914386186389)) (node (lf 127555161325704) (lf 68725987057741) (lf 3440993) (lf 127555161325704)) (node (lf 12617949348) (lf 7047258185) (lf 12617949348) (lf 12617949348))) (node (node (lf 29138736029701) (lf 96718788228420168508112928) (lf 7449862207) (lf 29138736029701)) (node (lf 14966841503) (lf 745555) (lf 3424565) (lf 14966841503)) (node (lf 103915728511141) (lf 123709890928797) (lf 3441003) (lf 103915728511141)) (node (lf 35738222026797) (lf 59930565189677) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 40133852209157) (lf 103916399665309) (lf 9298226494919463764140) (lf 40133852209157)) (node (lf 84628054252200188107210772) (lf 125908377215173) (lf 3260675) (lf 84628054252200188107210772)) (node (lf 123705863938201) (lf 6510288981) (lf 3424585) (lf 123705863938201)) (node (lf 35737416605713) (lf 106390194929471083827036192) (lf 3359103) (lf 35737416605713))) (node (node (lf 1302673) (lf 9298010295745849426076) (lf 1007667) (lf 1302673)) (node (lf 10404368998033204142098) (lf 1044953874766045320) (lf 3391763) (lf 10404368998033204142098)) (node (lf 1417381) (lf 6376087579) (lf 3490133) (lf 1417381)) (node (lf 3959840787) (lf 129757943210180) (lf 1474612) (lf 3959840787))) (node (node (lf 7674638256168252833928) (lf 864796144299262110) (lf 14020088513050138345532) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 8707854109071898083468) (lf 3178785) (lf 8117414157133615939724)) (node (lf 1342130966160048171) (lf 51132995575837) (lf 3539297) (lf 1342130966160048171)) (node (lf 35737953542169) (lf 1908937) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 46732801187861) (lf 141300197744817) (lf 1720445433782452286) (lf 46732801187861)) (node (lf 35736342749209) (lf 12544200349672429731908) (lf 3178809) (lf 35736342749209)) (node (lf 8707709974640019669132) (lf 139103053717661) (lf 3359091) (lf 8707709974640019669132)) (node (lf 33539064504349) (lf 59930162339885) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 10268844169) (lf 139100906021021) (lf 16040935598) (lf 10268844169)) (node (lf 84122774184073) (lf 598087) (lf 3449251) (lf 84122774184073)) (node (lf 123708011454617) (lf 6510288921) (lf 3195211) (lf 123708011454617)) (node (lf 12953460911) (lf 8302034753247350751392) (lf 3473791) (lf 12953460911))) (node (node (lf 1187857) (lf 4362592315) (lf 1666398938913718322) (lf 1187857)) (node (lf 120409073901723) (lf 1925339) (lf 3326231) (lf 120409073901723)) (node (lf 15369347237) (lf 53332555817045) (lf 3424599) (lf 15369347237)) (node (lf 29140480991253) (lf 1062977070777794724) (lf 116561655005256) (lf 29140480991253))) (node (node (lf 1220629) (lf 35738356228129) (lf 140754468831420) (lf 1220629)) (node (lf 6375596059) (lf 1513262256791060496) (lf 3260711) (lf 6375596059)) (node (lf 129205167038635) (lf 105181121531399715726917660) (lf 3457381) (lf 129205167038635)) (node (lf 94905178124558541550665754) (lf 7315742763) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 117110136316053) (lf 1153027620231151776) (lf 8658067521) (lf 117110136316053)) (node (lf 53328528777233) (lf 12544200349672429617172) (lf 3359035) (lf 53328528777233)) (node (lf 7449485359) (lf 6510338139) (lf 3539315) (lf 7449485359)) (node (lf 35738221977645) (lf 16980484331) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1155085) (lf 139101174472877) (lf 15906513073) (lf 1155085)) (node (lf 720660063086346376) (lf 57729796874249) (lf 3178761) (lf 720660063086346376)) (node (lf 1400997) (lf 123709622493385) (lf 3342667) (lf 1400997)) (node (lf 106114751766673) (lf 7181475939) (lf 138548666662936) (lf 106114751766673))) (node (node (lf 3288604689) (lf 4228341791) (lf 8389615675) (lf 3288604689)) (node (lf 51129237069845) (lf 7315529805) (lf 3490073) (lf 51129237069845)) (node (lf 11812503688) (lf 51133398294557) (lf 3277149) (lf 11812503688)) (node (lf 11363464594523139899412) (lf 1612345847780524070) (lf 1867876) (lf 11363464594523139899412))) (node (node (lf 46732801122323) (lf 96718788228421268288241712) (lf 8658051183) (lf 46732801122323)) (node (lf 10805829787) (lf 15101206673) (lf 3457325) (lf 10805829787)) (node (lf 1053944579064430763) (lf 121510733455517) (lf 3408231) (lf 1053944579064430763)) (node (lf 103366643761306) (lf 15906726059) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1237015) (lf 55530505183301) (lf 17249050817) (lf 1237015)) (node (lf 53330676293649) (lf 120960776315028) (lf 3375425) (lf 53330676293649)) (node (lf 11879702699) (lf 778271) (lf 3219847) (lf 11879702699)) (node (lf 68723839311917) (lf 16980484325) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 4630814725) (lf 106115557187765) (lf 15906480301) (lf 4630814725)) (node (lf 10604445847) (lf 11953940565911115702276) (lf 3195139) (lf 10604445847)) (node (lf 123705863954585) (lf 1540279456575832086) (lf 3227973) (lf 123705863954585)) (node (lf 1071961176731410602) (lf 106390194929471084095537232) (lf 3473789) (lf 1071961176731410602))) (node (node (lf 112161730035853) (lf 139100905906333) (lf 1153051262549885104) (lf 112161730035853)) (node (lf 17044376608787) (lf 1044953874766045380) (lf 3293455) (lf 17044376608787)) (node (lf 55528357404677) (lf 123159866572952) (lf 3391829) (lf 55528357404677)) (node (lf 12953460881) (lf 13134568226422340206628) (lf 102266124582956) (lf 12953460881))) (node (node (lf 11879456905) (lf 12953575583) (lf 14020102025499227553884) (lf 11879456905)) (node (lf 103914386137229) (lf 15906480325) (lf 3490077) (lf 103914386137229)) (node (lf 1400875) (lf 53332555702301) (lf 3473761) (lf 1400875)) (node (lf 12617949332) (lf 15638241481) (lf 12617949332) (lf 12617949332))) (node (node (lf 46730922074117) (lf 106115691421873) (lf 1720445434587889758) (lf 46730922074117)) (node (lf 1318945) (lf 679955) (lf 3473717) (lf 1318945)) (node (lf 103915460010125) (lf 139103322218701) (lf 3178861) (lf 103915460010125)) (node (lf 35738222026781) (lf 68726792478765) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 40133852274697) (lf 139100906021045) (lf 1957999) (lf 40133852274697)) (node (lf 84628054252200188107210760) (lf 125908377247941) (lf 3285391) (lf 84628054252200188107210760)) (node (lf 106113677893777) (lf 5973385289) (lf 3457353) (lf 106113677893777)) (node (lf 1369121227842879504) (lf 106390194929469984315408416) (lf 3383707) (lf 1369121227842879504))) (node (node (lf 1433745) (lf 9298023808193998979228) (lf 811091) (lf 1433745)) (node (lf 10404369013426501148690) (lf 181426532859980) (lf 3211543) (lf 10404369013426501148690)) (node (lf 1482917) (lf 14832853147) (lf 3539285) (lf 1482917)) (node (lf 1482805) (lf 129757943210148) (lf 105565599039546) (lf 1482805))) (node (node (lf 1543675923) (lf 1581121) (lf 14020102025498287898684) (lf 1543675923)) (node (lf 1302559) (lf 1712209) (lf 3178789) (lf 1302559)) (node (lf 11745468587) (lf 68725718556701) (lf 3375461) (lf 11745468587)) (node (lf 171527639564312) (lf 1925227) (lf 171527639564312) (lf 171527639564312))) (node (node (lf 46732801122309) (lf 141300197728433) (lf 1720442135247568958) (lf 46732801122309)) (node (lf 35736342732825) (lf 12544200349672429731860) (lf 3211577) (lf 35736342732825)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 3391859) (lf 8707709976289488437388)) (node (lf 68723570860085) (lf 68726792233005) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13490069641) (lf 106115557138605) (lf 17248919785) (lf 13490069641)) (node (lf 88520954929289) (lf 1646665) (lf 3514795) (lf 88520954929289)) (node (lf 123708011454609) (lf 5973286937) (lf 3244363) (lf 123708011454609)) (node (lf 1450159) (lf 9445746397716005126304) (lf 3506559) (lf 1450159))) (node (node (lf 3288473613) (lf 4362592303) (lf 1024123) (lf 3288473613)) (node (lf 102265185861787) (lf 15705260236) (lf 3375385) (lf 102265185861787)) (node (lf 15369412773) (lf 68725987057755) (lf 3473751) (lf 15369412773)) (node (lf 31339638464533) (lf 7449944163) (lf 1638472) (lf 31339638464533))) (node (node (lf 29138736029715) (lf 70922862583841) (lf 140754468700348) (lf 29138736029715)) (node (lf 4228112407) (lf 15101206733) (lf 3309863) (lf 4228112407)) (node (lf 12550791339) (lf 123709890978005) (lf 3506533) (lf 12550791339)) (node (lf 94905178124558541550600218) (lf 7449960491) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 117110136348821) (lf 1153027620231053472) (lf 8657838145) (lf 117110136348821)) (node (lf 53330676293661) (lf 121510599237781) (lf 3391803) (lf 53330676293661)) (node (lf 7449468971) (lf 794719) (lf 3252619) (lf 7449468971)) (node (lf 35738221977629) (lf 15906726061) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 24740957921293) (lf 139101174472861) (lf 1153052362330144976) (lf 24740957921293)) (node (lf 972861642219094152) (lf 99135754527527676485877828) (lf 3162383) (lf 972861642219094152)) (node (lf 1392804) (lf 123709622493337) (lf 3178833) (lf 1392804)) (node (lf 11879686289) (lf 876643) (lf 94568469331996) (lf 11879686289))) (node (node (lf 5436088337) (lf 12953575611) (lf 1007723) (lf 5436088337)) (node (lf 85835946946058649289785356) (lf 6241755205) (lf 3522841) (lf 85835946946058649289785356)) (node (lf 15570698404) (lf 68725718605853) (lf 3318163) (lf 15570698404)) (node (lf 11363464596172608667668) (lf 1612349146718060582) (lf 2064508) (lf 11363464596172608667668))) (node (node (lf 15944596496389) (lf 96718788228421268288241696) (lf 8658051167) (lf 15944596496389)) (node (lf 10805829783) (lf 696403) (lf 3309873) (lf 10805829783)) (node (lf 1417261) (lf 139103053766813) (lf 3424615) (lf 1417261)) (node (lf 104466155389082) (lf 16040943787) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 1677910035) (lf 55531042054213) (lf 17248821441) (lf 1677910035)) (node (lf 87046200935750735069642768) (lf 118761551593620) (lf 3408193) (lf 87046200935750735069642768)) (node (lf 12819243183) (lf 123710025195679) (lf 3375485) (lf 12819243183)) (node (lf 68723839311901) (lf 15906676941) (lf 68723839311901) (lf 68723839311901))))) (node (node (node (node (lf 78582687194285503361908741) (lf 139101174472891) (lf 130307497500845) (lf 78582687194285503361908741)) (node (lf 1253401) (lf 117111747322053) (lf 3227907) (lf 1253401)) (node (lf 88521223381137) (lf 1540282755513368598) (lf 3375433) (lf 88521223381137)) (node (lf 1450033) (lf 106390194929471084095537184) (lf 3506557) (lf 1450033))) (node (node (lf 385055) (lf 7084401006900703232156) (lf 1007715) (lf 385055)) (node (lf 32437673631771) (lf 972891882211803272) (lf 3326223) (lf 32437673631771)) (node (lf 55528894275589) (lf 6376104027) (lf 3424597) (lf 55528894275589)) (node (lf 3959857203) (lf 13134550210374361710628) (lf 1409068) (lf 3959857203))) (node (node (lf 14026940553) (lf 12819325103) (lf 14020102025499227553852) (lf 14026940553)) (node (lf 121508719730837) (lf 15906611405) (lf 3522845) (lf 121508719730837)) (node (lf 32438747504683) (lf 68725987057693) (lf 3490145) (lf 32438747504683)) (node (lf 12148048020) (lf 1908965) (lf 12148048020) (lf 12148048020))) (node (node (lf 46732801155093) (lf 106115691421857) (lf 1720445434587889726) (lf 46732801155093)) (node (lf 18144022470681) (lf 1744981) (lf 3506485) (lf 18144022470681)) (node (lf 130304812884133) (lf 139103322218653) (lf 3285391) (lf 130304812884133)) (node (lf 68723839311931) (lf 68726792429645) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1188963496839159812) (lf 103916399599773) (lf 909419) (lf 1188963496839159812)) (node (lf 84628054252200188107194376) (lf 116561924391109) (lf 3350935) (lf 84628054252200188107194376)) (node (lf 106113677861009) (lf 5973385241) (lf 3490121) (lf 106113677861009)) (node (lf 11879702701) (lf 123709622460577) (lf 3408255) (lf 11879702701))) (node (node (lf 1433759) (lf 1564735) (lf 811059) (lf 1433759)) (node (lf 102815008792731) (lf 1794253) (lf 3227927) (lf 102815008792731)) (node (lf 1876133) (lf 122060556427418) (lf 3359063) (lf 1876133)) (node (lf 31339638579237) (lf 127558718357668) (lf 1523770) (lf 31339638579237))) (node (node (lf 1812127763) (lf 35738356260921) (lf 141304224653533) (lf 1812127763)) (node (lf 6375612447) (lf 53331750363153) (lf 3211559) (lf 6375612447)) (node (lf 102816082665643) (lf 68725718491165) (lf 3391845) (lf 102816082665643)) (node (lf 1531963) (lf 7449976939) (lf 1531963) (lf 1531963))) (node (node (lf 99516339658901) (lf 869299194305052832) (lf 2105473) (lf 99516339658901)) (node (lf 53328528777241) (lf 12544182333624451366932) (lf 3277113) (lf 53328528777241)) (node (lf 3288719403) (lf 1826911) (lf 3424627) (lf 3288719403)) (node (lf 33539064438813) (lf 13429720636300764741676) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 13490135177) (lf 139101174472885) (lf 15906709681) (lf 13490135177)) (node (lf 119307817394327) (lf 44535120453701) (lf 3522821) (lf 119307817394327)) (node (lf 7084274890716363292816) (lf 53332287332377) (lf 3260747) (lf 7084274890716363292816)) (node (lf 11879686289) (lf 9445746396616225063072) (lf 3539327) (lf 11879686289))) (node (node (lf 3288473609) (lf 4362592287) (lf 8389615723) (lf 3288473609)) (node (lf 1286173) (lf 5436448837) (lf 3408153) (lf 1286173)) (node (lf 125906229502117) (lf 53332555816989) (lf 3490135) (lf 125906229502117)) (node (lf 11363464596172608782372) (lf 7449944135) (lf 1736788) (lf 11363464596172608782372))) (node (node (lf 46730922074131) (lf 70922862469153) (lf 1153060608667254972) (lf 46730922074131)) (node (lf 6375596055) (lf 15101206729) (lf 3244331) (lf 6375596055)) (node (lf 15772016811) (lf 139103322218715) (lf 3539301) (lf 15772016811)) (node (lf 104466222637226) (lf 109412288176133265261609002) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 116558702772373) (lf 1153027620096835744) (lf 70926889394241) (lf 116558702772373)) (node (lf 35736342700049) (lf 120960776315076) (lf 3522875) (lf 35736342700049)) (node (lf 7449468967) (lf 6510338079) (lf 3449251) (lf 7449468967)) (node (lf 68723839311925) (lf 130307900350637) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 24740957888517) (lf 103915996946589) (lf 1071986469257216176) (lf 24740957888517)) (node (lf 972865490711134344) (lf 99135164195684672269221896) (lf 3211535) (lf 972865490711134344)) (node (lf 1351717) (lf 119311307448473) (lf 3211601) (lf 1351717)) (node (lf 12953460881) (lf 1876069) (lf 102265050841116) (lf 12953460881))) (node (node (lf 5436219409) (lf 106115691405487) (lf 1007707) (lf 5436219409)) (node (lf 85837127663781805736280084) (lf 7315497029) (lf 3195163) (lf 85837127663781805736280084)) (node (lf 15570600072) (lf 68725987057749) (lf 3375457) (lf 15570600072)) (node (lf 103915996881045) (lf 1612349146315407398) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 29139004497941) (lf 96718788228421268288176160) (lf 8657952863) (lf 29139004497941)) (node (lf 12819112095) (lf 6107603027) (lf 3375413) (lf 12819112095)) (node (lf 59926672416805) (lf 123709890928845) (lf 3457383) (lf 59926672416805)) (node (lf 1548349) (lf 1941613) (lf 1548349) (lf 1548349))) (node (node (lf 2080579607) (lf 46734143692805) (lf 141304157438144) (lf 2080579607)) (node (lf 88521357631641) (lf 6376022039) (lf 3440961) (lf 88521357631641)) (node (lf 16040468655) (lf 15034212510) (lf 3391869) (lf 16040468655)) (node (lf 33538661785629) (lf 15906676909) (lf 33538661785629) (lf 33538661785629))))) (node (node (node (node (lf 1122313) (lf 103916399665325) (lf 139104127393965) (lf 1122313)) (node (lf 84628054144109948558278664) (lf 125907840344261) (lf 3252619) (lf 84628054144109948558278664)) (node (lf 106113677893785) (lf 1777753) (lf 3408201) (lf 106113677893785)) (node (lf 35737416622125) (lf 106390194929471084095471648) (lf 3539325) (lf 35737416622125))) (node (node (lf 148437157003280) (lf 9298023808194401632412) (lf 1007699) (lf 148437157003280)) (node (lf 32437539397651) (lf 1044949476249731208) (lf 3457297) (lf 32437539397651)) (node (lf 1315106069726666756) (lf 6241869851) (lf 3473749) (lf 1315106069726666756)) (node (lf 3557187603) (lf 13134568224772871192612) (lf 102266661453876) (lf 3557187603))) (node (node (lf 11879587985) (lf 12819325087) (lf 14020102025499227422780) (lf 11879587985)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 3522847) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 68725718556749) (lf 3514795) (lf 58827831877675)) (node (lf 1556630) (lf 15638241481) (lf 1556630) (lf 1556630))) (node (node (lf 29139004465157) (lf 141300197744829) (lf 1720445434587758654) (lf 29139004465157)) (node (lf 35736342749213) (lf 51132995510293) (lf 3522869) (lf 35736342749213)) (node (lf 8707709976289488486564) (lf 139103053717709) (lf 3482023) (lf 8707709976289488486564)) (node (lf 33539064504365) (lf 68726792429613) (lf 33539064504365) (lf 33539064504365)))) (node (node (node (lf 1188989885118226436) (lf 139100906021037) (lf 909359) (lf 1188989885118226436)) (node (lf 88520954929301) (lf 125358017413317) (lf 3416479) (lf 88520954929301)) (node (lf 123705863905425) (lf 6510288969) (lf 3162443) (lf 123705863905425)) (node (lf 106114751783085) (lf 9445746397716005191888) (lf 3441023) (lf 106114751783085))) (node (node (lf 11678236816) (lf 35738356244511) (lf 679987) (lf 11678236816)) (node (lf 120409073885339) (lf 1925325) (lf 3277079) (lf 120409073885339)) (node (lf 12148121765) (lf 1810525) (lf 3408215) (lf 12148121765)) (node (lf 31339638579221) (lf 129757741613220) (lf 1572928) (lf 31339638579221))) (node (node (lf 82814444134824463330082835) (lf 70922862583869) (lf 140754468831452) (lf 82814444134824463330082835)) (node (lf 2080595991) (lf 1513254010118275088) (lf 3227943) (lf 2080595991)) (node (lf 12550774955) (lf 105180088500219139439820828) (lf 3424613) (lf 12550774955)) (node (lf 94905178124558541550665770) (lf 7315742819) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 117108525703317) (lf 1153027620231151792) (lf 8658067553) (lf 117108525703317)) (node (lf 35736342732817) (lf 12544200348022960848916) (lf 3309881) (lf 35736342732817)) (node (lf 3288719399) (lf 6510338139) (lf 3473779) (lf 3288719399)) (node (lf 68723570860061) (lf 15906726117) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 109961364504713) (lf 106115557073053) (lf 17248919729) (lf 109961364504713)) (node (lf 119307280507017) (lf 44535120437257) (lf 3547567) (lf 119307280507017)) (node (lf 8265006124671624773776) (lf 48933972287513) (lf 3293515) (lf 8265006124671624773776)) (node (lf 1450157) (lf 827491) (lf 1245208) (lf 1450157))) (node (node (lf 5435957257) (lf 4228341807) (lf 8389615707) (lf 5435957257)) (node (lf 18143888236565) (lf 6241787981) (lf 3424537) (lf 18143888236565)) (node (lf 19730382887) (lf 68725718605909) (lf 3539287) (lf 19730382887)) (node (lf 11363464596172608782356) (lf 1612349146718289990) (lf 1835104) (lf 11363464596172608782356))) (node (node (lf 29139004465171) (lf 96716463925156082222497824) (lf 139104060407996) (lf 29139004465171)) (node (lf 86441664369572614550798358) (lf 14027399313) (lf 3309867) (lf 86441664369572614550798358)) (node (lf 15772115115) (lf 139103053766869) (lf 3359079) (lf 15772115115)) (node (lf 104466222637210) (lf 16040960235) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 116560313417877) (lf 1613893) (lf 17249050849) (lf 116560313417877)) (node (lf 53330676293657) (lf 990910679573102740) (lf 3350935) (lf 53330676293657)) (node (lf 7449600047) (lf 778331) (lf 3187075) (lf 7449600047)) (node (lf 35738221912093) (lf 139104127639725) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 95118293082253) (lf 139100905971885) (lf 1153052362329948336) (lf 95118293082253)) (node (lf 972865490711117960) (lf 99135754527523827993837576) (lf 3244303) (lf 972865490711117960)) (node (lf 29140078338053) (lf 123709622395033) (lf 3342673) (lf 29140078338053)) (node (lf 1581233) (lf 59930162274341) (lf 105563585773596) (lf 1581233))) (node (node (lf 82209907429036952849055752) (lf 106115691405471) (lf 1007675) (lf 82209907429036952849055752)) (node (lf 85837127663781805736230924) (lf 7315628109) (lf 3244315) (lf 85837127663781805736230924)) (node (lf 15570698376) (lf 53332555767837) (lf 3408225) (lf 15570698376)) (node (lf 103366241058964) (lf 1908841) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 46731190542357) (lf 96718788228421268019740704) (lf 8255299679) (lf 46731190542357)) (node (lf 14966595743) (lf 5704933395) (lf 3391797) (lf 14966595743)) (node (lf 90673421238059478307602444) (lf 139103322218709) (lf 3506535) (lf 90673421238059478307602444)) (node (lf 35738222026805) (lf 68726792478821) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1252017190694215698) (lf 55530236715013) (lf 3162371) (lf 1252017190694215698)) (node (lf 106113677910173) (lf 1540282755513466950) (lf 3522881) (lf 106113677910173)) (node (lf 12819226795) (lf 14967062686) (lf 3416479) (lf 12819226795)) (node (lf 68723570810925) (lf 16980484301) (lf 68723570810925) (lf 68723570810925))))))
set_option maxRecDepth 524288 in
private def p1450111 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x188e07b825a8b470b541c9453986f6144a245c0f304b50d4615d835086630cc41c242bb85d60aec1764351891614e41a8422f81d208bc12d40d581d20354044459b85ba0c94175457f80ca19fa2bcc59109520eda2bbc49f0b1d15d6032856d83be15b22b9c2190add15c616e833105d50a1e143864e8adf09d41388243031d15b633f82310c12096a2b5c233046a12222aac5550749159e2e683a28acb10fc118863c8ac310fc31e455d88c6151e2fa82fe8a770e5c1dc45358432145e20084548a1b0b7c175450180ca06da26bc4d7029105160a285d083c314042cd81e10b3914060f181f70b4513de10685e68997053c246437b834e121a058c0b106a60dea093c47f090e132c28983e5024d0536106814c898313dc26042ab8a760aaa013c53b004d00062b28000899f15cc26744ad8ae612b2261c5790985120e2bc8482892b15dc24a40d78a02035a002c5010009127e2ba849e8a1315d4284449b8afe126a027c57f009d142e2a38534898f151c286403f8ace00fa254c5670ab9129e2b3850a886315bc21844a38ae210c224fc56d0861126e2b5843087ab15841ea42ab8a2e0aaa06bc4c701ad013e254804e807f129c01f40278946009a24ac49b004d122624f8026800b125400240018912000214ac30f0529162e311831c80270f2400945638ce2111a250c4a1004d13861a584e08907120c00044f389e615fc2c644f583a213c628084f482f7162c2784047808e05ea287c01102710fb6155850f0aee158c1f645e98b1617a20c6c19b031912160548001090a12fa354c049058e008a353c081038d19b633681b68d4b111c2f081ba8b07160c22346a3841a1a860a881d48d3f0ff41d8469d87b2075234dc37906ee17f2264c4c9004d0a561c1829505fd132624d857709911386100806909c11a66219844689431594250432b8656075a34bc43308cd1a561f9841e8d270b6c175461d877e04fa300c3c9002a1802294c243048200ba024c0110091112e294861d08951a4616d83028c9f0f0c1d444e1836e138432784468d1f10bc0d782ec80270684009813e8d1b06940f581b886df0b841b782fe8d1716042214689886611bc233447f8aee11fc00045038ae6140a343c5ef05d51a1621c8683868a111a28cc51905551a0604684df89be06da33fc1a503be06da33ec36905f119ee1ab832c8c4b07ac31246798aa20e8a33bc209038119d61cd85c68ce70cf41754671884e0baa2eec1eb0bb919be0e481ba8c0f09ec303466d885e0baa2c1c64705d5066614883b8831f06640c7802e8aa3160c2a844b78aea12da25dc1590235125e24b84ba893b1274013466b89be0232039c073038519a616780270a3615dc24d46678a4601d40e2417982f20562332c1e30cc9144e28982aa8ccb03ac12d4607872e0e822b4c39705b60bb430385210b1615a2331c27b0c1919861e383aa8cbf01941764093812604e228ac53909170aac24585148cbb00840b544b98a8e12e232dc12d0275043e081810e8cb301940dd452d8b1614b2101c2030381195e1fc844e8347068c0c8465587e20ffc15944818902143c1554653834a077c0da465188661112327c5750b01193616d8300806f0a7c01b829a8c97019418b81b7085e0bb2324c43f039d10a621484668c8f1604292c5750a49191620684628c8710a4223414d829a1906056802e8a230b7419b82ee89871444155414d829a09140ea44938926130a291c2210b79123e247852305d918fe0cf82748963067c136448d8252046a0ecc14f03b102b6056824703ad08fe25882ab091a146211ec23d047d18f61b98466831b063401740c183aa03040ed463b848a071a31cc22d038d18de03985d28c2b0f1c30a463585aa0c7c1ca463384c218c630481ba8c5f0fe41d5462d832e100421142c385860b04227462b843e16f2314c0710ba5189e21983e70889189621c84468c470c1c3064141832e05022c1c5670b05173e2e783a48c4304a409c423f847e00ba30fc5510ace149a30ec5470b0905ee0bd80dd005d064e0c9802e8c3709040e344c5892e131226cc56709b1186614483ac83230644017454d8afe153230bc3c7025a04f230ac2890c2704b41d64611832204fa307c201068a02fa306c2db05d9182e25584bd8af212f2304c5c309f50dee1bd832c8c0f0b6c218460585aa0aa218ec31d0b69180e16a83948a9f15d42a74601833e04fa268c56509a117fe2fc853c8bfb009c155849d0af214422f9c36908a515162a385448afb0e142be857f0a7d16262f985888ab715d42ad45fb867e03cc1c245f98b1616222fbc55b0aea163a2fac58f0a6315d429845f38b1613e2273c49709cd137e26f857f096917c621884470ad2162c2bd45ef8bbe13922f5c3ad0bd60eaa2f6c34b088d17ae161828c821f043c01745e98ad210c2007c027001e126c2bb84988bcf007c0b544a5804e123425245e587fa04d41d545e3802204fa2f0c4910b01177e24985288bbb06940db45d981ee17622edc5d704b5176612d84470baf13ec2eac57f0af9155e2c585568ba704ac0e245d18002009c24185790939121e0008485890e12122e7c4e30b9b159c2a844ff892e13fa2e5c57f0a45172614683a88b8f000415584850ae6144a2e2c35f089d124624884e08b8715fc26f45c1866a0dbc1c245bf85120bd22dec12b0381) (ReplayFast.packedGroup 6 0x1fa1abc3f908ad055e108835703aa02bc0ab83ff056519860c482608b4f0fe4330459d8b3a169a063c35b018d1bf607981fb0df903c6078871681cf039c07784888e8b0dcc36e4743834e01fa033c0670369193629185bb03f2079410d85a48ac30dcc2b085f50c991d0607986fe8e7f1824329473d8b1214d239dc6a106ce1cb239bc5a90b6a0b6c39b436986d202b422b837d052a195235ec0690866138421785828d5f1abc35e4739853e00dc006473780d2156a310c29b006e0b42202c10d020200ba1acc011005d0a2e1ac828a832b065431043f586ba0aca1d7c3af080a0fd4159835305e916c6184830f0b611cd6009802e8b570cbc1a282f900de16822cfc6b50d3116762cf81f303be16722cfc5ab03d2167a10dc01f0b59064610d819086d70d6c1b582b28e670afc1f643578422075a145c28b05650b1622982c506ae0aca2b7c355056503fe07f856e8bdf17bc394456789c60f742b34729862e1ca21e8c3d107d91cc608f818e85ef09dc17b436786ae0d9c15946c98d920bd2397c5b50b420da42dd42b7870a0adc1c4472d8b761694395c40108ad1c9e11887268be707740fa81f30b7617cc2d0472984f6197a393c1df04b51bd603c81c68dd70a4417f46e58c961632033c06703751b8e03c83048d8b10341f645d786ca084422a448b83e6122a0dfc1f5037d12660c485fc88ff07e437085d70c4d06fe238865080db01b40df42e785ce111a196c1f501a507662c6846482d311fc24c414f80ca165a00fc1d9065a08340a7801f025205a231ec4330c79007e00f814c8d7701740758632858b114416284528d0b170c2ea8643036d019e033837a83b3083405781d88cd30194175450d80aa14322fbc11f06f5032605780c8889307fc1f3812108910fbe1f783aa889310e434685e1089115fe05781d687e30fc422844c98c4617dc27c438383ea1b8a07dc4c901f50cb620183f305650a56057832c82ef07242bf40d3867a11bc21984470af617e435883090a5a0b6c1b985810a4a0ba42c28545052a18f40bb864d01a60e141c1803b056a19a207fc21701fd176623a85d88c0f07cc3724575839215d20f7c1ef0d09159623a86ea8aa7100c37a4437886e1aea1fdc3c10c0d0a1e1fd82868a6b11cc2b2452786361b12263c4790a690c0e08c81d485db0e5c16d8291061609ec1dc852705d9026e185829105b60e5c1e0827b074a152c2a9852d098e177c181829f05da01e4003805101351c960d983a48e4709fc09283a489bf0c4c26f80888e430c5423a833d03ea1a1a38fc39707820e8a28ac2170a29193e144864e8e3b082c2de47038e06163229dc3c10a7504f629682fe8087010c09e471b825604ea38cc12902751c5e166838883330f041cb81988e2b09ec1d2470186e61c0421382fe827b005c09e4713886611bc23147118846011409f470f8a16154a35fc4490b0214942a786be851f0a3c17d470d874a014408e81c48e170f6c0ed4563862a0694032833d0ac51c26119840f08c9156e079833f0ab5112e02f834b08960baa383c05f0696160a382c1f90c4d158e2b181b88ce70c541b986730d9a19322adc55b07091c0e2ea86268e0311cc31e4215841608542d682310b5d018603080090119054e0a9811a8ac7139424885df0b02158a021c13b008604f237fc4330dfb0d142be468388661a0a2aec1c904b509c6148830f06e609c4212842b0ab9180e18c8602886b10d41ef84448df70bb421583a087330e642e346798cf2189a373c33b0dcd1be617c82f500a209dc2e781ba8def11dc3164483824a0dec2418057036d0ffe1b583ff08ad1bd60cb865c899b120c26681368de710d41f184448de303dc23a8260805700ac00b46ef8b12188a376c3790d2d1bae07b8315067a0e122ffc4670bfe0e12374c05500c6120a373c437088d149e25485268dcb072402e80eb0cd619ba371c66f036a01841bd418f893a1224241837b00a606da07fc10b01fe14a40c7468780ca1a1c2c3858109ce1494336468780ca190c2238501084e1a1a339c2db00ca19ca2bec57d088d17de2fc86888ab7156c29f43bb8bee0eea025c04b00fd12b6256807e8427084c0e046e183f2096236fc19702750b061608304873f128c2f484e70a4215ec0dc82ef073e11220c7c18f04dd1b6e21d86da8dbb0b6c17f46db887a17f236cc35705f11b5e21583a68dab152c1cb86d38aae0eda368c423083605f4208455f85860a322adc5cb05d509c61db855f0ab6142c2c782ff084e1ac20c8c6d104e214a407f819104dd1b46085819d04e91b3e19f82db05d60bfc366c5cb0a5d187e30f82e88d9717a426e42c18a16157a147c2f905820a3a364c2c3051d18be1e2862e834317bc0db41938342064a311c4730c451b1e09782070381192e2e185cb0c951b161b0806f05f11b0e17082e30b8d1b060ab811a8ba301f403d85d08d630dcc23142f180be0d2c17886b08d7f0e8421582e88d7b074402684c1839e07441e880a90982146235dc2dd066e1ae635a84468c1b0c343064693861a1a4a35bc0a501ca02f2138c52904e1176619e85d885e3160429282f08d6b160429282e88d670b7c17646b1887207bc2f645e7881a0eda28ac5e704d90d3e28a834e8d5f033c0e846ad8a5a0c0a2f3c5e70a511aae07a848885930aec28c414987a60522010c0210591)) (q (ReplayFast.packedGroup 6 0x10cc19e85ff06ea120c01e85ac89071b1c2d2403d83ca1a642bd85870b0a17e427f854508ca00f412e40af804a0fdc22685a908e602bc2418597062a03dc2dd8433067a07e4269c3730af912861e285b8890708c42d286c70b5902be0578597090616ea057c4730b2e03dc2dd8433067a176405781e508871694198c5ad0553007c2d0418b894a147c19e843306620e2c0c585fd059e0f7c13d82a90885062e1f2818b0d15120e21981f90bb10d461a88670889b11342418221004a01d42e944998c561692241c5bd0899062e15a82b9031511361fb85a887ff00942cb43f782ae16ba1b5c6f309310d6e2ea86f306b5066e1a580ae829b05340cd84f686b7170c34281b7066e14e219fc5010bee196210dc3f702a2059a064c35b0191055e2da8157004a16dc2cb81c90e4216ea0abc0250b2e16dc2da80f708e615d42d6836b065e0cfc2d0821106ae16e410d815702420dba0abc5b708e603dc2ba85ad0b4201940e4866f092213f4311822d02ad0e1e140865e86df007c2d2436b804a165c2db85b5062a11cc03280f70392086c336853f06e60e1210dc1f30b4207c42d281df04350cd625f80aa834301640d08116865b13cc32442d783ba16f20e1c1dd0385019e24e84890906019a154c5810317153c29286d705d101b62d085a9025e01b201ec38b02e200f208bc0590d6502b610880ac81e703cc0fb825a820b03cc2398345015d03e61118516807b00f4067c02709b6062a063c0b905d102be0fd85db0d3102b605780c6809b00e41b740258b5e009431480250b6e01341b98473025616d407c85a1038a0b6c028855a809b0c242da404782660f142f540258b6e16bc01280470b5216ec0fa847306e601342d080f30d060d143a08585061e15142d98387002a0aa2026c5bb009a0204056830f014502b62dd804d00f20cb42da806f06e607d421984730b561a642be857b01c614b404f8305002a0a442d940a38ac216ca026c32d0b6a11cc06781050b1a16b42d585d50c4900962d78047015a16a42d080250b6615c400a809d038e037416b8116804b0214187804d014600942d640ad808e14c41ff83350b5216d41cb82db015a13c207ec21108a6114434e836a815b005410880ad01f90cd623980470b5216c42d985b506e60a4419a827b01360b6c0658211024214842d282e9065e1caa1ffc4d3008e14c42d885b9066a08442508357089a0f141ff85c88a6301bc33e42a985960f2415442d787920b5a278c5ad087e06942bb8534804b01e401244d38b7212b600a8616866b16cc2da83350b59128610883f908a111a601781930bc510a60d28748819714b437180ca85830664187829105810ee612d84f909f617e42e1842903690b5e16b82a886e30adc2e085fc83c7078c2ce436f807a0e22198c37106610da639f8726868701a436743358a6a0a442c9850b0e89011e02385b681af064c09c40cb8bf2032a023c5af01ae011a18ec2150b75035e239830701ae0c741b980f90b4217ec29e85f90a6a16b438e858b0b7503e6291864d01a616ea06bc6290641011e02385ae819714b417f84270c72119a023c30708e6011c2d485b5063a16cc1488373019601e4182852f0a5a14c42ea853d0b1e14d42d680a30b420da423e85bb0be610cc32886990d121c4c38482bf066608d407c40a385220dcc18285310b1e028a065c5b506e60c742d9829108e60c1c065847d0b7617cc21987410b42033c2ca858d0b2613c42ea850b0ca21a64182836f05fe0afc21781050b5a08c435740cf86e618e434440cb8b6a0c742d98291060e021406785a1009a00942d6404d83e603cc1b9829108e610fc1188535034a17fc2ca85930b220d0c19a84ff09e2142c2a284a904ba074418282ff01e20294026842b08d100960f980f306e60a4423980850c760ee42ca85930b2213fc285854509520c141b782ff01e20e2415b842b05c60b2c012825d046a12b2012c291010a06142348025019600bc00884a10816103406b44a18c3a09c2234c07f095612bc26184a1081a0ef60b783bc877318e40f980f306e60a44239846708d21c04212843b087a102c20785370a6614b427f84a90a7a09741c482b7030a0b2c06bc2ab09a6035c1df83c1083a0fe42dc40d7826e0ee2051c0f306e60a4423983050a6e14b429e85c101e20e1415b80a3046a182a051c4e709fe07cc233842908d2097421d840f055617f428984db01ae028c0c580b90372047c243460b846617f436d840d0d61033e1b98307010a02d432085ad087e08c429a81a503be16542c984f10a160744182836f009a033c054860b00fd03e620685fd01f21c5a33ac40d047d041603781050c76071c123802e8c8301bc082863b04221902082c011020a02622c5c1fb01a5011e3a580470ae302042b0c01501fb0f240c9813e808f1d2c00a82e508e60c1c2d4837305b61cdc2d08047013201440e3822d01fa16b421f81a503be14d42b085950b1a139c27885cb093606e40e8858b0ae20aec02680030ce903f60e3863b048e1cd2023c015020a03f40e3802f008e18ec09f85ad078e10fc0d285350b7216341cb849a8e970b94190461f872e09ec30f83a483b30e6c206849b03b11af61a586bc8e931b2c329474183ea11cc3a045898b5a14d42c487268cdb170c2e5866c86d308441b48320895b12b42b54747895e) (q (ReplayFast.packedGroup 6 0x1bfa1c1c1c90705048e23881228687080435e430986120d0a23ac4750df911fe238847e890707cc35d448183d6158a226c477089906860d381a088bf11bc34140c98422032210dc20f0435078e05a81e288b711c4382445988de18f2222c5a50c5616a202cc059034e06da181c22d042a0c0c0e0443d81d6017c04440d581aa166c2fe406d8b4201b42d44351887610f421383508887119413b86e4886307d421984710de6130c289833f09ba12442fc84fd0e12062c12d440783ea11c431381210b0e139c337418b81d2062a1fdc30b0cc50f56267813687a31474168436386c6101c22a43cb8af6161c29685f909fe028c38484650aba103407a869a838707d4238852b0a4a139c2c085010cb219443828435034e0526092812681f7121c24284d503a605cc0a440cd819a03ea0d6c0e90d55066e03283370d4a019419b84470b0e160427385250a021444001837a82f310cc0e783d10ca1048e075819a80eb174c23b844d04420b940428074803b01dc0e485a902f2174c04281c2800b00740918009000a15520bcc077039216a42dd8471086605e409983c505ae071402883ab075a0f7413b81ad088906be09983c5010a0a4c02141798b7206bc0bc83ca847f0f2411f43cb80ee07242e985a882f301dc2d983c9039216a416b8179025e1b7a1a4c033019d05e603b830d02f10abe0c2871a82f301dc2dd84710b4a1c142c0852500a216cc1e48397086607242d482db0c1a1a4c383849f05760a0419b85a10256046c33b813b02f216b41e581a90b8d08fe0c9813a835f06bc2dd41b383f6110a0d7c077039216a42dc8471062e09ec11585a5025e0704363821d0b5a0bc42d041ad8c8e183208cc1330c5d01de128807708da11c42dd859705ca0b2c2d981190b720f14157411980ee0e5c128846d08e216ec08c85a905ca114c13d81ad036606bc1d2854b0b9a14b416d80a308b610c20e5c12d0c5d06b603b839704a211b423885bb023216a42cb82e508a6072c14881ad0616198c22c86d30a41072e1cb8077060e0a4433185210a5a155c0bac0a308ba0eda08cc5970356113410585ad039613b427484d105b618ac2d285230b42114417282eb0526114c18580470b720e5c13d8119038a047430f83a506920ce42a78481028e0f8420683d482330e5c185829100a2198c08c8521026e155c0ba83b6818f0e8437d842d0856031c0e8422b8e0a0f9c2c0854f07f501de2cb825105d608ac12882e5052616a403b85bb08a60c2c148823f06160b9411585a90526117c128423f87fe14842a5823f0905117e22f84838b7211f623b855f0765117e21285210a9608fa212c3970522155c2fc845f0a761c2425784d1026d0ffe212855707fe032a229c293077e0f042dc8477055f0fe41d9828d055e0b4c36843b3878a0fe41d4423f872e09ec392866280ef08ac2d48597086608fc18581ad0b720f1403b822b0b5207d42cb823f061610cc0d684830b7106b6185827b035908fe11585a9060e11f41e284a100ef123c14882db03ea10cc03b852d0bf2028c348846506ee0de420683b308a608fa250c47d045616a40fa830709070f14241848f8af606fc1ee812d0755120e14882db086601dc29685f901961a443848465081a114c02583470d71012e1bc837705b6130c34d84ab006e012c247850688a709dc309423f8bd2114c0d3864300fe0d1c11f447d8456094414883070b5207d421983810b720e5c1e0827b03aa10dc1ef83e5098612ac28e845f0a0a188222fc2db0a5a032c2f4869106f21d0a229c57b0b0217a4292868e835b026c0d981ad0ad10e2e1a586b501f908ae2cb822b05d60942077c1f701de0e2a228c477087e16b4105844d88a611441aa865487ff117c1db438b83120972115c293045606ac17285bb0396148c27584ed0b7a1684268820b0b5a10fc02382ed8b7209ec1e0839705b60c2c14882ed038a04741d2861f0a960d2419c85570bce130a176c30b00a2198c08c8521026e17e4384422b8b2e094411582eb8b660b2e18f82ab802a09361e4860484570b941498047086606ac2cb80770b72072c277822b01fa1c142d085a500db0874036422b886615ec2c085f90a9e1a5c23283fb081a0f941bb82aa83ab11142c0854f07f616e207ec1fb0bd9028e16d830b0dd501de03b8231059616b411682510b2e071c03c80810b5216ec05182db06160a44348852f0b9611dc07e85a100d20bac331832f0cae16e208cc3c105d901de2208231059616b4126822d04a20b9412585970716047403b84cb025a046406081d5063e00541158109013d03062d985a50b72189c1f385510e3d01de03b811901810e2e2cb8231045a0dd62d681c70102035c0088153005d0c5626585ac859704ac2cb81c5045a071c040809101ad094601e85b6831703d424e403d84960b941fb85a9031600f41258025023a0b9433385ba8387148c17280748317092c17283f70b52062c12583fe8317062c1b98564807b092c172803c83170cf4239853f0b96175434c81c300a21a4a057c3fd084500f6239844d07ee00942d480af007a0944126818b062a16ec219833d09a5062e0698598807b11f4239803d07fe0c5407b85bb08660cf40fc85ff0d320dd42bd85870b0a17e427f854508ca09741c5840b030a061c0c482cb03161284210403d88e60ffc18a80f70b76) (ReplayFast.packedGroup 6 0x401c806b0072011c2d4800d023a165c2dc81210b4a00541e481408073003408e859704960094000831b00720f141f780ad075604ec20b84190326040c1ca403980ee16b411885b90b6616ec2cb80470b52092c0128001063600e42d083c1026d02b61a983f480ef011c2d4800d0b72048426585a480d70f1c30c400d8b2e0004125802506360aac00681cb001a00042cb824b004a016618d805880d311dc32b405986be11dc364400d801a165c00a824b004a000418d824c801b00041258597001a168401cc5270049003600685970002011c2d4824b004a0c6c1ce80390b7610cc0fa847100b201a4223832f00d616b40d2807709ba06e402882f880d7165c1238245005e004409680d680d3165c21980470b5207d4238857b0b0e05ec27f84e7078a01a42d681a503a21a3405b825d030a196a034c247048a11a202cc00d0b2e000402385a9049600941ce80390b7611c402c85ad00d21894197807709ba1a34028806a80ef11c4312834d03ea1b9c0d2843302f617e40e881cf0d2e119438480b907a605e434d868d0c1203ba034c0470b5206942cb843303ea11c42bd858702f617e427f84e708ca102c1e281d1039e1a3405b814304ba06140e38183027e02041ac4059839a0162006c5b9007216cc2dd80470b5207d4238859704960094000831b001a189c2d283c1026e0c52006c5b90b6616ec21980470b5211c400685ad0782078201cc069007101ae18d82f880d3165c118822d00b304b41ba4039846216b4006c0470b5216ec0fa847109960302000c00d000216ec01c811d0c5d00e600085bb001a16d402385a90496165c012847707f200dc03b80ad09ca177c01c83c305aa0ea4211841b04ee05f40878635065e0d942d0806905b60bba01cc0010b760034125859708fa0092000c597001a12b402385a908e216d403b843300d610b427080010b6600341258597004a0e041e2839b00b2047421981f508e20e7403b830b007206fc22383dd057e0cdc1d883ed0a2609dc08f81a1090d01ae02c8597008e16a412580250b6a00042d9843303ea11c4006839d00ee0e0416d830b068601ac19b8347007206fc03f85a507da132c0ec81a50b5901fe0fa811f0de6057428986e106f6126c27d40398af6161c29685f909fe028c384803880d717c40d8858280b3011c2d485b5000216cc21981f508e201dc11885ad0616075426e857b00b206fc22384cb057e0cdc2d286f3023e171a000c5b30866011c2d481f508e216d403b824b0b2e00941c08001085a13840da84dd092214b42fc84fd0e120c2c14880a30d2200e403c8638800316cc21980470b5207d423885b500ee0b6c1858291000204240d084370b3e16b41a3806b0a5a17e40ea80a30d2211941bc867500fd01ae02385a903ea11c42da807709ba15ec0dd81b5099601ac1bd85a50de6144a0eac22d052214b437a869080030a4416d843304fa075429685e90d22028c0d3837900021d1a0eac4dd0af60b9c0dd417588c20eda0b4c56f08a9045e1078454806f11dc0ef81f103e616b42d285a10802175a006c24b0b2e00940ea85bb0b720034155800d0b2e011c2da85a9049600942d9845304f6026c185829102ea049428285210e72045c0b4400d8b2e0e5c02385b50b52092c0128307063e16cc229827b052205d428285210a960a7c01b81170e4605a4006417585220e5c296855702ea0a441ff842483ab16d41258597004a0bac15585970866011c2d481f508e216e403b85b304f6075411583df01360c2c09281a1086e049a175c5970b7210cc02385a903ea11c42da824b004a0e04183831f0b660f0413d81d5084a0a4421b83e507be141414d803709860f42084c43f085102b623b8653037616b402880690b4204242eb80ad0ca90ba61dd846485970f54289413788e207d421981e10d320cbc0df83e5086a189c0d283970dce144c26781370a961c8c16581270d86029c27a84a28597152c26e868d074a014417b41378aae17e40cc8709026d07860d283970af616042ab85f90bd2153c0cc870905c61c8c26641ab892216040df40e78db211dc32a85c4819b005414740478356011c2cb86290b69031e32a844e80db0afc26040478b52011c2cb84710b76094417282eb0232114c2dc830b05220e5c13d804b0b96153438683fa8097156429783b708ba1b72023c5a906060dac2d6804703c21114066843f0b2e094417282eb0232114c02584670bea028a025c5b904f60a4418582db087e0de403684f909f605ec29685f90b96153406386910e120ba415f83e1009501b600e825904b603bc0c380e7093a133c17640478b760dac2d6843f0b2e16a412882e507160bac03682cb0456011a1c5c38b0b2d0dae2d4825106d616ec21dc20b08990dae2cb85a9086609441b58484860708c42d6843b0b520c0c23885ba887708c42d685a9087612162d082090b7910ee11885ad0b2e0c0c2dd8433071709441b5c2db05d60c2c17582e507160b2c13d8047808e16e2055c23503e6016402f80eb067e12fc2b5801b017602fc19c80aa83c708c438e85ac83c3168429185a880db01b42d240cd816a078431581e28073096c12c803901990d6e0c3836a80b707fc1ad400580b60012100c46f0401076621d81d88907072424141e38496078a1b5c1f906d50d462198350800b09fc00242018402)))) (q (q (ReplayFast.packedGroup 6 0x3060f881210771018e00080210b6616e401585a90392010c2db80f708e6012c12583f7088208b4031873b0b49018e2d985b900020214010802b0b52072402185b701ee11cc1e0839704960fdc01e8323062611040f8812100121cbc37c404b8626077410782110b4a168409080088087008400085b30b7200ac2d480430b5a012c2da843f046211dc03184010b89018e2d985b90b5216b40d281df03921694090865309ba05ec0e781470242194c27185cd072e0f0438f84290e460fa4361404b85b617bc0bb40438b7200ac2d48021008616d42268021000207242d981dd041e08442d285a1024201740dd84e30b9a11dc2e283dd0e3d010e00081c90b66008416d872908ee00dc29584e70cb2047409085a5032e10041078363043605a2015c5b90b6600040108441005616dc07b84730b7a077418e820b043e08842d685a50b4214d42ca859309fe142c2a280ef04ba061c1b9831307820a441388305081a01f41b8402b8042000404280c10096174c1af847700c611340de811b008617141ec841502b200ac09c404b818216b411880210b7216cc00083130b6a007422682210b42017c1fd852b0b9613fc3328453072e0a4402540c188760082046c4f90a5a17e4380407f839216a2039c6ef0a69018e10f851680130dcc02e804d0376002427284e3097215142e68089056e17041c4807b07320a6414b83a4809b19ac0dd40218b760084012c1e5026d00862d9806305220004189804d073a16ec219847100e6050c2d481c9004a01fc04680c10aba096407480f5024e16342c985910baa142c25481bf0d320afc010834f079e0f341de80ce824f1c2406740c1886611c427c84fb0bf2175434b8465037e1a641bb840d0e6502360e4843308e203ac02e855d09f213ec2fc85d50d0a11940df86e7069a1b1203fc025039211c403f814109fe139c2ae825901d203d40c384890e620e0a03fc1c9086611c4075805d00b2157427c84fb09fa17e42e185d50d0a12dc34b81b7037e1b9c1a6808905fa10b403f407380020c4c1ce85bb086611c400e81af078a16a43438337068e0f2c0df84310b4a0fb409883cd08861a7a026c5bb046204dc0264061826619da026c15d00c616cc0008313046216b41198235073a16ec09381430b52013403085a502620aa4148831301d601740b7808d0d0212d421685d500e606fc1df83dd075501861488313046611c40ba81790282139c03080f5035a0e0c045c11f0181018624b831300c2022a0a0c5370b0e1a640108140811708cc23884ff092e098404581890ba105e6148831304660024005856b0ba2030424384dd05c61ab20bac31308e203ac02e816f011a181c25b811f09fa1984035416f80ba03ac004800b00d5050e0318001010a050a093c001062608c42d6822d0b7610cc23882db0e0e16840d785a902de1694098820d024d05be2388687068e0cdc0328233046a10cc0b78175096a023407a81ad0bfa0cfc2f086f282eb0194325827d00b505be11982350012002c2b585fd067e0dec1cd86ca82bb018c0008085039216a40a1c133078a010a0a0c6510d321bcc15f834e826f07e40d940fb87d60f8c28c40b7866e0b742c1406381f616ec05b85ad03ca08c42dc843308e2000403185a900a6069405c80cb8e4e08bc12c80f5019e05c40b6832d08c9018e2dc80b70b5a018c2da8001010a092c06540fb8b72092c0008085016e16b403185b5039216a4065c0cb0b7a18dc11340cb832e04bc09c811b002e052c01482490106071a031c01d0b7611c42d98001062e09ec17881e5086e08c4031822f04b6096407a843308e20f041158291019e103c0b782e880c710cc27c84fb02f617e42e585d50d2e1194306862706f2015403180fa816f16e400080cb0b5216ec2d980b7015a16841b780b9839211c422d812108fe15ec0c380b90bf21bb2093c553021f0834351857f056502b60fa8471015a0162006c121001902de00081030b4a0aa414883c1072e0c4c0fa81c901d601740398009016d040e119823503ea0724238845b0242161c05c84ff09ce098406bc3830359032e06585bb086611c42d986c70b4a0f9c22d857b0b02155c2fc854f0d2e11941bb839707821c240cc840d074209e416540cb8b7616cc1e0839708e2000418982910d8e169422d857b0aae05d4065406d892a146c168404d83ea11c421980f706e615f419983410522035c206804d0d61014e238806d00a501362ca858d0b2613fc2ea85450de21bcc02640d78a2617f4281800b059a0e242a48541092e14240308283053901b60e480eb00ba15b2029c1a5046207d40e4843308e213e427d817b0bf2170c2ea81d10d2e17740df862501a20ca4029806c818307d40e482350466063a05cc45b0312161c24484e7070501de092812103ea11c403b404d809a033a05bc31303ea07241cb8291078201ac0058072815b049409081f508e20724075805d04b613ec03bc5c30baa06dc0df84350dce069c0934073811a1a04259842f0a5a155c0ba82fe80d708cc0e485d10ad60dec26f402583ea07240124059839203ac02e863104b5011e1048072807310cc1b98474804b0dcc2644021864a0b8417f401585a6100c010400d87ce19e2000c24b008e16a42cb80250002003400a80390b72016409082d50b4a0f2437b403986be01a200ac00d023a) (ReplayFast.packedGroup 6 0x95c03e800e80670b6c000865909ca177c32f82810cd20cbc03282bb092213f425c800300120a4c0758607087a0ce412b807b00fa0e6408485ad001e16942008116801f00d40c3800e8057000c03a8000803f16d4004800b08e616dc16d82d508da0c1c00e80030002093c12980150b5200840328659009a139400385df0cbe09dc1e482a6802b078c001400b8b6a000c00a81dd0015005618385b5003a16e400180090002092c00a85a902ae01941c0847705aa0b6c00f802100b219642d084dd09ca12441b285f90bbe13f41a8855d08ce038c1b685a2804316a42dc81210b4a0f24316401f800611dc00e8009052600041168231046a08cc2d680210b4a007c2d080258422175c2bf8654804311dc200820f0d420d8c22a832b0565007e09086590906181c27281890bbe0e1c00740158b7216d40018015003e1684110800a803f0c1c00e8003000203ac02f825b09f213ec27e84b7011209442e585f900be0c1c228846505b61a4c306807b05760ce4140840d0b8d005600185b5042a002e22682508007002c00186150011002e00080150b6e03dc2dd84710b72007c2d4807f03ea00ac2d2800b0aba04140298330801700042dd801f0b5200ac2d280150b6e07d403f84710462002c198401f8b7600842d2801f03ca07ec198401f8042007c2d28001002a16dc07b85bb086611c42de86c7043a16b409785a103de07141a2857b0b0e01442fc84ff098a02fc12e86b70066049a010c5bb000200542db80f708e200240fc86270b0e13fc010801f800216ec00a85b7000608c42d680470b420c4401c4015802a007c2d44015807e00040e480090006005414485bb004a10cc238803d0af6161c1e185f909fe139c1d684650aba096408e817101ad00fe0048003002a0a2418c803f0b4a04c41d7401f802a002400f8002807f000c00480150b76009418c803d0b0e13fc273803f0b420d842df403f8002072423880eb00ba09843378189011500f60018009002a16ec012831908e21a6419785be803f0a241e381330759005600085b90b7600542d4802b0b4a07d40e4843308e200f405685a1003e16b402981a5019500f600085b90b7600542d4802b0b4a07d40e4800900060c64238822d046208d411985ad003e1684075805d007a0984241807709f500f6000802b0b4a07d42d08471032e00241e482d500ba03ac2d681c90866021412580cf006200cc01e85870b2a1a640df832f07ba1074205846306da0e4408a80d9005a10440a881da807b139c26281bb036e02fc05d8125034e0cec1bd83348057040c05c40158b72002400a85a5025e0f2436f4015800618dc2de824b02b6089c2dd84710002000c2de81dd0c4e161c27f80150012011c2d080eb004309740c283c90e35005600185bd03ba16ec004831908e208c42d68207072e16941f3862705aa0f242c082a30a9e09dc14283a7023a08fc05886c10565000e2dd80150b6a00ac01284710002007401085ad007e16a40328003007900fe00483c3007e17942d2403f804200241e1815b026608fc1f7802d097500860158001003a048c2d08025004216a400185a502620ff40a64003800211c42198065061a02dc3438347007e13ec2e185cb00b61964001860c807f157412c80e901ea061c1ad84890b0e139c19f4021800200242388020805700942388009000208c42d680210b5200fc2d080430b4a04c40cb83fd0056083432e4043800201940e48471008603d40c482610c6613ec08f8685068e016a021c001039208cc11a843308e215ac252819b067e03ec0d5403f800201940e48233046a08c4219847101d603f41a5858709fe139c2628261017e02ac1a44021804a0f0c09980610b420eac1ee830d05b6112a00ac5b504a216e42da85bb004216a40008065080e16940fa81c9086611c418682db06861a1c05b85a1065e070c32f8277002a00ac00f85ad007b15d4029867f034a03a407a825909ba033c0bd816d0c9100ae1168231021e16b2010c5b50b7216ec00e82db00020c34219847105ae1c1c2d085bd041208742d685a50462189c23f81870af6161c2c0818902f617e427f84970a4a1a5c12d822f06ee062c25284bd004202a40d4850d00aa07641a380d480430b6c18681d3028e1ba4164400b846608d407b800a80370a14159400b80ba0d1422f86850b0e13ec27384c504c2019c019860e80130084000800b0b5a006c00485a903be00ac02185b6805708c4039400980420464004401b8042002400081c9023216a2005c0090b6600041898021088200ac02585b7007a03dc23983730b6a002c1ab832f06ce1cbc1c2854909fe006c245825f01e616a40c285a5026a086a00dc00101ee0dcc23983850a92131411686a103ae169405081f7017a01742de85a88017012c2db8473000200ac2d9831300420774105820f042216a42d285a10522002c046848a80170c4c239837300160a4402e80f7046a08cc03181bb023e01aa005c0f700160624166801b01e200fc2a1406386e61374272852d0bf2151417f8371084e1912025c021008700241d983f908ee0b0c2e2828c8057008400081c90e3a16a2004c001005616a40e480430b6e03dc2398589008616dc1b98473000203dc01e824b005616a41fb81c90b7216cc18980210882012c03180c10b4a1cb40cb83670e5e086c0f9811d0011)) (q (ReplayFast.packedGroup 6 0x4c04482290b6601d41e080a3016a00841bf4019838e00741394015873a056c220830706220c4c2d98073079202140568421054600841eb801a800704ac000800b0236084c10181c10006056401680830c35000e008800102720f641ed8003038e14a41338045083d000e00881390276002c0418029000500460cf80008017000400586010b65002e00c811d002201e4005830702560a442d4812d0b720e5c1e080230b6a01ac09485a506e600cc160852f0a66153425384a90746005439180bb076e0f842dd840f0d8611e40c8804b099a16842d681a700ae029c027402385221a44387839707821c52005c023001610143088011011e041c0468019025616842d4829105260dcc18485b5078a0a3a011c0110526006408e8091025a16e4147809b0b69002e008802f0a52002c011402f805e002e04f801900a2004404081a300f20474187812b052216a4094812d027e0dcc01985a50b720efc005852f0a660e5c16085b50a9a12a403783a30e460edc2d083cd081e00e40d384cc805f027c0088081034602dc0398089032a028406286a8804702040d180b88023186c2028011013a071c0178529033a006430d84050022026405b8073011601240b180c3004500be00c861b080a004404c829301520bcc038806f0b4204a409681c70b5216942dc822d048608ec0fe803f014a02cc2dd867b08f2031a008c01100c5008e01182c700fd006600c802f0c7e016c021402f80c2019200cc05f0272004429481c7010200bc04881c500ca09b402a81530236052c0aa801908f216ea00cc1dd088208a404b85b50032033204bc0d300e5015604b8055033e12c42878528812f09ac05e8097027102f613381c6808704e40328011008502ee15e82b9053501fe156807f014603841bf40b980e6023413940b7833e02dc039826e816f01cc058408b80e6022a05ac41f08160a4436a871e816314a404a863e808f05ec023404182d6059c02080dd0161022e044808b008502c60bf802e815b0f2405640af829e16d2056c0850845009621f8024805710fc015400d83fe0032055c479000102a61c08320814b0e041be40a3872616da050c3950b6d025608985b681270d4c2db408d822216da045c38d0b6d022616c85b6810b0b542db407f85a616da03bc35d0b6d01d61b085b680e711ec2db406b863616da034c3190b6d012e1028479033e012a000c0010b5d019e209851480cb1014049861a80c714a40e340618202068a02fc2690d4e068a01ec43f046e103c01e403586e600d2023c1ed008d016e0d182630d4d01660c0841080ab101404a861a80a7004c294404d878a196a025c27504de043411e403d807a11ac2158546808f10fc0e88649014a029c0a240438a5209ca01fc46f0e06116201ec57908d500e609081fd006e06e413c827f09ba1b0c09e40378b9e06e201ac0ed040100ce1b98304805708e40e880d108cd009611b81cf02e61192010c2ad0562102200fc3c5015d007606d808280330bec14582f8802f0fc4162401587ce048438f400f824a121a005c3fb0d9a028a004c18d083d000e1e4801680030024001800b00020fe432740018006002c1728441002a168439780010b4a088c3954001801e16dc239800101ee000c220800b05ca005439785a10b72006400e85a900fe04841b485ad08ae195414a857f06da08b4060401d8b7200542d0800f0b7a00662db8473000203dc0018221042216a403f85ad02420da200ac00b0006110400080eb001e16dc23980150b5201fc0f9805d0ada16b400e80190b4a1cb41b386a1045a091c02c818d023a086a00cc5b9001e00542d485b708e60004075805d00fe07cc0048293003100762dc800f002a16a42db8473000203ac02e807f0ada16b40f9800300120a4c10785a500330484337863300b213940c48187046a151424a851b06220dcc1c482b7059d005600184990b6e000407581f7001216f41e482af08e6000c10a820b04ba1cf42d6400f800216e4001800b00120d7c18c80e708ee0b5422680510b8a180c1c781dd07ba037c17a8277001e16a4010866f09c617341cb83a6801f00240de823e801716d40058003001e1684128836500d1003e2da82510b6a000402f80eb016a0074004800b0786000c1fc824b08ee0b542268423083607742d38287030a04740b080150b52089432c84e5092201a424984fd065e0d5412b80bd056608b4050870a801716d400180090002092c00e800b001e00542d4815700ca00dc1c0847705aa008432c84dd09ca12442fc85df09fa00642d08365072a0e3c071836d04ae06141e48421081611ac1868350803316d400a85a9003a092c0018157006e002423b82d50042003c2dc8001061a00ca00ac5b504a200ac2da400f8b6a007400180090002092c00a85a902ae11dc16a8021001e00dc32c400f8002002400185b5001608b411885ad002a16a4125815708ee0b5400785a1061a13942ef80210b6a16a40328607000e183413b82a4801f11dc012400b8b6a00742dc800300120a4c0008307001611b423985b705aa0b6c00f802b0b52008403280370cb2137427284e3092205ec29684b90bbe136427e86690cbe0aec1978281006616841a880f90b4a003c07182550b460db4180807b003216b40d2810903a20c9c1cc40198bae0f7432a815f00320322007c04d0112) (q (ReplayFast.packedGroup 4 0x16ec2d4822d0a5208ec01885ad0156004c0c880170b6616840ee82190b4a00142dc8009878a0fe4388400580ba06941cb8121078206e4002804709b9001e00185a9000200440058597001a169400d822d048614a4120823b006216b40128021012a01cc05882170b420224051805d01420db4183806906fe16cc1588291000e104403d807d001204ec1df803d0912007c1df85b9072e003c20f85670d1900260b280088043169401083450b42085c07f810b0e3204a4033402180620082012c23b0b4a14a4018822d065e00841978433047616b42948243045a01dc04982b3004a18942bd85f908ca102c03980890d290096236808907e600241ed848c804316b40f581a5086611bc312857b02f617e401581cf004a11941e9802709ad006e2d4800d0b4a071c2cb801b042e168401081c7004700740398272800f008402e81eb034a0a4418285370a66139c24b84a70372047409d8139077e001c01e82a1053e021c01d82b501ca01b2010c3110069006e00e826c802b01cc00a401988da11bc00ac3c50112108421183d700b10036006804d0b7100362d481ff0b2e005400d8021038e006403c846d07ce0e5c0ff8373001a19442bd852d0bf20c141da8712804308b401f401b8b52048403983e7073a056c22080b70032090c294823b04ca) (ReplayFast.packedGroup 3 0x10022002c2cb80030b5200142da80af001a001c11d85ad034a14a400480ab002616e40c885b3072e0f0413d85a1001e07a42d280370ae60864200811d0081001e2d4823b0b5a069429485bb03d6014c2d98317002a16e41cb83c104f600dc08e813b002e0cbc0034015878a005400c813b023a1202006c00d0b76071c03c85a90b2e19cc01140178b660efc2dc839704f6003c2d284c70b76001c19e834b016e085c2d0400f83ce048401b400783d610e42d983bf0b720e5c224827b073e1afc01b82dd05be0f7c0a4400580060004008800b0b2e001c2dd8005001b071c00e80ab04e500260558008800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1450111 : (runProg 5 (evenMask 217) (s1450111,get4 s1450111 0) p1450111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h60 h81 h84 h91 h92 h120 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1450111 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1519,(R u120 Z2794 120),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u91 Z525 91),Z1732,Z3318,(R u91 Z525 91)⟩,⟨Z790,(R (R u43 Z2193 43) u59 59),Z3620,Z790⟩,⟨(R u71 Z1175 71),Z2435,Z3876,(R u71 Z1175 71)⟩⟩,⟨⟨Z293,Z1545,(R u120 Z2910 120),Z293⟩,⟨Z599,Z1843,Z3386,Z599⟩,⟨Z882,(R (R Z2270 u107 107) u124 124),Z3707,Z882⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z2562 u58 58),(R (R Z3977 u60 60) u124 124),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1584 91),Z3158,(R u71 Z362 71)⟩,⟨Z684,(R u101 Z1936 101),Z3449,Z684⟩,⟨(R (R u84 Z1022 84) u92 92),Z2343,Z3760,(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u51 Z2650 51),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z454,Z1632,(R u63 Z3231 63),Z454⟩,⟨(R u71 Z751 71),(R u57 (R u43 Z2076 43) 57),Z3566,(R u71 Z751 71)⟩,⟨Z1113,Z2368,Z3805,Z1113⟩,⟨Z1502,Z2760,Z1502,Z1502⟩⟩⟩,⟨⟨⟨Z156,Z1532,Z2804,Z156⟩,⟨Z569,Z1752,Z3323,Z569⟩,⟨Z797,(R u43 Z2224 43),Z3654,Z797⟩,⟨Z1196,Z2460,Z3880,Z1196⟩⟩,⟨⟨(R u71 Z320 71),Z1551,(R u57 Z2925 57),(R u71 Z320 71)⟩,⟨(R Z621 u5 5),(R Z1869 u99 99),Z3403,(R Z621 u5 5)⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z2291 37),Z3713,(R u84 (R u81 Z891 81) 84)⟩,⟨(R u57 Z1254 57),(R (R Z2588 u113 113) u122 122),(R (R Z4031 u60 60) u124 124),(R u57 Z1254 57)⟩⟩,⟨⟨Z386,(R Z1603 u127 127),(R Z3183 u58 58),Z386⟩,⟨Z702,Z1957,Z3469,Z702⟩,⟨(R (R Z1046 u5 5) u17 17),Z2347,Z3764,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1406,(R u120 (R u84 Z2692 84) 120),Z1406,Z1406⟩⟩,⟨⟨Z459,Z1641,(R u63 (R Z3236 u59 59) 63),Z459⟩,⟨Z764,(R Z2138 u58 58),Z3581,Z764⟩,⟨Z1127,Z2374,Z3833,Z1127⟩,⟨Z1506,Z2772,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1536,(R (R (R Z2858 u103 103) u115 115) u127 127),(R u84 Z184 84)⟩,⟨Z574,(R u51 (R u43 Z1773 43) 51),Z3333,Z574⟩,⟨Z803,(R u43 Z2230 43),Z3663,Z803⟩,⟨(R u84 Z1213 84),Z2483,Z3884,(R u84 Z1213 84)⟩⟩,⟨⟨Z334,(R u63 Z1557 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z334⟩,⟨Z641,(R u101 Z1901 101),Z3430,Z641⟩,⟨(R u84 Z903 84),Z2330,Z3719,(R u84 Z903 84)⟩,⟨Z1296,(R Z2593 u122 122),Z4105,Z1296⟩⟩,⟨⟨Z440,Z1612,(R (R Z3206 u122 122) u125 125),Z440⟩,⟨(R u7 Z720 7),(R (R Z2035 u39 39) u56 56),Z3503,(R u7 Z720 7)⟩,⟨Z1058,Z2353,Z3780,Z1058⟩,⟨Z1470,(R u37 Z2710 37),Z1470,Z1470⟩⟩,⟨⟨Z482,(R Z1655 u92 92),(R u63 Z3268 63),Z482⟩,⟨Z773,(R Z2143 u58 58),Z3589,Z773⟩,⟨(R u7 Z1139 7),(R u63 Z2385 63),Z3841,(R u7 Z1139 7)⟩,⟨Z1511,(R u120 Z2781 120),Z1511,Z1511⟩⟩⟩,⟨⟨⟨Z247,Z1541,(R u120 Z2901 120),Z247⟩,⟨(R Z593 u92 92),Z1837,Z3351,(R Z593 u92 92)⟩,⟨(R u81 (R u65 Z843 65) 81),Z2260,Z3670,(R u81 (R u65 Z843 65) 81)⟩,⟨Z1222,(R u57 Z2493 57),Z3958,Z1222⟩⟩,⟨⟨(R u7 Z342 7),(R u63 Z1569 63),(R u57 Z3112 57),(R u7 Z342 7)⟩,⟨Z659,(R u37 Z1908 37),Z3437,Z659⟩,⟨(R (R u84 (R Z1017 u83 83) 84) u92 92),Z2336,Z3746,(R (R u84 (R Z1017 u83 83) 84) u92 92)⟩,⟨(R Z1313 u58 58),(R (R u51 Z2618 51) u59 59),(R (R Z4155 u60 60) u124 124),(R Z1313 u58 58)⟩⟩,⟨⟨Z450,Z1628,(R u63 Z3213 63),Z450⟩,⟨(R u71 Z733 71),(R u120 Z2057 120),Z3531,(R u71 Z733 71)⟩,⟨(R Z1073 u69 69),Z2362,Z3786,(R Z1073 u69 69)⟩,⟨(R (R Z1498 u89 89) u125 125),(R u101 Z2736 101),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨Z493,Z1724,(R u120 Z3305 120),Z493⟩,⟨Z778,(R (R Z2166 u105 105) u122 122),Z3614,Z778⟩,⟨(R u71 Z1158 71),(R u63 (R u43 Z2401 43) 63),Z3868,(R u71 Z1158 71)⟩,⟨Z1515,(R u120 Z2790 120),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z1527,(R u120 Z2795 120),(R u1 Z45 1)⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R Z1737 u33 33),Z3319,(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z791,(R (R u43 Z2194 43) u59 59),Z3635,Z791⟩,⟨(R Z1177 u83 83),Z2456,Z3877,(R Z1177 u83 83)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1546,(R u120 Z2911 120),(R (R Z298 u66 66) u69 69)⟩,⟨Z600,(R Z1865 u99 99),Z3388,Z600⟩,⟨Z883,(R (R Z2274 u107 107) u124 124),Z3708,Z883⟩,⟨(R u120 Z1228 120),(R Z2563 u58 58),Z4001,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z366 71),(R u91 Z1585 91),(R Z3179 u58 58),(R u71 Z366 71)⟩,⟨Z695,(R u101 Z1937 101),Z3456,Z695⟩,⟨Z1023,Z2344,Z3761,Z1023⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u120 Z2685 120),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z455,Z1634,(R u63 (R Z3232 u59 59) 63),Z455⟩,⟨Z758,(R u57 (R u43 Z2080 43) 57),Z3568,Z758⟩,⟨Z1119,Z2369,Z3810,Z1119⟩,⟨Z1503,Z2762,Z1503,Z1503⟩⟩⟩,⟨⟨⟨Z159,Z1533,Z2806,Z159⟩,⟨Z571,Z1755,Z3324,Z571⟩,⟨Z798,(R u43 Z2225 43),Z3656,Z798⟩,⟨(R (R Z1205 u20 20) u56 56),Z2461,Z3881,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z1552,(R u57 Z2926 57),(R u71 Z321 71)⟩,⟨(R Z625 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3424,(R Z625 u5 5)⟩,⟨(R u84 (R u81 Z892 81) 84),(R u101 Z2311 101),Z3715,(R u84 (R u81 Z892 81) 84)⟩,⟨Z1288,(R (R Z2589 u113 113) u122 122),Z4050,Z1288⟩⟩,⟨⟨(R u1 Z389 1),Z1606,(R Z3184 u58 58),(R u1 Z389 1)⟩,⟨Z705,Z2011,Z3488,Z705⟩,⟨(R u81 Z1050 81),Z2348,Z3775,(R u81 Z1050 81)⟩,⟨(R (R (R Z1418 u20 20) u27 27) u60 60),Z2700,(R (R (R Z1418 u20 20) u27 27) u60 60),(R (R (R Z1418 u20 20) u27 27) u60 60)⟩⟩,⟨⟨Z460,Z1647,(R u63 (R Z3237 u59 59) 63),Z460⟩,⟨Z770,(R Z2140 u58 58),Z3582,Z770⟩,⟨Z1128,Z2375,Z3835,Z1128⟩,⟨Z1507,Z2773,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1537,(R u120 Z2896 120),(R u84 Z186 84)⟩,⟨Z577,Z1818,Z3337,Z577⟩,⟨Z804,(R u43 Z2232 43),Z3665,Z804⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2485,Z3885,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R u63 Z1562 63),(R u63 (R u57 Z3106 57) 63),(R u7 Z337 7)⟩,⟨(R (R Z646 u69 69) u73 73),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3432,(R (R Z646 u69 69) u73 73)⟩,⟨(R u84 Z905 84),Z2332,Z3721,(R u84 Z905 84)⟩,⟨Z1302,(R u51 Z2595 51),(R (R Z4111 u60 60) u124 124),Z1302⟩⟩,⟨⟨Z443,Z1616,(R (R Z3207 u122 122) u125 125),Z443⟩,⟨(R u7 Z722 7),(R u120 Z2051 120),Z3505,(R u7 Z722 7)⟩,⟨(R u81 Z1060 81),Z2356,Z3782,(R u81 Z1060 81)⟩,⟨Z1471,(R u37 Z2716 37),Z1471,Z1471⟩⟩,⟨⟨Z485,(R Z1657 u92 92),(R u63 Z3274 63),Z485⟩,⟨Z774,Z2156,Z3591,Z774⟩,⟨(R u7 Z1145 7),(R u63 (R u43 Z2388 43) 63),Z3854,(R u7 Z1145 7)⟩,⟨Z1512,(R u120 Z2783 120),Z1512,Z1512⟩⟩⟩,⟨⟨⟨Z261,Z1542,(R u120 Z2906 120),Z261⟩,⟨(R Z596 u92 92),Z1839,Z3382,(R Z596 u92 92)⟩,⟨(R (R (R (R u81 Z859 81) u83 83) u89 89) u113 113),Z2262,Z3689,(R (R (R (R u81 Z859 81) u83 83) u89 89) u113 113)⟩,⟨(R u120 Z1224 120),(R u57 (R u51 Z2499 51) 57),Z3961,(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z343 7),(R u91 Z1580 91),(R u63 (R u57 Z3116 57) 63),(R u7 Z343 7)⟩,⟨Z673,(R u37 Z1910 37),Z3439,Z673⟩,⟨(R (R u84 (R Z1018 u83 83) 84) u92 92),Z2339,Z3756,(R (R u84 (R Z1018 u83 83) 84) u92 92)⟩,⟨(R Z1314 u58 58),(R (R u51 Z2619 51) u59 59),(R (R Z4165 u60 60) u124 124),(R Z1314 u58 58)⟩⟩,⟨⟨Z451,Z1629,(R u63 Z3214 63),Z451⟩,⟨(R u71 Z736 71),(R u57 (R u43 Z2067 43) 57),Z3550,(R u71 Z736 71)⟩,⟨Z1076,Z2365,Z3787,Z1076⟩,⟨(R (R Z1499 u89 89) u125 125),(R u101 Z2742 101),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u43 Z497 43),Z1726,(R u120 Z3310 120),(R u43 Z497 43)⟩,⟨Z780,(R (R Z2167 u105 105) u122 122),Z3615,Z780⟩,⟨(R u71 Z1163 71),Z2412,Z3873,(R u71 Z1163 71)⟩,⟨Z1516,(R u120 Z2791 120),Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨Z61,Z1530,Z2798,Z61⟩,⟨Z546,Z1749,Z3321,Z546⟩,⟨Z795,(R (R u43 Z2195 43) u59 59),Z3652,Z795⟩,⟨Z1182,Z2458,Z3878,Z1182⟩⟩,⟨⟨(R u7 Z314 7),Z1547,(R u57 Z2923 57),(R u7 Z314 7)⟩,⟨Z602,(R Z1866 u99 99),Z3390,Z602⟩,⟨Z884,(R u37 Z2278 37),Z3710,Z884⟩,⟨(R u57 Z1242 57),(R Z2565 u58 58),(R (R Z4014 u60 60) u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z367 71),(R u91 Z1590 91),(R Z3180 u58 58),(R u71 Z367 71)⟩,⟨Z697,(R u101 Z1939 101),Z3458,Z697⟩,⟨Z1025,Z2345,Z3762,Z1025⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u120 (R u84 Z2686 84) 120),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z456,Z1635,(R u63 (R Z3233 u59 59) 63),Z456⟩,⟨Z759,Z2117,Z3569,Z759⟩,⟨Z1120,Z2371,Z3823,Z1120⟩,⟨Z1504,Z2770,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z1534,(R u63 (R u51 Z2817 51) 63),(R (R Z162 u3 3) u20 20)⟩,⟨Z572,(R (R Z1760 u66 66) u97 97),Z3328,Z572⟩,⟨Z801,(R u43 Z2227 43),Z3658,Z801⟩,⟨(R u84 Z1209 84),Z2479,Z3882,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1553,(R u57 Z2927 57),(R u71 Z330 71)⟩,⟨Z628,(R u101 Z1891 101),Z3425,Z628⟩,⟨(R u84 (R u81 Z894 81) 84),(R (R Z2325 u105 105) u125 125),Z3716,(R u84 (R u81 Z894 81) 84)⟩,⟨Z1290,(R (R Z2591 u113 113) u122 122),(R (R Z4062 u60 60) u124 124),Z1290⟩⟩,⟨⟨(R u1 Z398 1),Z1607,Z3198,(R u1 Z398 1)⟩,⟨(R u7 Z714 7),Z2029,Z3500,(R u7 Z714 7)⟩,⟨Z1051,Z2349,Z3776,Z1051⟩,⟨Z1447,(R u37 Z2703 37),Z1447,Z1447⟩⟩,⟨⟨Z478,(R Z1653 u92 92),Z3264,Z478⟩,⟨Z771,(R Z2141 u58 58),Z3585,Z771⟩,⟨(R u7 Z1132 7),Z2382,Z3837,(R u7 Z1132 7)⟩,⟨Z1508,(R Z2776 u56 56),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1539,(R u120 Z2898 120),(R u84 Z187 84)⟩,⟨Z579,Z1819,Z3338,Z579⟩,⟨Z805,Z2236,Z3666,Z805⟩,⟨(R u84 Z1220 84),Z2487,Z3886,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u63 Z1563 63),(R u57 Z3110 57),(R u7 Z340 7)⟩,⟨Z652,(R u37 Z1906 37),Z3433,Z652⟩,⟨Z908,Z2333,Z3722,Z908⟩,⟨(R Z1310 u58 58),(R u51 Z2600 51),(R (R Z4137 u60 60) u124 124),(R Z1310 u58 58)⟩⟩,⟨⟨Z444,Z1626,(R Z3208 u125 125),Z444⟩,⟨(R u7 Z723 7),(R u120 Z2054 120),Z3521,(R u7 Z723 7)⟩,⟨(R u81 Z1062 81),Z2358,Z3783,(R u81 Z1062 81)⟩,⟨(R (R Z1495 u89 89) u125 125),Z2722,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z1658 u92 92),Z3280,(R (R Z488 u66 66) u73 73)⟩,⟨Z775,(R (R Z2164 u105 105) u122 122),Z3596,Z775⟩,⟨(R u7 Z1148 7),(R u63 Z2392 63),Z3861,(R u7 Z1148 7)⟩,⟨Z1513,Z2786,Z1513,Z1513⟩⟩⟩,⟨⟨⟨Z264,Z1543,(R u120 Z2908 120),Z264⟩,⟨(R Z597 u92 92),Z1840,Z3384,(R Z597 u92 92)⟩,⟨Z864,Z2264,Z3690,Z864⟩,⟨(R u84 Z1225 84),Z2541,Z3964,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z344 7),Z1581,(R u63 (R u57 Z3117 57) 63),(R u7 Z344 7)⟩,⟨Z675,(R u37 Z1911 37),Z3443,Z675⟩,⟨(R (R u84 (R Z1020 u83 83) 84) u92 92),Z2341,Z3758,(R (R u84 (R Z1020 u83 83) 84) u92 92)⟩,⟨Z1331,(R (R u51 Z2620 51) u59 59),Z1331,Z1331⟩⟩,⟨⟨Z452,Z1630,(R u63 Z3219 63),Z452⟩,⟨(R u71 Z739 71),(R u57 Z2070 57),Z3563,(R u71 Z739 71)⟩,⟨Z1089,Z2366,Z3789,Z1089⟩,⟨Z1500,Z2753,Z1500,Z1500⟩⟩,⟨⟨(R u43 Z500 43),Z1727,(R (R Z3313 u124 124) u127 127),(R u43 Z500 43)⟩,⟨Z785,(R u43 Z2183 43),Z3616,Z785⟩,⟨(R u71 Z1165 71),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3874,(R u71 Z1165 71)⟩,⟨Z1517,(R u120 Z2792 120),Z1517,Z1517⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1531,Z2799,Z141⟩,⟨Z568,Z1750,Z3322,Z568⟩,⟨Z796,Z2223,Z3653,Z796⟩,⟨Z1184,Z2459,Z3879,Z1184⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1550,(R u57 Z2924 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z605,(R Z1867 u99 99),Z3395,Z605⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 Z2285 37),Z3712,(R (R Z887 u17 17) u20 20)⟩,⟨(R u57 Z1245 57),(R Z2566 u58 58),Z4018,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1591 91),(R Z3181 u58 58),(R u71 Z368 71)⟩,⟨Z701,(R u101 Z1940 101),Z3467,Z701⟩,⟨Z1032,Z2346,Z3763,Z1032⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R u84 Z2689 84),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨Z457,Z1636,(R u63 (R Z3234 u59 59) 63),Z457⟩,⟨Z761,Z2135,Z3570,Z761⟩,⟨Z1124,Z2372,Z3830,Z1124⟩,⟨Z1505,Z2771,Z1505,Z1505⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z1535,(R u63 (R u51 Z2824 51) 63),(R (R Z164 u3 3) u20 20)⟩,⟨Z573,(R (R Z1761 u66 66) u97 97),Z3331,Z573⟩,⟨Z802,(R u43 Z2228 43),Z3661,Z802⟩,⟨Z1210,Z2482,Z3883,Z1210⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1556,(R u57 Z2928 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z635,(R u101 Z1892 101),Z3427,Z635⟩,⟨(R u84 Z901 84),Z2329,Z3718,(R u84 Z901 84)⟩,⟨Z1291,(R (R Z2592 u113 113) u122 122),(R (R Z4076 u60 60) u124 124),Z1291⟩⟩,⟨⟨Z410,Z1610,(R (R Z3205 u122 122) u125 125),Z410⟩,⟨(R u7 Z716 7),(R (R Z2034 u39 39) u56 56),Z3501,(R u7 Z716 7)⟩,⟨(R u81 Z1054 81),Z2351,Z3778,(R u81 Z1054 81)⟩,⟨Z1469,(R u37 Z2706 37),Z1469,Z1469⟩⟩,⟨⟨Z479,(R Z1654 u92 92),(R u63 Z3267 63),Z479⟩,⟨Z772,(R Z2142 u58 58),Z3586,Z772⟩,⟨(R u7 Z1135 7),(R u43 Z2383 43),Z3839,(R u7 Z1135 7)⟩,⟨Z1510,(R u120 Z2780 120),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1540,(R u120 Z2900 120),(R (R Z189 u66 66) u67 67)⟩,⟨Z581,Z1831,Z3339,Z581⟩,⟨Z808,Z2238,Z3668,Z808⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u57 (R u51 Z2490 51) 57),(R (R Z3957 u60 60) u124 124),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R u63 Z1568 63),(R u57 Z3111 57),(R u7 Z341 7)⟩,⟨Z653,(R u37 Z1907 37),Z3434,Z653⟩,⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u27 27),Z2335,Z3724,(R (R (R (R Z938 u3 3) u17 17) u20 20) u27 27)⟩,⟨(R Z1311 u58 58),(R (R u51 Z2615 51) u59 59),(R (R Z4150 u60 60) u124 124),(R Z1311 u58 58)⟩⟩,⟨⟨Z446,Z1627,(R (R Z3209 u122 122) u125 125),Z446⟩,⟨Z728,(R u120 Z2056 120),Z3524,Z728⟩,⟨(R u81 Z1067 81),Z2361,Z3784,(R u81 Z1067 81)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u101 Z2729 101),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z1712,(R u120 Z3304 120),(R (R Z491 u66 66) u73 73)⟩,⟨Z777,(R Z2165 u105 105),Z3613,Z777⟩,⟨(R u7 Z1149 7),(R u63 (R u43 Z2394 43) 63),Z3866,(R u7 Z1149 7)⟩,⟨Z1514,Z2788,Z1514,Z1514⟩⟩⟩,⟨⟨⟨Z287,Z1544,(R u120 Z2909 120),Z287⟩,⟨(R Z598 u92 92),Z1842,Z3385,(R Z598 u92 92)⟩,⟨Z881,Z2267,Z3696,Z881⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2560,Z3965,(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z360,Z1582,(R u63 (R u57 Z3118 57) 63),Z360⟩,⟨Z678,(R u37 Z1913 37),Z3445,Z678⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u92 92),Z2342,Z3759,(R (R u84 (R Z1021 u83 83) 84) u92 92)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2647,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z453,Z1631,(R u63 Z3225 63),Z453⟩,⟨(R u71 Z740 71),(R u57 Z2074 57),Z3564,(R u71 Z740 71)⟩,⟨Z1102,Z2367,Z3791,Z1102⟩,⟨Z1501,Z2758,Z1501,Z1501⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z1728,Z3317,(R (R Z514 u3 3) u27 27)⟩,⟨Z787,(R (R u43 Z2191 43) u59 59),Z3619,Z787⟩,⟨(R u71 Z1169 71),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3875,(R u71 Z1169 71)⟩,⟨Z1518,(R u120 Z2793 120),Z1518,Z1518⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1450111 ok1450111)
