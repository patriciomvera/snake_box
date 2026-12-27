import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1860357 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 125907840344261) (lf 9150634525732254580904)) (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 14027432137) (lf 16712130791)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 9076653869361651826838) (lf 136903762043081) (lf 3162383)) (node (lf 1318945) (lf 1564735) (lf 15504023779) (lf 3408249))) (node (node (node (lf 10000375941) (lf 102265856147496) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929608) (lf 99135164195684672269221896) (lf 1941709)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 12544200349672429617172) (lf 136905708339384)) (node (node (lf 101715631349909) (lf 17047486590) (lf 101715631349909) (lf 101715631349909)) (lf 106115288604825) (lf 14967087323) (lf 3457321)) (node (lf 106113677861009) (lf 106115691372719) (lf 1044961022799544484) (lf 10469212167))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 1540282755513507862) (lf 16779149532)) (node (lf 120409073885339) (lf 9224227824150620029098) (lf 123709890928797) (lf 3440955)) (node (lf 12013887651) (lf 1581121) (lf 9076870068535266164902) (lf 14228185172))) (node (node (node (lf 9887797121270329483268) (lf 12080242740) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 24741897609229) (lf 15906480325) (lf 2023635)) (node (node (lf 1237015) (lf 15034024008) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 48934106603545) (lf 1148555360443678910)) (node (lf 103914386137229) (lf 106115557187741) (lf 140202699579551) (lf 3539285)) (node (lf 125905692598437) (lf 869299194305118368) (lf 128108608659625) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 10469629980) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 117111747289221) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 136351656640566) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 123709085524113) (lf 17114783959)) (node (node (lf 10330573015638421454868) (lf 125358553464916) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 101717107974297) (lf 123709622493337) (lf 3408153)) (node (lf 35736342732817) (lf 69823350956091) (lf 15504007331) (lf 3506553))) (node (node (node (lf 13221798021) (lf 11274936360) (lf 13221798021) (lf 13221798021)) (lf 128104447402149) (lf 114912455614661) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 12885549120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 121510330785941) (lf 2089211)) (node (node (lf 101715631349897) (lf 136354877866086) (lf 101715631349897) (lf 101715631349897)) (lf 7084382990303170461848) (lf 14967070875) (lf 3391797)) (node (lf 7084274890716363292816) (lf 140200686117023) (lf 1612349146718330950) (lf 12080021511))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 1925325) (lf 16040927409)) (node (node (lf 99516339658901) (lf 1835203) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 119311441748119) (lf 15839494332)) (node (lf 981886983952621714) (lf 1548349) (lf 14832804045) (lf 3408193)) (node (lf 29140078370853) (lf 70922862469153) (lf 57731273498697) (lf 15301640199))) (node (node (node (lf 112711552966797) (lf 15033860148) (lf 112711552966797) (lf 112711552966797)) (lf 103915460010125) (lf 15906480269) (lf 2056371)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 66526426865737) (lf 70927023808577)) (node (lf 2214846491) (lf 103916399599773) (lf 123710025212121) (lf 3539287)) (node (lf 99517413499013) (lf 1614019) (lf 136904835915977) (lf 13892780056)))) (node (node (node (node (lf 1597587) (lf 15033663516) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 8412670172895966150788) (lf 15906726117)) (node (node (lf 11879456905) (lf 109963645616186) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 14430150867) (lf 16577650871)) (node (node (lf 88520954929301) (lf 15034138710) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297257) (lf 136904298930377) (lf 3522841)) (node (lf 123705863954589) (lf 69823350956063) (lf 13134568226422339960868) (lf 3416479))) (node (node (node (lf 319495) (lf 15033761832) (lf 319495) (lf 319495)) (lf 101716705222821) (lf 119311039013061) (lf 69826438291503)) (node (node (lf 15944596496389) (lf 15033958464) (lf 15944596496389) (lf 15944596496389)) (lf 11879653521) (lf 121510330671253) (lf 17114816747)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 51132995575837) (lf 3359031)) (node (lf 1335331) (lf 140200551866543) (lf 128108608643271) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 126455380754476) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649251) (lf 1925315) (lf 15638077617)) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (lf 101716973740197) (lf 8191327264458147414166) (lf 69826438225983)) (node (lf 51129505521691) (lf 33539064504365) (lf 1826911) (lf 3342661)) (node (lf 55528894341157) (lf 11806492703664705503264) (lf 57731273269289) (lf 16644104312))) (node (node (node (lf 647199) (lf 139650057355316) (lf 647199) (lf 647199)) (lf 8707655931444491223180) (lf 778319) (lf 1126035161941164210)) (node (node (lf 100615985504407) (lf 14362992726) (lf 100615985504407) (lf 100615985504407)) (lf 170427993604118) (lf 12691900403601495359512) (lf 3252619)) (node (lf 12819112095) (lf 12953559221) (lf 123709890961617) (lf 3391845)) (node (lf 8412526040113757855906) (lf 1613893) (lf 15638241449) (lf 125354526933016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139648446742556) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 8486430125394151096454) (lf 15906726061)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 14430134419) (lf 136905775456441)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184565) (lf 9150593986187843240136) (lf 3506467)) (node (lf 123705863938201) (lf 106115691405495) (lf 130307766132901) (lf 3506559))) (node (node (node (lf 1368199) (lf 139649252048936) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 990909030104334484) (lf 16846119099)) (node (lf 32437673631771) (lf 1414164371881812010) (lf 14832853205) (lf 3506487)) (node (lf 12013838499) (lf 7084410014100092207262) (lf 9076870068535266394310) (lf 647175))) (node (node (node (lf 7379382255801213173892) (lf 102266661453876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 14027432133) (lf 130857454665904)) (node (node (lf 117110136283269) (lf 13422420040) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 9076798001593970114710) (lf 14093889002892771967038)) (node (lf 103914654638235) (lf 35738221912093) (lf 140202833862871) (lf 3539273)) (node (lf 99517413499043) (lf 106115691389105) (lf 66527500509225) (lf 94568200896536))) (node (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 1827023) (lf 827477)) (node (node (lf 6715326495144419672198) (lf 15302516836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010591510958326464662) (lf 119311441764505) (lf 3482023)) (node (lf 14966579355) (lf 12685058221) (lf 1013431976714764448) (lf 3539303)) (node (lf 8412526040113757855876) (lf 46734143692805) (lf 16712016073) (lf 92369446043676))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 125908377215173) (lf 7449960491)) (node (node (lf 1433759) (lf 15033876534) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 15101206733) (lf 16712130775)) (node (node (lf 18143619768341) (lf 17047347326) (lf 18143619768341) (lf 18143619768341)) (lf 9076653868811560468630) (lf 136903762043033) (lf 3211535)) (node (lf 35736342749213) (lf 35738356244535) (lf 15772459235) (lf 3424633))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331913224) (lf 99135754491495030974873608) (lf 1941677)) (node (node (lf 10403094675) (lf 139650460008506) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 121510599237843) (lf 136905708208312)) (node (node (lf 119307817394325) (lf 126459138850916) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184553) (lf 16846135515) (lf 3506473)) (node (lf 123705863905425) (lf 106115691372703) (lf 1062975421309026468) (lf 10470088732))) (node (node (node (lf 40134925950981) (lf 13087637548) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 1695949) (lf 16040960233)) (node (node (lf 99516339626131) (lf 14228676692) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 1540279456911376406) (lf 16779149500)) (node (lf 837756402579759250) (lf 9224227824150620029082) (lf 15101305037) (lf 3522875)) (node (lf 8338730055520019054755) (lf 70922862583869) (lf 9076870067985174806694) (lf 14362402902))) (node (node (node (lf 112709673787525) (lf 13893009460) (lf 112709673787525) (lf 112709673787525)) (lf 59927477755949) (lf 13758931085) (lf 2023603)) (node (node (lf 30238247673875) (lf 125357748158536) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571348) (lf 66526426882121) (lf 1148555360443547838)) (node (lf 8117288054694580748428) (lf 12953559227) (lf 8265145767599913156766) (lf 3359063)) (node (lf 99517145063557) (lf 869299194036617376) (lf 16712016103) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 13892812828) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 125908377182341) (lf 16040943787)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 14027399313) (lf 17114783927)) (node (node (lf 10330573011789929414664) (lf 126458065109076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614297269) (lf 136903762026697) (lf 3424537)) (node (lf 35736342700049) (lf 35738356211759) (lf 15772442787) (lf 3539321))) (node (node (node (lf 1105927) (lf 13892911144) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 119310502125765) (lf 130307497500845)) (node (node (lf 1220629) (lf 13893107776) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 121510599237829) (lf 2056427)) (node (node (lf 119309428072601) (lf 139653412798566) (lf 119309428072601) (lf 119309428072601)) (lf 9150449853405433594024) (lf 14698569883) (lf 3473717)) (node (lf 8265006124671624773784) (lf 105015911309487) (lf 1612349146718330918) (lf 12080701492))) (node (node (node (lf 92918464454789) (lf 117659287601196) (lf 92918464454789) (lf 92918464454789)) (lf 102816082665643) (lf 1794255) (lf 15906709713)) (node (node (lf 117108525703317) (lf 15301640259) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 122610110881991) (lf 2089087)) (node (lf 1286173) (lf 35738222026805) (lf 14832803997) (lf 3440961)) (node (lf 24741763391493) (lf 11806208975238779502624) (lf 57731273498665) (lf 15301927012))) (node (node (node (lf 774704907479523460) (lf 125356405981236) (lf 774704907479523460) (lf 774704907479523460)) (lf 130304812884133) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 87421443301523) (lf 14227767375) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 48933972287513) (lf 211114890608760)) (node (lf 4228112407) (lf 12685107373) (lf 123710025212113) (lf 3227993)) (node (lf 125906229502117) (lf 1630403) (lf 136904835915945) (lf 116558433779736)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 56630687899719) (lf 1941739)) (node (node (lf 14026940553) (lf 12482895930) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 14698586323) (lf 2039929)) (node (node (lf 84122774184073) (lf 125358687682646) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297241) (lf 123709622395033) (lf 3391773)) (node (lf 106113677910169) (lf 34638576148511) (lf 130307497681093) (lf 3359103))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 128104984289445) (lf 8560262142083443769540) (lf 16040943847)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 990910679573217476) (lf 17114816731)) (node (lf 7969822190145161576584) (lf 1531963) (lf 123709890978005) (lf 3408183)) (node (lf 1306066984232058915) (lf 140200551866527) (lf 131407277777095) (lf 1597447))) (node (node (node (lf 110512261177481) (lf 136350985551916) (lf 110512261177481) (lf 110512261177481)) (lf 837765199746654370) (lf 1925339) (lf 130857723298000)) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (lf 103915996995749) (lf 9076798002144061571222) (lf 1720445434923434078)) (node (lf 85835946946058649289785356) (lf 33539064438813) (lf 12913148743045081579550) (lf 3375433)) (node (lf 95119098552483) (lf 11806492703664571285536) (lf 66527500738633) (lf 17046683655))) (node (node (node (lf 647215) (lf 102266795671606) (lf 647215) (lf 647215)) (lf 8707709976289488486540) (lf 909391) (lf 991333)) (node (node (lf 118209782161559) (lf 1835087) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 123709622509781) (lf 3326211)) (node (lf 14966595743) (lf 12953559213) (lf 123709890961569) (lf 3359079)) (node (lf 8412490009117514285188) (lf 55530505183301) (lf 136904835899593) (lf 126454038577176)))) (node (node (node (node (lf 10000343173) (lf 94569274638376) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 8486466157489704943750) (lf 1941733)) (node (node (lf 7674638256168252833928) (lf 15033909306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 14698569875) (lf 136905775325369)) (node (node (lf 101715631349911) (lf 15302656100) (lf 101715631349911) (lf 101715631349911)) (lf 101716973658265) (lf 8265118743802991411352) (lf 3375401)) (node (lf 106113677893777) (lf 106115691405487) (lf 130307497435301) (lf 3539327))) (node (node (node (lf 1630343) (lf 98967589650476) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 647245) (lf 16040911023)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 12148170915) (lf 990910679573102740) (lf 16846266557)) (node (lf 32437539397651) (lf 1414164371881811994) (lf 14832853149) (lf 3522871)) (node (lf 15235063971) (lf 9371810785588751483038) (lf 9076870068535266394278) (lf 1105999))) (node (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 14832771277) (lf 129757943038128)) (node (node (lf 6641530511650192507012) (lf 13893173320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447573) (lf 1777753) (lf 1720444884026638398)) (node (lf 103914386186389) (lf 33538661785629) (lf 140202833862815) (lf 3195211)) (node (lf 125905692565667) (lf 106115557171377) (lf 15638257893) (lf 98966247473176))) (node (node (node (lf 1433745) (lf 12214460470) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 1958095) (lf 827445)) (node (node (lf 7895918115861830975622) (lf 15436734566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651925158) (lf 123709622509769) (lf 3522821)) (node (lf 12819095703) (lf 12685058205) (lf 1013431976714698912) (lf 3482023)) (node (lf 1368103) (lf 46734412128261) (lf 16712016041) (lf 94568469331996))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 117111478853765) (lf 16040960235)) (node (node (lf 1695903) (lf 125356540198966) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 14027432081) (lf 16712130743)) (node (node (lf 18143619751945) (lf 117661971955796) (lf 18143619751945) (lf 18143619751945)) (lf 106115288719541) (lf 123709622493385) (lf 3244303)) (node (lf 18143888220177) (lf 35738356244527) (lf 15369789603) (lf 3449251))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 99135754527523827993837576) (lf 15906480301)) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 119311307530389) (lf 1121531562716496056)) (node (node (lf 101715094446217) (lf 136354743648356) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184537) (lf 14832853147) (lf 3522857)) (node (lf 123708011454617) (lf 140200686117047) (lf 1062977070777794724) (lf 11275395112))) (node (node (node (lf 22541666230281) (lf 109962706092076) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 1679555) (lf 16040960209)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 12617996333166656798742) (lf 16779018428)) (node (lf 981871590655615122) (lf 9224218816401005428890) (lf 123709890863261) (lf 3350935)) (node (lf 1351717) (lf 70922862583857) (lf 1908841) (lf 1835015))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 103915728511141) (lf 15906611405) (lf 2056419)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 48934106505241) (lf 1148555359906676926)) (node (lf 8117414157133615939724) (lf 103916399665325) (lf 9371954918371161129118) (lf 3473751)) (node (lf 125906229469349) (lf 869298094524989600) (lf 15638257865) (lf 109961363914776)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 7822338331541218279556) (lf 9224444023324234498218)) (node (node (lf 3288473609) (lf 105565599039546) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 15101206673) (lf 16577781975)) (node (node (lf 10330573015638421454856) (lf 136353669906516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 136902151184567) (lf 119311307448473) (lf 3473689)) (node (lf 10625473221738958618640) (lf 69823350956087) (lf 8634112179769926238370) (lf 3187075))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 128104984289447) (lf 128106595147973) (lf 15906480301)) (node (node (lf 15944596496403) (lf 116561118134336) (lf 15944596496403) (lf 15944596496403)) (lf 11879686289) (lf 121510599237781) (lf 2056411)) (node (node (lf 6789122479188201341064) (lf 139654620758136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594008) (lf 9224371956933029675162) (lf 3506485)) (node (lf 8265006124671624773776) (lf 105015911309471) (lf 1612345848116068390) (lf 12214919222))) (node (node (node (lf 92919001325701) (lf 15033794604) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 1925327) (lf 15906709681)) (node (node (lf 99516071190661) (lf 15302418532) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 122610110881943) (lf 70927023726687)) (node (lf 18143888236565) (lf 35738222026797) (lf 14832738461) (lf 3522881)) (node (lf 55528357437477) (lf 11806492703664705601584) (lf 66527500755017) (lf 15436144742))) (node (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739076749) (lf 663631) (lf 1859763)) (node (node (lf 100615582834835) (lf 14228774996) (lf 100615582834835) (lf 100615582834835)) (lf 170428463505446) (lf 66526426865689) (lf 3195139)) (node (lf 10805829787) (lf 12685107357) (lf 123710025212065) (lf 3211615)) (node (lf 125906229436549) (lf 1728707) (lf 16712016101) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 127008023060679) (lf 15906726061)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 35737416605737) (lf 14295916691) (lf 1693423836756508760)) (node (node (lf 101715094462613) (lf 126458199326806) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703145) (lf 136904298930329) (lf 3522845)) (node (lf 123705863954585) (lf 69823216705591) (lf 125909316706469) (lf 3383707))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 101716168319113) (lf 7969930299079227113608) (lf 17114718443)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 990910679573217428) (lf 17114816699)) (node (lf 7969822190145161560200) (lf 34638576050203) (lf 15101305051) (lf 3424567)) (node (lf 11208532131) (lf 140200551833775) (lf 131407277777063) (lf 1597575))) (node (node (node (lf 110512261243017) (lf 139649520484396) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 130857723297968)) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (lf 103915996995733) (lf 9076770979996205891734) (lf 1720445434923434046)) (node (lf 85837127663781805736280084) (lf 35738221977645) (lf 123710025195735) (lf 3457353)) (node (lf 99517145063587) (lf 106115691421881) (lf 66527500738601) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 105565330604086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 1712335) (lf 991317)) (node (node (lf 118209782145171) (lf 1835215) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 119311441764553) (lf 3391749)) (node (lf 10671579287) (lf 12953559197) (lf 123709622460577) (lf 3457383)) (node (lf 8412526037914533249156) (lf 42336097181701) (lf 136904835899561) (lf 136349643374616)))) (node (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 1646665) (lf 15906676941)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 8043744303020015894674) (lf 136904835801273)) (node (node (lf 119307280507017) (lf 15436873830) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280873) (lf 9150562459341049888920) (lf 3408169)) (node (lf 123705863938193) (lf 106115691405471) (lf 1062977070778040516) (lf 3244417))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 745551) (lf 17114718383)) (node (node (lf 46732801187861) (lf 647235) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 1761367) (lf 16846135485)) (node (lf 50031738724379) (lf 105016045559979) (lf 123709890928845) (lf 3359035)) (node (lf 11476983971) (lf 9371810785588483047582) (lf 8781695141208057757862) (lf 1695879))) (node (node (node (lf 24740957921293) (lf 13087703092) (lf 24740957921293) (lf 24740957921293)) (lf 26941055131685) (lf 15906513101) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973625493) (lf 48934106603593) (lf 140203773386943)) (node (lf 121506572230805) (lf 106115557187765) (lf 140202699612375) (lf 3178833)) (node (lf 125906229436579) (lf 106115557171361) (lf 136904835916005) (lf 100065759117336))) (node (node (node (lf 1695889) (lf 13893025846) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 1712209) (lf 696373)) (node (node (lf 7896026205551489900678) (lf 16643981391) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9076653869361651925142) (lf 136904298930391) (lf 3547567)) (node (lf 14966579351) (lf 12684992669) (lf 1013431976446263456) (lf 3252619)) (node (lf 30239321546787) (lf 97926681115943859833552900) (lf 15638012073) (lf 98966515908636))))) (node (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 125908377247941) (lf 15906726115)) (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 15101206729) (lf 17114783975)) (node (node (lf 48930482233353) (lf 15034122324) (lf 48930482233353) (lf 48930482233353)) (lf 101717107974313) (lf 136904298930389) (lf 3375385)) (node (lf 35736342732825) (lf 35738356244511) (lf 15772475619) (lf 3473785))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 101716168335525) (lf 99135754527527676485877768) (lf 15906676941)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 121510330785989) (lf 136904768684216)) (node (node (lf 119309428007061) (lf 139653278580836) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 14967070931) (lf 3375413)) (node (lf 123708011454609) (lf 140200686117039) (lf 1892455) (lf 11543830572))) (node (node (node (lf 40134926016521) (lf 13892943916) (lf 40134926016521) (lf 40134926016521)) (lf 32438613270563) (lf 1794253) (lf 16040927441)) (node (node (lf 117110136283283) (lf 1835075) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 1540282755446259734) (lf 137454792966332)) (node (lf 981886983952629915) (lf 9224227823600260169882) (lf 15101304989) (lf 3375425)) (node (lf 24741763391523) (lf 70922862583841) (lf 66527500755045) (lf 1835143))) (node (node (node (lf 112710479093893) (lf 117659824472116) (lf 112710479093893) (lf 112710479093893)) (lf 103915728511117) (lf 14832738445) (lf 2056403)) (node (node (lf 47832447000599) (lf 136352864600136) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 66526426882073) (lf 1148553160883421374)) (node (lf 8117414157133615890572) (lf 12685107381) (lf 9371950412022486253726) (lf 3490135)) (node (lf 125905424130181) (lf 565315) (lf 15638257833) (lf 10201194520)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 8412634141899923931268) (lf 1941613)) (node (node (lf 10805715081) (lf 13087752250) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 8265082710607389065360) (lf 16577781943)) (node (node (lf 10330573015638421438472) (lf 139652204838996) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717107875993) (lf 136903762026649) (lf 3490073)) (node (lf 106113677910173) (lf 69823350956079) (lf 1876069) (lf 3219847))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 119311039013063) (lf 1957999)) (node (node (lf 29138736029715) (lf 117660629778496) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 119311307415701) (lf 2056379)) (node (lf 7969822190145161576596) (lf 9150449853405433495704) (lf 1810525) (lf 3522869)) (node (lf 8265006124671490523280) (lf 140200551866551) (lf 13208364209916567142438) (lf 12483354682))) (node (node (node (lf 92919001391241) (lf 125355869110316) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 1794243) (lf 15906513073)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 103916265447603) (lf 9076798002144061571270) (lf 70927023595583)) (node (lf 18143888236557) (lf 35738222026781) (lf 8265136760400524181660) (lf 3547567)) (node (lf 55528894308389) (lf 11806492703664705601568) (lf 66527500754985) (lf 16643981319))) (node (node (node (lf 647185) (lf 136351522422836) (lf 647185) (lf 647185)) (lf 6936768500368374268044) (lf 647239) (lf 1728691)) (node (node (lf 118207768879251) (lf 14362001487) (lf 118207768879251) (lf 118207768879251)) (lf 170428463505430) (lf 66526426767385) (lf 3227907)) (node (lf 10805829783) (lf 106115557138605) (lf 123710025179297) (lf 3514795)) (node (lf 6641602578041397330052) (lf 1859779) (lf 15638241481) (lf 15033630744)))) (node (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 15906726117)) (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 14698602707) (lf 136905775456473)) (node (node (lf 119307280507029) (lf 136353804124246) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 136903761928345) (lf 3178785)) (node (lf 123708011454623) (lf 69823216672815) (lf 130307766132933) (lf 3441023))) (node (node (node (lf 1237127) (lf 136350717116456) (lf 1237127) (lf 1237127)) (lf 128105521225897) (lf 8560262138234951729288) (lf 16040943791)) (node (node (lf 29138736029701) (lf 136352327729216) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 972894631594852500) (lf 16846250171)) (node (lf 1269787) (lf 11584834534455803985946) (lf 123709890977949) (lf 3473719)) (node (lf 11476967587) (lf 140200551833759) (lf 128108608413863) (lf 13422878792))) (node (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 6241755149) (lf 130857723101360)) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (lf 99517816152213) (lf 9076798002144061472918) (lf 1720445434923302974)) (node (lf 85837127663781805736230924) (lf 35738221977629) (lf 140202833862875) (lf 3490121)) (node (lf 125905424130211) (lf 106115691421873) (lf 57731139051561) (lf 92369177608216))) (node (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 8707709976289488437388) (lf 1695943) (lf 991285)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 136903762043093) (lf 3424517)) (node (lf 12819095707) (lf 103915996946589) (lf 1013431976714764496) (lf 3506535)) (node (lf 8412526040113556504708) (lf 55531042054213) (lf 128108474212521) (lf 139648178307096)))) (node (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 10920940888539839889416) (lf 99135754527527676485877828) (lf 15906676909)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 1744981) (lf 136905708339416)) (node (node (lf 88520954912905) (lf 16644833400) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280857) (lf 9150593986187843141784) (lf 3424553)) (node (lf 123708011454621) (lf 140200686117051) (lf 1062977070778040484) (lf 10201653272))) (node (node (node (lf 22541666164741) (lf 102266124582956) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 876623) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 1597519) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 1540282755513507910) (lf 15906611389)) (node (lf 102815008792731) (lf 105016045559963) (lf 15101305045) (lf 3391803)) (node (lf 15235080355) (lf 9371806279240076607646) (lf 9076843046387410583718) (lf 14227767303))) (node (node (node (lf 24740957888517) (lf 109963242962996) (lf 24740957888517) (lf 24740957888517)) (lf 26941055131661) (lf 14832738501) (lf 2023651)) (node (node (lf 7822230218758660702340) (lf 117661166649416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996881045) (lf 66526426882133) (lf 1148555360443678942)) (node (lf 103914654638229) (lf 106115557187757) (lf 140202699612319) (lf 3391829)) (node (lf 99517413531813) (lf 869299194305118384) (lf 128108608659657) (lf 102264782405656))) (node (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 1513254010252525584) (lf 17114800375)) (node (node (lf 7896026205551422750854) (lf 16644694136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076626847213796245654) (lf 123709622509721) (lf 3195149)) (node (lf 14966841503) (lf 7084401006900703232156) (lf 1013430876934635680) (lf 3375481)) (node (lf 30239724216359) (lf 117111747322053) (lf 136904835670185) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p1860357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145c3524afb890615fa57cc51512412bde1ba86c895eb140c3514af387e21282578c65d15df1444576c5f30d3d2bae2f6859e95d313ac024810e95cf0c4c572c5150d452b8e1be86c895c31aa456fc67d10e12b7631686c895b7081417d4ad9880e168a56bc34d07992b5634a81090f121c3e3b7870e928b19942c189450d812b4e17f82fb01c20e040848ad18796253c3854977832a25da567c4ef0d292b3636486c30d562512565c5810d1a10542ef85be835f1a042f481ae959308041764ac78b96080410e4abf8402174410f4a1394261b0c22f8a6c957b14e456347638a7e141c25d41f98f2a1d8a0f8c1f1000e07e2558c0a3132714940a2498f8cce2af24c6c675101a2afc33a880d0cee1ff43d18673102620144c6898f018e125425c859b132526363398813131a2ac430d8992956319d455f880c932720144058675101a19cc409840714da1b024c6c675101a19cc40986770ffa202c40287a31562168c32f86650cd616144c9898d09712ac63398ab0958f124c25c4ac586e22692561c3710d892b062c084030bbe168255fc53f10212af625986ab0d5a101c22a4abb83ce102c2d04ab98ab21b7a55bc5550aed2ad630d86c0956718d45564ab18c36204a557c6330b0e16e2556c6130ca52aae24984b295531844553c5830b392a9606784b6954719943704aa1874a1b8251ec6a914792a7e31c8a9d8d521b7a54dc4870aed2a661ff84b294d70acc1518088946f05dc0a14a138d921b14309862114d506be20a8a370cd616fa0d5c1ab00f206ba1d6c1790a5215921d5c39505dd092e1a48a12827f092c044813f075a0d0a125c24b07552a5e28b8a958bf21a9a549c4870af92a46201859c951f1a4417e475b8b0a167a220c75b08810eae1d5834093ef27dc1e94a8d83ca0b92545c3b107660222544c61b11652a1e2ac86890dc52a161ca88b8950709341a24a81819629fe2a5849109690e761b6834287370e6c1ce4a7d864e29ee2fd86a694f30db43624a778bf21a7a53ac403097529ce1bd8a718d521b12537c0c305c529b63558a6b8d5a1152534c54b06ea1b12533c50d120d299624385130afd298e2a386c494c30d541a5883e94bf0f8452ec3a70752022252dc23f036a090252cc86f0cfa243252bca3910ca295633c886a94a7075c11e4a2f807628ba528c5810b39280628b8a00949f0de40ec82e6949b076451847138f221c4a525c67f0d3d29261bc86230d9128161538a04948f15dc2bf81730351291634583b705f9290e230845f0d81290628a86a6947f186c51d4a3d8c721b8251dc6a90d8128e633d867d12110d1e35a8346946f105434684d492a325441e94a358706226a519c1df14630de41704a2f8d4a28b63408683083528ae32f859e945319741a14a278a221a9a512c4030b41288e10282c105fd28860d285150265287e1d2868b0dc10e761ce80888603198c1804a1d84fe286e0b8808894330a8404447158dfa1c523b8c7910ee1285e0ea82e0942b186c2cf4a138d5e284631186c2941f124c25a4a0d896215fa505c6c30d921aac4a44a098ab2281e34484d2940b188c32d4a038a2e1a9a500c3250d4d27fe15e89fd817e0b8a4fdc3730d9127e631486c293ef0b3449c874893eb19a436348c3918600524f9c48708710c861938321116d27c63e088ed011127be243857e93db125405449eb911e1ebc00a49e98cd21b124f3c53f10d12796157823e93c719fc4b649e1863e0c6c41b49df855e19624eec61b0ca91e4e3c983cc93b70c2c34286a293b317b435349d78d02177434f49d5863a274e2fa86a693a30e0c4ae49cf8c361b0a4e6c5ed0d41272e2d189c988be1b224e3c9590e35271629f86c493871a0c27b86a293830a5442249bf872a1b5a4dec2ef13770424398c7310f2a1c1a4dcc07508821c0c3c7875a936f0bec17f817b01f526d634085e30d3d26ce1e7895b05dd26c628389af8a8212d24d6c5ed0d3d26ae28389a093531abc4d3c54b0d89269635486c2934719fc35049a18a7e12d24cfc6810bba1a824cec31f1337143c352498b892213524c1c2bd018e0b8a3c9c6d513061e4a3a6c74d13161b5a39dc6fd0e7526663ca8792932f0adc17e49958d5e19c23c1c7850f05264e4a485830b46102c2538671057a0aec00a499182ea029c07c498f83ba07b400a498d818e036400a498b8dfa1e6a4c4c54b0d8d261e3cb87358f0a1cd24c2c2010b55260e3ca87469303139c46f472f8dfa1cba4bfc491099d25f6322857a92f7042c394c7290f221c224bcc0c1092a12d24bbc1a3011125d606b82e692e7065c0d3808892e3187c0f5859e92df0a3c32d496d8bf6257a4b5c1a30a2a15f24b4c27704e606dc12c49678626259628786a292c712342bd496186161a824afc31d0d411dce3ca877292bb0a5410083cb05da256e3a389598f2a1cc24abc015042a028417f4955800a003c0f949538bf61a824a8c783129f1e143a546f182ae055402f813b02721bb600080750dda1e3c38146ef80021bc4377494d8cf6238a4a5c6fd0e99252629c854908a9251e1d283af06fd1d7e3c8875e928b14d42a18454928701e403d83b89283186c49fc53f0d8124f61b886c292771234158865892731e4439449378d621acc22a4935833a064404449338bce083411f445188a20052498c91109c62382497c4030965) (q (ReplayFast.packedGroup 6 0x2ec02f83f90086072c3794ba18cf21fc25cfc67f0dc52e7608480e712212e6e00980110f652e6612286ec972f042c39883aa972b1ce438c84c2972707f40e3821e9723192c3604b6d96da1fec1a68800971f1a043418914971b17742c08b8b8b42167c5c3c46108192db61a78359107d2d5e1238338949f091419c4a2f839a088a516c37106320b8a514c91b0baa20c24c0c36900ca09ba4abc6670969235e46388f30f8a1bb2469c48d0afd233e1268b7d00250b1e1638b6d002123363dd84e70f09232648884e70fdd231646289810fc9231627184ef0fd9230e26884d30d1a106245fc5830ce10d1e15f83af068d22ee16382c5089d22962328461097121de35a834090bb198c5144843858a0d12412c66f097116f62de865f0b81201600887a28fc70fa425c461f84e609bc30a861f002600240fa47c18016255a09fc369027d1ef623b8a2e802b1f1c00a47bb8f3e1f8a3d9c7d10f651e463d687908f1f1ec43c7478d8f561e323d1c7c111851e163e187848efb1f343be477b8f461dea3bac7cb0ee91dbe3ea876e8ed71e943b547678f4e1d9a3abc7b70ead1d563568a4e88ab1ef422a47458f761d52015c02b0e890fae01d83ea8f6b11dc516441b88ee106a20bc477082d106623b841888ab1ed422a401380261152004c00908a900460088454802b232400a47e38fc600523d9c8d300291e4643b80148f1f229400a478d90ba00523c2c8c500291df646780148ef7201400a4775919a00523b7c8d700291dae41280148ecf210c00a4757917600523aac8bf00291d163d98014889f113c00a43eb87d600521f6c3ed00291116222801487d30fa400a43ef87de0052000c74500011d3e3be876a88831e3c22046ff8f1e1bfa03ac78d00e900663a780188e4b1d3c39246f58f0a1bd2379c7910de51cfe3c8873e8e331dbc3b347058ede1d5a380c77b0ee91bee3bd875483671c640d940758e0201d237bc70500e9006637d80188deb1bdc00c46f38dea0062000c6f300011bc61a986f096972d345ab49578022255a071c02f01c504fe15f813e94270fa450949d1869a274259dc4e1170d2c6e29e8b1a928b0fbc4a24a2f87d628ba597c6871695293e2498b2e835f14040d74a218576293a2a9c32514410ff6238855287cf0f9c1fe447f88da11fa4cbc685132d293615d8a4c945b0fac516440d87d2103202dc03500b5015e01a805680b300d402c448f88ea123a07dc03701f503fe01b80fe81f300dc07c40fd806e03f210ac0390429084e01c8212842f00e410b456588f2159224ec3ed0939103e1f4840e8b1b0fbc2c6456788f2159a2b1c4790ac5106e1f5841a882f0fac20b464188f6190220cc3eb08312ac601a8b3a823f00d408f415d82ba2ac21d6c4790759264601b899097130e941f144158d1a10542dc4b8781ce13025c2c24306712e0e07388988f2b080410f47438e9e1d0a39ec7950e79287604a8a1c970303d417e4b7f855a0a7c0444b7d8d6e0d025bdc9990efd2de634880f705f9148e29185210dc52dde232846704e52dd601b80390faa1a2c1814b7381e6134249bc895126d2dc615f836916d92dbe15f8b6d8d6e093c1a04b6b8c6a1b825b4c45b08ca195a5b3c14506851c5e03a87010f1a1c5a5b2c07b00f20efa26bc47908ea15f2268c4d10cc2135a551c63915462d0a5b1c1cf109d2d7e291852506852d5e5ab8b5e88230fa42084b618bca18e432c4b5f8cb2196c232860508a92d7622f845b08652d6e1d183a101112d660e881c910652d565aa85d90b9a20d25abc3e907d610ca5aac8270b9e23925a9c7a50bb21eda5a8c3b5076e02225a7c4890af91b9e027809a8dcb1b9c32e86e4969b11ec23a86589697082c31f85ba969316045a149378f5e0222447c6b5111e24da5a3c1e70b3d2d160e9824d04dd2d0e34386390b712d0634385890ce12cfe32e86210d81047e047801b023e015a59ec31d05d12cee047801b023e016259cc4f709a5265e1858996966f0c8c3534b358cc212ca599c4f514fd2cc62a584b4965f14e42964b2d8a82141425d4a1b85fe0bf41448a1a92b70e0c1e5895b15992cae2fc8a2681c7039407186ec965313f43514b27840a26da566c0e705dd29b620985ac853b0aa414e80889417141c351498f86de0b82385c7850e15252635489030d56235c4e4890f129229b4333866512422b344938627080e263c2d18a0b0972141c16f892d0cee21c2566c6a9159a2c9633d8870959b1aa44e4890f1242235c4818a6d0c422b3459287118ce624b237ec6fd0e212c96333865d0a0e26ac16d86a28e071c0c03a4729859a1ca40874b23864a2592590c67b124d2c7e1938964963b035c1714b1b8cce2c6a093c6670966049c25c4b1b8afe1164259414982f20522390c5e90d3d1be637c87209633039c0c380b509c226f258bc27b04ad25464a8869492af19a432e800f0142255c17f828905f92c563328b138c4e10042f7859c9623253c111471f8f0a1c7a587c1eb05cd272635489c9161b19d44964ae18bb6167a4e4c6a90cf2249c57088d7120629b42f689c896170e0c1008ac9138e08824e4c6270cca19742cf859d0d420b644e4494f929e1c7a584c65d0d41257e32e895e960f14bc2504b0581ea0bfa581c34f030e0f3a580c10f0e1b1c843bd870c95f32be43fb4aff8cce197407984d495fb) (ReplayFast.packedGroup 6 0x434383895905de0bc41c682011146227c4478b40987716042df4b1181c21544461495196220f4a2cac2d1114226ac44d42d1912a19cc33b889d10b20b442a5837b182232640f681dd13d6125464d42d1987619dc42c8673113a22544008ca7111a0b441a48379107e165455e8cad1042254416981ed03ba27ac24a84b90d7a152445f8a5e92a30a5455e8349195612e425d866b09b632842d087df0b8a2542656cabd03ca32ac25c866b193d32ae44a86bf0a92168c2c18a5e8b2b101c2ca882103ca225464f86650b06297c29c8ab492a3061c4a845958806224414a85d9113614fc2ca87df030e13bc4a8c95119531ba4651c9491569165644d853f080e225465084b512ae124c52f86170d810b4644a8ca3193207940f681dd05a220844f58ca9092a328425b84b5080e165429c8a5f0d5619c264cc8950f5e0b9c64c82bd0576185c31389eb14be102c55e4ca98d26225410c8c2103da07744f58495113614fc6088c9b993612e4356840714bd329e33b88590ce6227444a83710c361b0c36486ab0d5a32962a48a5e99470b8c1748983037207b44f54c3b8cee2164339889d0cc6198432e8c3b05ce327464dc4b90b361b1a61dc65f0cee2164339889d06e2223464d8c3b1042327e2f88a14987719dc42c866306e2223464d82e50cc21a4c10c8c3b0d160cbc64f8ca18a12226a64fc4b5193b14fc44d4c9b8cee21641bc883f0cc219cc44e81c503ca208414a8c3b0d161a2434388731132227c2e78201043a1c6c4ac877305e216b407384130fbe2244201850d096d30ee33b885906f220fc14a83490cc2228c3748c9b10e61a3c44f85cf113614fc25a84db0a1230ec3ef4c9b914619841c683cd0e8e256456482ef113e1a3444c889b01ce14fc3ef850909693266173866d057a0aec2d1840b07d1325e34184f712fd3256144828b0dc1324e14181bd04a928661588a1899231a7c2f185f90831323e342830d0d45010602086ec991b009406e4beb97d6265a645c16f01f132262a080cb0969321e1008ac90b5e32163808736990712cc640c4b518ff009c2074afb8a7a2bea01fc03f0162043a63ec2b706120bfa63dc1cd18f32b1c5d6871a98ef039c27382f30e721c642604c758ba208042d687790e762b22639c403185a1682638c55912fd31be35b83af0d162daa616c66b096d16ae10085ab0c5e30b417642a986320aa2636c5d10826109c23e86530c5e16a2634c31918d131ae02485d104022afc5c982f10442072c14b80e298d30aac1b783e498cf1a042df85b90516084a632c68309fa1a7a4b0c68512c1318e24385110afd318605a818715d1317e2f98a2685530dbc1544c5d972a0bc262dc2e305d20af415d81eb03da1d9a061c81501a6030a5f2c68517c9316618582b705c9315e214865281872054061877c872716044b84387870e0e4c1e74c5581a6030c3d1439382d20cea072c0e50725200e31a86b10dbd1e863d088031371263e0f5898e98a713bc46e4c51857a1e423e4c8f711961f244dc4c4f8cee2072626c4970ce10e8e18283e507460f82625c1c703fa0872604cc09021931262f7840c98133024110439387260bba623c68b056e0c141d282fa988b19dc4324c438d5a2016476880498831b243628c3f8c422ea635686ab0fd200245d44c3d8c421b2261dc34906e20de41bd888d107e200461cc295030e254261bc6ab0d5a2f2a5eac61b17a906163108bca808b01140c2810e97ab23e4310801300122f5261ac61b10d530ce4e486c49863186c4274c2f8d561ab45e74c2d87021b82615c2b7060a0b825d4c7e90d561ab45d44017843a005c1104c29909a07ac48d4c2787122b5a612c02f005a0432611c2b7060a0b8a610c2e705d20adc1974c1f87da0fbc3384c1d8c521b1a60ac82b1829306e3418b28983319e44194c1787121b5a60ac009002600443b543a3874629aa2efc4010bbe1672609c1370aa214b2608c6ab0c2e1b1a402c0091009303e1c48b02981b0dec3624c0b861a0f941f083a3053930260fd80e10605301e342830d0d412f2e4558bca980b14444584c03916213f44574c018cf2213a5d1c00917452ffe33f868511152d8e0e48b6297d32fa426a4bfd939a295a5fdc67910252f663118bd897f317e428d4bf78c4e185c5e7c863179d2fd617d82ff02f62fce05080fa97e3061c4084bef90fa004c00480110f212b4e0fd8ad2929f253c10e4bed83f21c1a5f5c2ff051206d410a4be981ee15942674be7851208525f2c30b0d492f8e18582b705c12f862f68ba0974b08042e585ac94bf00245d242a987ca0aa452f4bdf91fe1b24309862117362f7635686c4973700245cd4bdb936a24725ecc8470c422ebe0048bae97af188c4fd4bd580221dd25e9c67d11592f4643186c90d8a184c31086ad179f004c00880090f192f3633c88b29797004c00880090f1d1d6639287589793188c3634bc781a6030c3d94ba7912a2e9a5e2c4fd13692f0e33e87ea97831fcc5dfc68117612ef6280869e9777199436f4bb9857607641704ba7976a2e9a5dbc01514df0af45374bb58d8a1b2435586ad0c5a00225d9c6810e412ec62f186a0975f00440098766975b25645644ad7852a2b5a5d5c2011592271c10e4ba9802600443dd4ba78d8a1b2435586ad0c5a2e96009801113d52e8e00980110ef52016009880487f3))) (q (q (ReplayFast.packedGroup 6 0x14144f7463f8d0e18fa68bc509134118fe31f83a70dc1345609a816f026128f63438a3c9a27176c52843938bb60e4a688c54d0c421b1a0c7c19b031d343e15783150475343631985870b75063e0c780889a17184c5804b498bb62d22684c6390d0e341e36f817f0dc1341620684491949340e24884f70969340603d805899ff1cc456641ff83fe07f43764cfd82fa03e267dc31919bd2d0607384e5168133e63b4873b05e133de33f85e30b8133d62ac84cf09a2199c24c80f902f61b8a679c2bb057a27aa678c511090e10cc21c801f00ae023c0488c630afa14845a545c18c722a8c5a185c10b120a241094cef892213dc3418c971316331c0be84b50a421592676c0e70826130a675c0d7135d02b605686ee99d3156427e84d099cf032c25d4cd18d063342672c67f19591a962fa86a499c71a042ee86a499c319fc4b24cdf8cfe1a8a4b3c68512cd3376342831112a52a862858a76948b0e94535864915421b94334817d1489336e342831119b317d43504cd78036009411e4cd5803e00a411e427784ee09bc304825899a717ac2e04cd18a0217fc3524ccf892224ba666c28902fe0eea57ec31f15f9047e2fc811e99971b1c332859e999316145c54cc789aa133c0be80a101f12ef65de859c998b107c2d487730ea5330e0708132998312442594cbf807a0a3c11c4cbb8b0e19c265cc0cf096e007c0984cb38a7212d2658c405154932962f6859d08b2326e32d86530502190264cc5f914052f7632e859d0b3e290c5dec02908192e9e20985a88ea31a042f586a0800300043a847218d02142c390483f974e20fa580c6ab0d85280e3418bbc91230bc4398810a911f17746324821852a31ea400c57705a305cc2b341e185b20ca206fcb011142037c44885f903c2216433e867b112e2274201861b197216720f0cb011142037c44885f905a2225450188970cf2200444e40df81be1f7c58088a105a222540f088970cfa19e442c889d0bda200630d8caf05b60b7c51586a081bf037c168880110b219f444b80cf018227aa400c0df05a2033405f89ea83c3078441080491602228406f82d10156280c42c867b113a17b430d888f06922f744f580c5100232640e281ef059a0dcc396888d0e1e061c087889b09ca32c264cca0310b219ec44e8b01114232e42cf4bdd881600942d24a0381be280c1684b0181be0b4433a8677112e2164501c0c701b227aa06fc2d101be228433986750cee227444b88590b0a077464d861b0b4612c455a40df81be17140f0882105a202ac2f685f9113a224433d867910b2225c06b80d110021f7c0248a0306f20dc416d883f111a270c0e68187052a226411184e51601280e44a888f0c42184c6528bdd0025223e36186c90d56329206fc2d1112a037c3ef8c99111e034406588590cf622742c28caf0c360dfc0ed859e911f037c3ef888f1142001c44b867d0cf2216444e831f0b0a07742d0859f08c2280c2064c9981be1f7c44788a1064a326444b867d0cf2216444e82bb06e207741704c99911e2284549c3250a1e1a9a447c2d10cea19dc44b80d110b1037e06f88a10ce619dc44e88590b0a077450a47af89822fb4084411f8a221a7a06fc11f03c220843d780df0d421a14340868310e6227c44c80e719322244288889a81bf0404003800f05a22254447889701be19e416d8caf1139223e3d7811f03c2208416884f7094a141c25784ad0a1622644488049111e216433d889d0b0a283630d859c911f078441082d105760c2c18c82db01ae21cc44686c917e2039c310888e8f5f047c66088730d3e078441082d101561a04341889f1132080407382f119321ce4448870f0e320424260889b03021544549411f83c20b443d784db1976224465f88a11966225c66187b51136121c21c8433023e2832661ccbf0d3e2282660c6850d3d32fe33986750cee227444b88590b0a32f60ee8a24996713846594cbb89de13944508cb3913632c6632889883c30b440f088a10ce619d433b889d112e21640f280c701b227ac2c28c9e9937225435686ab19362b6452f4b2785760c1c59341e18bf6078444e867b10b20c7435381e1113a19e4658889683c332cc18e88590cfa225c0f08cb985a2197c3328cb8994b225429c8ca499732ad4256869e83c332cc18e88590cfa225c19182d1112a2aec64f81e103ae27ac062837f195d32de33f86a90ce132ce350865f1966225c33e8859196b079464f4cb38d4e32c6283889a85a30b4444d4c75882631d2657c61b0d86284c332859c9957117c2d245958e321dda168c2d1112e19e444e867d10b219d445085950fbe257e18f851513b1165616888970cea228433e88590cf222744af85ed0cfa216433c889d0cea22842ca837b10020dc44468187016a258463288731132138407381090e0e25640fc8acd16760e041c68551173e228a578c31d03ca17d417286630d41257e2ca837b10020de441f8371111a0d2432e89c915e2224465687df195620842fa895e99570a54655838d10e617b44b04cad863e2b92655cc61030e2b42650c74b0795165644a85950d5a1aac64d8a5f193b150c36445958d8a1b0c29a8c9a85a3327416888a10b2a124c333889519421b04521861314bd1c362eb804904461c340864ca7863a29ea650c7631135326e44a86170c4e297a64cc2011683104c62e488f912a) (ReplayFast.packedGroup 6 0x21c4075867d121d1d663ac842693a719e4493496b92d619fc4e985ed124d2be601e8cc293a719fc07589b18cf2243a4b5c67f0fee0c7c353867f15f11a6e0f68d050b391a5e120827d042d166e066842383c60b920b5ccb9024b345407f40eb8cfe04944938b2502d603ac33f868312321a044958bff0cc2198c06c82e50e5a1a6c18f8839096e1fdc2028b3082d719fc33080eb005200944e984b6824b03ac33f868312321a044958bff0cc2102c09281e7004a20e40b584b6824b03ac205867f0d062464340892b17fe198432f8cbd0b4223a42fa8697107212dc067812481d719fc34189190d0224ac5ff80eb084620e42cd896b124e05ac65e88e91a3626c43fb4cbd8cbe17cc5124b319a3623a24b5c67f12d62c922cdc67f0d0224ac5ff8423107203ac34189190faa1984598859b02d632240ec854b1a85322659289268b372cc433f80eb03b61dbc062859a966319fc21188390faa1ed434189190d0224ac5ff8b3119121fdc68d816b11d217cc2018433086e024c02b4c89966203ac065859a9663108c4b581f093633224490496b81d6035c33f842310721a0c48c868112562ffc330816b1661108e33f80eb0846249c65e89b10cfe03ac211896b083a35c43fb868112561a0c48c8bff0cc2354434b869b1add32f633f80eb084625ac20e86611aea1dbc0628cbc9aeb19fc211892703aa2c926b8c6610a1e032c6a84cbd9aa2274e283892092d719fc211892701d625ac4d8c0d7164925ae33f88e90a1603ac3308b308e5b198c18e82e48ddb100c25b459b8cba19842a584b90b361b02211c0eb0cfe197c21180c50ede075c64f442381d619844d8867f124103ae33f80eb12410e2e30c86c282d7142c28788e9024b346c3fb40eb8cfe03ac09288710cfe1a0c48c868112562ffc331838b0846077417280d10fee274c41c8d1b11d217cc0b544238716141c33f865d0cc2108c41c853f0d821a9c25984610bfe103a211c67f0cc2108c3fb80d11355108e33f868112560e2c341891917fe346c59588e8871719fc3ea87b50d062464340892b17fe1a6418e831f10721fdc68d8cf111d106c61b386c482d7197c65e412581d6003c33f87d50f6a1984165896b024a23a46b8867f103219844d58bff0362141c33f868312321a0449589010fa62354330865f015614fc25983f11ae61a641938325024220e445c857f06ae11f40b582cd038a07242cf862910a905ae2e8820108261c9c39689590e0a2b24178842302d60e2c074804700861bb26b9c50713b104962838661080617cc25b843701b6049462f4d7181b626aa590c5fb166d25ae33f8b2081d703ac33f89270a0e1f54330867b1af903ae6b880eb069219744e240eb8cfe1dbc6b988b90cfe1a044958bff1072080434189190cba03ac05580c7018221c43fb80e705e21ccc49c8d7881d719fc340892b17fe20e410085070d06246433084b7096a100c29988e916821fdc19281a5026a04bc02d80eb0126159c4b54d738cfe20e43b785070faa19846b98d751af635f6438853f1a8535ee5ff867f0d0224ac100865d05e21ccc49c8d77015635e616681c910aa14fc31486c09aef19844d54d758cfe1a0c48c8bff0cc2038407387f7018204bc25b8131011e100c02d4d738cfe141c3308d730fee03044d54d7397fe19fc41c83c10d0224ac100868312321a1433081010652031c25b8403168223a26b8c5070cfe20643ea87b50d062464340892b17fe197c2fa8b371172274c18e832710e21fdc07380b3030e35a44748403144a08d421b4d69882613940848d690e0d274e28389d29adf2d040fd80589adb240c00980110edd32263308c889ad7243424889169ad307e42614d6786c61abc1a189930d8d359616187b299af17dc2ce4c3b880617dc55340d581aa03143c642718bc230ea12cc25904e126de6a789b6882f00ec20b4059960a016411e4b8786ea15343644af18cde133a4eac5f513aa33640f28af10cbe335c2d0859f095e2e1a66bc0070036335c01382410b4209f42c082169ac717242d64d61881e12e26afc49901ea1362536c5c914d935763f58d5b8a0e1fba6acc2ff02f60bea69ec65b1a7a19626abc4cb0dbd355624a8d530cde0b926a9c1d503c60fb26a8c4b7096a117c2074d4f806e00e417f4d4d84120ed417d4d4b8476007411f4adb85822b6a0bac20d05fd029e05381748c630e3c31886d49a9307540f1876e9a8f17fc6a34a178576285a59ec0d31679351e2888b369a8b1abc15c836706852cf60f18b3c942b079450a4d43896a12cc06383e89a830e9c31e86e09a7f11ec23c86de9a7b18143204d3b965622c269cc7ef120e34de27089109a6b0d9c1704d3380a60902450c36706e222841c488b69427186c50986c30cca168a0bac17501f5268627989a09a63155c35986e29a5f016c0994d2d825e006c0994d2b803e10425d1c005001e07d2582c23b012208f205ec0bd01661faa405c2c316090c064058ba285f30c0417c4c83892213cc29f8c829a5323fc30b86271735349e47f86210c262e6a692c2850512070a1dfc085010e0efa626c6b30d1231324fec2bd062e27f2691c3530675348622a801100260fb41f587850ab21a2426c84cf09fe03e268cc0131a31347e008800901b534760e487d910a221144258d1b84022d0268cc011001211541648c1e93df)) (q (ReplayFast.packedGroup 6 0x702264c07d08f611d40ae81ff1156194c2fc88db0bc623ec47a8c1b11e217ec41588ed11f2346c43e8717168907fe03e815d08ea11ec0ff85fb0ca507fe03e81ff10fa1a1447a807d11da23e45058b4483ff01f423d847502ba194c2f188fb0bf2236c32b828f105623b447c84790992080447a8c1b11e2346c20987e91ac614543bc86a30afa252c32e81810d860d241e5408780fa178c0ff4085810e021423c847b0dca34fc35a83b891ff038426248ed80fa11ec23a815d0bda194a03ecb4d11fe19dc431867311f20574043807d08ea11ec47683790ca6195c2f882b491db23fc33a88ed02ba2c225a6c8ff0cee218c33a88ed02ba0dc4584cda50d912a0e00f8056912b03b417f484783920b32421c2b706120b8a26bc36705c5132623c847b10850bce10082f2889b0dc46158c8d1845112e35783630d85110e07084d8877b1a2467a415d82ba36820e0c1a509ad0576225844d17aa110c10c81c10896021c0428623161219342f1889502ba1a14692830b056e1a8c1de884706e21aec1dd899705f6085400781bf036a19c417284c9094a1272423c68506161a8c15b858f043211dc042847917c60b8c01281f3036a0bfc08b8bf3077f325c5a243bd8d5e0d9c3628a83068905762f188fb02ba34944238b4d052a22ac1b8831907bd057644a8087010a0ef41df815d1a49225633f889482bb0dc435782b90d8a0d140ae8a2c969b21f4423847908f62d344558c7b10870e041c68842969b21f44238da306e20f7c1c08c7a96130864043807d08ea11ec32c82b51b462c2435386a10cc619ec4318ac3169a28b26d1c3191a4907fe23b808708f61a042dc81ff0b12084a221c62308850d7e1af83de8887110c4154da191fe112c2268d0f8ce62f52221c443108d277e2f881e51a1d210e372890288870704225844d17aa210c22189df0cc61974362867311fe3494653831d05c62d362568b458cf223b24efc67b10c625b46d048958d5234fa221c89513be22ac1a6867b10c63684221844b089a0dec18085fb19ba25b45a6887d0d060a3c4788ad90fd235b447a4ad9830e256a4efc47508f6368c4ef4843810a1abc6d4867b10c60ae41a2884315860c54541c15d05c5210e357867b10c60ae41a0867311fe021c042884319ba1b2c1de41c18896021c226862317b22f5412b8255038206dc5a28a831b52021c03e86730cf623fc43182e1169a0c6415a4a8390561abc2268da711f619cc47f88431b521b1433d867915b2218c47688ab17c62a0c14a838d18f536ae192868315e936a61b38d249b4f178c6d04da58a7e23d26d1c5fb1b4319cc47f4b458ce623fc5a28d258cf6218a5a2c36705892b6633d886313030ae4467c31905c122ee18a8a16908703ac23d84790dbe240a315c5071abd0da628884fd082d0b1618e8a1684e7242405c87f084db22bc68d88a683b7248c0e7886c83a70e3463c406586d2093403286af0c46074c0ec827480d3136c09a4065801a001c45d836900d2019446741d3858a09341b48341068a05dc032800d000e22ec5bf81d304e504fe0ed862b15b10196126800d000e22ec1b482c500d20194009839b1516162c42186b702ee04fc1de8d25051a09b430641d3849a003400388bb06d20b140e98b45130201a4009858b108634940bb80888c3f18b430c801284e709cc312861e93ef02cc0c389f69b3f140c28b84169b3b0c743a84d9b8d52366636184650d8927d64fa82e69b2f0e541764d958cd21b02541c5390a922fba45dc36902821ae445d8a8290ef0e7c43b4c338a8e30ca6c9c65908ba19526c8c6110c6a195a6c7c28d0cad363630986c898a30aec6284d8b809221e26c4c3e507c20acc52e4d838646360a6c3c32514813616595832519e12dae3588b6a9b070abc1f24c498b46167c22f8c4890871adc4214d818c22167a1a1c6b902820d0a5bec60916f935fe29d86c49afb1b0c688853b0c262fba6bdc6130d8535e6493838d110935d66ac82fb03860a141dd47178a0e323a31fc6870b7a16e43328589143e18fc109418d8e2e06326b8c73105dd328638f8ca09adf0e041c186e30d6a037a517c5d7145d03e6248897f198e05f46a8800501f135b628a8a7c9abf03ac34f4c2d9522100c2868c2c9a9b252429c86c0948b1a2c5224ca58c3a3292593c00d164d275618e89d499231ed464849a189222682689c039007616f20ffc47708f616f2018c03103fd170634385c09993001c6644b27801e2c9a3d0c8090f412fa63488be8919f0b144674a1b9a9e286a4eaccdb13a933b626e8cec95471a1c5514cf18bf233c2648c03b19211f0600287c09a0b1a2c6a64ab98d122ae2570c58115c1334e3408cd299ff178c52545df8b02177a405c691101533ce3488d5e9987186c6894cb9864a338262ac0d718a930c63118c30975f211c5d74a5f912a297a5cdc8ff17352ffe15c8cf28f6b00ec3da441b8076106a20cc03b083125ae48180091ad91cb61b88cae81d719fc5ff868112561a0c48c896b01d6346c47485f901d625ac33f868112561f543da8bff0d06246468d88e90432040465c40eb8cfe03ac487883915be19fc075890f0e5a07944e9472d863a2ffc4b5867f01d6243c341891909c2198c170872d0156039c1bd837106ce206445c88a3030e0e0c67f8108997333c44904b3186f228424b5c67f12d6) (ReplayFast.packedGroup 6 0x2fc0668014875b0adc1d68423002938ae70a891e9c5307540f187a294a7015415b830f0cea19cc48485f703ca294c17280bf019a1e8a713c1f9097d1e6620987989c47104c21247e387da1f8a1d6c2c3075933264908cc911612f9e5f38c7c9c3719e448d4cc99c52388c71385170a1e241c33c891b1c3602fc06682df1992005270dc6851c363162664c5ed1991386e0f681dd002a03b44cb8c7d0512386a713c68517c6210c05f80cd022e389c00a4e299062047448e8e2309b6247c37485cf0d2a1e2c4a58309056e070470c8811017e033408b8015149a21341ac8295184e0f3444d838106ce0be40da82e08f331e6438c84be9c4f06d463e4e258cf22492711ce1510d2247c2878e218cfa241a70bc37d1422188c35586ad0d9215346e74df786d628420c6c6af1bed022e30d86c68067022c0c6402f805e00cc2624de9806a37a25d8c621179d299e30d85ef0b3d24ce1ac87fc823b1a3c70b82b70612353c499820d023a31f2499c8b11762136c49088310dd224cc34a85d90cea299c4704933976224843748e1712661e2c4a58e189c3f07a400a4e1990860de41b38e191099387614a83d29c370c2415b82fd1c360eec70782e49c370c2415b8d4f06ce1abc42180bf019a307a70ccc271135385e5d88e158cee21a237bc18303121bda709c00b00060052708ccc308be3842033c54b0196059c35586ad00ce049c2038463081d29865308859069a20ea033c6ad0d5600242a6806702cd3846661861b081a00a45704e0f80f205c4096801d00b5383605f80cd0f6524ce34780bf019a045c00a820f18f904766ac811d12652ec648f83130d1e2ec2705c61b15c10eb624c80f501520eb46794e0983aa078c3d94cbb8d5632ea6f5c5891bd529fe06b8a7e9b73003c6dc4e078bc62582702c0c701b2307a5a7c55901e613fc269866709a200ec54e8a87051a2d3c5a24e038a9237ea700c37313f137ee00480131bf537fe35886b300250b1e22a82c6882b186c20a4aa588162a922b0c5610dc916e636f84cb0b7137f6359855d0dbd10562c085db1986105432986551486026604c848e9bf700443dd4df98012004400987749bef0dac3614bb580122ed26fac84d0c32373a6f9c6a90dc124ce50c893299cf152c6734b4f92ee2d3a6f8c653013219526f7c53d173537b65a4861b1986105c2148db49bd7083c2df4a53840a294a57ac31315e937a602880889bcf17ac2ff84189bcb1cf419c4d6594862e6a5c0c5e30d4d26a63628d990d8620644d48854953735945c087b289f713ec2ac8a9a9bc734c45cd4c5389da314a692c5e71a49378665189269bbf18b412a4ddd8a7615345cd4ddb8c2e168a6ecc6b1117d10ae25a842b0971375e2a48dce9bab0ebc15f83029ba713ec2be4dc38a86370a6e8c0090022004c3c24dcf8022002400980149b9b00240f744078816101c6e5c4551b93004400983e89b8f004400980090ef937162a48dc38c4e28ea6e0c403198536fe2a485390c6a2e6a6dec6c51b3214e45cd4ab98c722ae26ddc4871b69281e3548559092213cc29f89a1140e23c436285790142057c06d4ccf89f614fc6674db9841e26da6dac6390bca194a35ac6b51b6936de00987569b6b0afc3384d65858235920c2c613030936ce2498539125d33d627e8cf49b6300dc01d84d49b5f2d1437186e10ac236b631e80889b4f00dc6d34da9992a08526d3c03905f136964a489a69b47241c2a3880c9b431b1430c853b1009362650888449ac7134433382f7150d34fe2f68d5e9a4b18e42de4d218a922f2a68fc53f11b53466458830d1105340e47284e5122933f625585a50b3a06ec3368583002211540048c1e99eb15642674caf89263052646caa30c720bd42de40f9892203e426a44a78cd6129c2d14c7f897631ee2cb86c08e5b33f426744f5892213d203ec07d0e59187e03e861e985701f46c4406580fa0192509c07d1425302e03e8d1e976b01f46904b7f80fa3462522c07d1489063e03e818e96df01f460542a980fa0aa25adc07d195d286603e8a18874701f41d1400980fa0022008c07d00212d4603e8bb4853b01f414e401380fa004a5a6c07d16b5287603e8a1c968b01f45a84a8b80fa2a2a52ec07d14b92c2603e8b7e943701f450d4a6b80fa29aa4a2c07d128925de03e897692e701f44b9439b80fa0e6a044c07d011124d603e893495970d2450849a98a7618644b549038d8a36643618a630a6a0c0430c87fa858f01f45b782c70012307a47dc6af0d8923e62a58475049e1fea47ac36d135123c62598027096923b629c85491735236e25984b5148631fa455c4eb11c113d627a892e90fb14fc48f48638d561ab45cd482b8a022a523f4c9050cf2244a264c5ed18c911ee48a8d03121511e6494891711ce2b2c4924477921a152c40b44758a9614e42a4830083ff0e240ff43bf857e0bfa0ffc34b079d07061bd81c083a7104c25f41c18192210a0aec1dd03da021e24a83ec810b06f4109407d88ea11ec0ae807d11da23e40e081ff11560efc3f48327063e0c4c415886310fa021c0e788fb0ca6195c34c828f010a074c48143bf838223b447c807d02ba11d423d86530bf6178c2fc882b11f6236c1df88f11a3621f41858d24877f01f447688f908ee11e41df41ff838223b447c8da300f9070603e81ff115623d426487e90a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x80e2a6862d0d8d05ae0878cbf07a105766228a5880330064490411988062b040ae84b68227184c4b540e98cda0b9200cc067163a29f4434831b0032247c02ac50f14f5006608e888300ce29f44348119190222c458e831b01a21e5c5b6838d0dd2006402a80e9022604d4098818101c226ca074c31b0f8e03446aa82bd05760054026816a8033320408c831b01a21e5c5b6884d1022226c26d84f90a1a24444708019123a1ef421140198dd20e343e288c711e6173434a877f0f16256439e89991296365c1d583391a460e1c31886d5079a0f3c10180e101d2180c12f825d027a053414c8181025a235c4dc803d07ea006253ecb1d00ce38cc2878a7c963b019c58e8a7d1c79320618d80c906f627fc608c51905d1046618d8118963b019c71e85171c422c744344b47857a02fc1724b1d920e275470d4a8193fe00522dbcb470819159629d854d09a735ec6e741ad8b06376a08cc3670572285c4ff859b002903be2498cb280ab0c6c0688491150212dc25a853901de159402a8b1d0cc60aec28184d31b620fa408c81e3196206b411c84190b6e090258ec31b0226354a02ac00b00a915960b9856481df0c6c0688135025e00d4026811301de39723dec5e716391a963de84910d06334464b898b0d4a05f42b284470a722dee6408cc0835b04d468a809503591ef66f387bc963b160450a4a218b063602461c47308e21b6202ac31b017e1264077813100aa230a1c9c359079d019e7318e6510d203440338393063e396435386630cc217b472f479786f2288417489831c3d0e4e7328869123e1e5c48e8b1d109a0e4c2114b1d8f2e2474458891f0dd2398c732886901a220c408e8883071a0a54339891b0b0230444088b1d06b21d1c3c989590c5e0bb40fd861b0bb62dec2dd85bd0d1a105a498c6131b9d1e5e458891f0dd2398c732886901a220c408e8883071a019c2d385cf0ce62b2448d89590e6a186c60887470efe1e5c5bd88110d2a1b5c20c8b1d126215442818a1b1099399608e88831cc622c4418838d00ce38cc4da891d15921ccc39b89390df2399442686230cf6246c4d68e150bda197c3418a2b04ca2a44488865511c218bc2e88413190d3996100829503920d5456382cd043a246c05585d10c362dec4704e639c7a241c033867d10d20c7c3538e618bda386a72fc5f916231e1c17248f996221b5a127c36b0d5e19bc2498495028a23e412786c70c5a0c020a2c341028a0d1272ec2bb07d1396e2f98a9098230dec2a58c108133026432a414582ee051272cc31f0d45261e6cb89870dad395e3628d990d8614ec72ac6131009394e725883b142238fe71f8bd09ca328444274e4f8bd22bf2726c9b510d9392e1bd837d1075392620b8b8c9c8f344436286c30a76184c5e74e458c262f626becd7d0d89390e1008d96975b07740f687b28e9b1d3456b4af183ba07b43be45038cc62bc2033c11d09b6019c281850f0a1a220c41888b11022247c470838d0dd2176434a877f175a19dc43480d11162247c37484db0d2a1e2c4a5867710d20e3458e884d123a390c2114dd78a72375a721c379182218a40f585810956168a720c20114d938ee70d8e158bda2d6a5e4c675123d2c7614a83590799019e08e85030a1e247c06580671c2a152c1bd8b1d05d2304433482bb104a00a45e481f29823022c608866706571ab420384b880cf152c065850d0a1e04ac195837b00ce1b1c0b3808b08d2184c0118abd09720044009845500120fb2011c023081d140e08e8e3b116238f428b88e10a0624444418831071a2efc63a891c971b1a042ee8b8c89af0ae426b4e3f8a9a30ba71dc9071c7a0c7c70cc67d10d1319e70b884c97cb0ae44ca4b8d8b02319c2df8007036a2e325c5c62903192c3e0f681dd0ed5286e1bc8b0e90e70e341c488729337389448647879aa200a425b411d9242013e08e8e191336013c2fd8be4861f0adc18781131c56354a027c99b056e3864187811d1c82013c089c055009a00d406882e503aa07940438d50809f3864720899b009e1e1c32f8055056e0c3c71f404f9c323904027899b056e0c3c08e8113017e03b450d812e82273864720899b02261e1e211891e845f1bec3c3411380aa013401a82b7061e079417282e1022638ec63e83ef045e2e2a720c99b056e3864187811d1c5638f46a9c0d102620b942cd803703aa354c1f484b69c7f07942f882e5019a2e2a71ece2d123d38ee1028adb0b0a35d419e81c29c5702fc07681309337047470c8e2b061e1a1471d85fb133538ee483830f0d0a1a9470d4ddd86da1b143618b7d1bb938d62fe8e34877f00dc01c807f0102369c1df83ba98ff255c63f4e398012103270cce190d0a0c4c08e86a29c6f0dac41d4e35891610e270cc8b1123e38ac7168309056e0344171834905ca1ba44188e1909ae1d1c44d873d071219cc19d891b026e07740f6801501da27b2719c677123d348629c8d209c63090c0e14c458cea3112717c0d11c5b19d44834e1d880617bc2194cc986aa211a616c69101e604c4097808f14352dee2f78c2c94a72dec34a43ad86b2387208ec11d19920c3c3428952823b33241878e2b056e047407681170a320b9208ec11d199238ac1d6850d14a6247a28cc1d503c600521d6c2b7123e0c3c20c83ad0a3203441728a2383ca108e339891a875b0c3c3488a23075a) (ReplayFast.packedGroup 6 0xf2c3a3874b12b21c7c10e887915b22b24568c8df178a239210ec68512c20c2c15b85c50d46087426d8ad28603039424f8a570202127c5ae80df15a20d3c1a683490602151c53186c91b1a1ab45ec4ad1893e04045ae80df071219e45688bc90d561ab45ea8c9d1bf12b461bd83791026213c0c38c61052a2b425aec6af06ce0ae43cb8a110d8a1b0c6cc85350c260044004801303e60374173430186922db456e83010d8a2d7436143018d561ab41804add8a862b72292c38110e61abc15c8d4506821b143618d990a4a18245f7493386921e5c4998ae695f319f457c4b679c2a17b430d84c9128a105c2cf859d0052103422485430906329459f865b1c9209946f581ee95f3039424f8b670a2a2be42f6861b0d3e25145ee4af981ca14544da8af90cf2248a57cc0e5178e0e3457c885f11c632b432e88211b120de44224af981ca19e42e8851510d60c7c6568c1b0cba244c26e841317920d9c1bc80df15f2213a5e4c6c30d8a366430985351bf12be614a820113a22c2c0c08af918b92f1e4bb8b778cf222125b3c0e50d96127c3ed8ba10d3717b430d84c912c22514724869b0b3d29e62a38ae292070d2c53c834906ae0d544814b5d8c322c3e29a8300911f223c7244ae790760ccc357818d107e366430c8ae695ff1ff43cbc5470f2d2b9e29a8bce95b7112465249f3890e14442fc8b2b086610e40948d2b16ba318a4bbc68515cd25c62888c9119e125a668d8866918f346c442422586261a8a110c0490441082610482251a7910465218410847717f450c876d041208ea3b6c5fd143234cc04445318d222b6c54d45019a4e2e6c0a3c5430d8103c6347814705ca3894078876c841f1b042bd81c18d5a159a0a3c68f1c1a0b7c1078589118d048e09182e5175a051c2898637185a106a0a3c0ed056e0b940f681dd0c36051c10a850100f6016c715414781da0adc17281c118fa0be4330865d1c1e02a455a8525028d140610a807b04fa0a2c02d86570aea04b2091c61b128a23cc15b80cd05be299c62485a30832048c55a840d15fe1ab424185010a6123ce5ef85430a6a2e6c6938b008d2f1a5c66a48958d061a8a2dbc65d0cbe17c430d852b148616da295c5f10c3625142ce40f18a561a3c15b80f105ca084444a8bac8a57145467141458d5e2f940a2852b0689231e15b88c681e3144c4bb812f026a03c46f4476d975a03b463e876d05f9231e5ce8d748edb383c10883ba8c6f144c30d84870bde251464d89710872196c32980510c6e0ad2298c7d10aee15f42a1853512ee2e6c69386370d56195c13e827f04f60bec32f860c8a0315fc0ca85668247186c4a282b7019a02fc08b8123175a2e742d18c49081a2cfc2418c7d05fa33342bd44678bfa27ca229c4dd03a511060f283fd8c36251464f4393804a028406e426188a61adc5b341b79c1a1abc0db83408487382441b41af83ca2c3a072c6cb093e0f047108869035e20c428081c501ca1ba448f896d0cbe327c70d40e584861b2c1e0849f1c4221a41b3889b00321fbc1bd8bf1102214040d7883107260de44268349118e23cc13a87470e92256439e89990e261b5c072888315d22f22072c0b501ca348c5668339027a0ff412482610eda055c298844087270e241b3889a848706bc41886cb0782127c71088690a0207141218bc884eb20445f8839284870c745bb82e0835f2f241e086cb00321fbc24f8e2110d22f1c1218379109a0a541a4836706f6037c4088bf107961d1c3a589590e1631844708d1511060eac6cb8ad913a203840fd81af1221090e5e48bdb0486073465f42438d960f0424f8bdb038a2f1c00c87ef109a385c3118a1110222fc44b4818d0d921ab406f854f069e119c1e582750e8e090c6f2475b83ba1d6a5e3c49f1c4221a41c4889b06ce127c71088690712226c15c838d11060e045e38bc897b71b2c1e0849f0a012f1e1858be30d0a265c4d982fb004a02840da8014973b0ae469a4b71978e205a53ec36503d60b82526c5e70c81285602485d90445140600c8a7d16e22f246658a4d0a0225b42fd865f142a386a5bbc66312d92ba6342896c949b0e041c6838911060efe06f82b70d5e0d9c6a283bf0681140641880b5030e29344418501109a0d6414a83cb0e961c2c57488e1193234e45ce45019062061c0a5837912d23854508891b0d5e226c1a7850118f22f6a4b4c28f1422188c35786ad0d561b242a7828796ee119c5b4828712d1293641880b5030e052c5268359052a0f2c3a5870b15d2238468ac5f912c1293618582b70d0a21341bc8a31149a26cc01280dd0142265c17f8289177e08525dbc2c5063a2cf45db4ccb96e220441bd8e3b1791140626d83cb12b61d2c488870b0e3e1404665804911c106be0d7891c99a3130c5f6810a99970434111821b01c2039c0fd8201122224740d788e10bae32fe70a891a877f26cc051868506162f8c1df8025036e307a659c2b7060e0b8a41fc6c50d5e20fa640c2b7060e28ca633c295145d2dc67108868963b38fc7234a7d80321fba53cc6af01bd296630d81e50be2332a4d9c2b706160b8a3e2c62d17951e5e3578a788c631abc1b68e568c07384455a43f58d8a09766cc825c870f0d5c1aa8c6710210b1e3578d7d0d5e0afc032839d028234446bd8bae84bb2d7c2a740658d5e080c0328685057e2dc41ce8141058d)) (q (ReplayFast.packedGroup 6 0x58a028c3c10d9603c443580190a7e01441938a27163e04a6330865d11b5014636583c101e201447264115869224cc3648a610d8901461e086cb0032259c40e8857071a14fc078820105060144433811510b2365c39b87011c82217c59585f914ca121c0948438822b208457340518d06270c4d08115131500c61e086cb017600c400c81b700a217d45ee40518d960f0402841b783ce04b633d89088063013c018886481e3145400c40bb809e04b43eb80bb01e21fbc2fa81e70fd614fc34f81518cba2ad2078c04f01e21f6a0a7c49113421a0c6328de7198d04b63ed83c1043202ec0968329027b2764078412d8d0a26b4078c67b0fe102ee0f38d5c809f1b2c1e082cb0062013c05d890d0fea034418d814f0246006205dc31f0fd61fbc18f831d0fae0c2c3ee85070a7e02ec16d837913561f64330869f01e231fc3f840f1871a20842f187f281771b14364866717521184259404f859600c436583c10176013c48680d10259013e05d86cb0782013c0788018823b35dc57240f18a1e03444af8a0b1656198c3308b10809f0b2c01880bb009e1b2c1e0801901e235b441640f18d960f0443f8019071a2b9432e86811216257c48488211662212205dc04f059600c43f587f501761f5c6ad8a7a81772f043ee838d1ab61a8c353865d0bda1fc44108b310fb1013e16580310d960f0405d80f1023a243441b830f0a12013a08ec0f107821a143658ae5023903c605d87f515d21f5a05dc2cb006202ec078813d1219053e365850900cd04f606886cb078204b600c8509024714fc07789571a4e1b02078c0bb04321b2c1e0868515ca019a05dc2cb00621fac3fa87ef00d3141c4ed405f819a07b41724031836e03940f3886f11e6048c494803105b2382c666403183ce048c494849f19c6079c49480e511e60de4429836701be0dec40b834911fa23443e787f50d960f0410c829501e2222466685db0b02186c661875b0b3e0fc470681c5175a0b4c04e803106720cec1228247026e017c39989590ebe1d1c1e581810dee05340a8814f0dde1bcc250803d00d1017e1d58d9701c207ec05486610cce126c6868d6480630a543a0873d0e6a1d1c1d58d97079603840c08183031204b4018803d0176017c37a40f191e60d9c3e882b701e1048e0f387f501ca048c4f08309027a2222091c1e701ca1fd424f81231112335409ec8f306ce037c2d3837910a60dec40b834911fa23443e787f50d960f0410c82951592274439987370306062439f875f0df20ce419d8245048e092409d813d029a054437b89b90e9e1bbc1fd81cb07f2128456388e709e2249431b84bd0835048e0f380e5093e048c66a4cf18b521b3425f41238b4e079c07286cb093e0f0410c899b056e23cc1b3812299c720dc3de899a99ab20dc220899a8a6f14dc5cd4ccd83ce3892665c36711e506de1c480df071a079c43787f5036e222265fc68f041a0c0a0bac3070d1e05d2640c6af06ce0ae41a08d45060e320417082e3142e369c01280a308a12a3e1838a8e990332041838c9305f132c66b88032877f1b2c1e0838107120efa652c0090026307a104c229041105161b381448f33138c3cc42c18d1e0b0253ec2b914f932763548a6888bb116c22e86c884130834104414585720512648c6af1bb916e634685b8858f0db41634987872a261a352c4f70d492a6e3488a9a98f31a2c6d749f786ae27da032c36d00c918c647a863098bb172c4c242c1858236e25a7c68b169d2b661a78ad884070df41014c518a1a32c2029c0531c69166e18d859a873b1abc1ce46b58d161ad2616cd471b0904fe2c2813e983314fc6eb4bdf8d1237f25ecc67f1be522ee3458dd490871a3c6f544638b1e30c21b4c37111750a0e1b48c908047118c011408585060212233c2b718a108761b38e3681ef00dc07b8088836f0afc1c088a10612210c0db82e08067061c05a8108805b00b401941e781ca08745ec81e717b60ff433e8466846308c432d446790da3934340899f06d2089c13841e797b2087407286cb093e169c264841b07fa186c29581e7128a119a5eec3271481119e56d840d0a222cac11a846697b70c7451389d497b3087407286cb093e19e45ec89231ada17ec66e87f118ca22146bc89130836039c5e388e319da1da439d82ee97b319e410e8d9d0cfa21aa0c6c62303192f1e2fd8511090e119c08f84330cba290c6954a6386f6298a573ce3715cd2f16303858c944f17fc5134b67864e0c743ed421d81ca1b2c24f83c1043a01444b8869b8d362d9a028c5ed0c3625142cf8e150a2a257c6488b67090e014210ec21d18312be6357836b031a2b7430c86c50a6a30524f9c10112e10876072821d0a220f044f98aef0be6197c3da848712e2385430d8a6700a310e4329865b00a20994568c281056927ce072821d0a22127c4b88c9113e52986617862d14c1087633e80e50d96127c10e8b670d96127c34d43018c4e2eba10ecaf90202039424f830110be2d7406f8389043a0d241a68bc6843b127c0808b5d01be238c10e8ad1100e151c53186c91b1a1ab43108bc495a32f1c0808b5d01be052c5688ad310f12f1e6c488450d561ab456e8bc5802200246db4ad1830e0a544e88ad915a12b4e342830b056e381c4d98be318362fd401281b503e603743e08a10843b0dec1bc8807108a061c05a8295039a) (ReplayFast.packedGroup 6 0x174420986d1884e389c3a943f390d639341f985d708261d6451741158d96079c2d88507049210942728049022a19ec49185d108261b44055810f0e0e07e43b98cf08da314fc283876312ae03bc521893f0c2637e208ac53f078221ac08a8bd1070e392c1bf8623127e1ab461786cf8906200458d45b1825a21920ffc049039e295c283853f084a13940ff8181030e15e42a886d70f36252c61383f3094619ec4278c3115c5128e33d881287e7394c3fe41ff8a7e0fcc0ff8115079d1096489867b10cd073e0e78425104e237c470853f094629244e044a380d20f1c43c8ad9100d10960e78425106201242518bf1123620441a78387109a0de45248a110a4b1aac60c44a38a960dec4d38d8d0d921ab423fc6211b9d10960e780690a0e14fc1e382491492109403a865d0d561ab44ab8a0b182a0b6c61e442580920fec0c3834f084a11fc68d895b052a214223fc885070e20f2212c913070e212a1fdc80f0ffe346c40a43f38a7e141c3a3874b13321c2c36b810f0aa202ac2bb876301de255c241840f127e184c00443c78a0e298c3338cea839f0f0c0e783c583ce241a1e1c1e711b9073e0f3882d121201241c78849069a0e1c0c3880d1b46298c1bd81ce871f0de456e8a110d56310a1c3c295194228ba0e7c6ab0d5a1b24310880482eb05d41c7839d11c205d41c7839d093e18c45f881b7106221a448d8811070e01240e783bf81661ca21cec6af0202141c29f8797127e347c24a84930c42184c22a8c0b0012004c3f1438f82ea1abc1b3824f8d861b143098c1882eb295c0f3890702022d72017c02d07120e3406f802f02ea079c1278cdd11060b1e3578940849f336c43f421d883233ba0bac02d0712037c1c6817511060f0401681010712037c1c78175065200bc6b980a682eb00bc1c780a70d5e1a1415f85ed135a186c55a8b8b0a9214e425584a30b4a16740ba81bb1b99029e0f386cb10ca1a6c710402f871a00bc053821d19ba220a10ec6af0a0e347c330818b8bf61a7a053c1e7071a019666e887e805f040436583c1005e0e3c03281e7014e2372032c101005e0e3c36583c100ca0f0c1e280a703ce2194484882d120e073c2eb80490f2e088c406871d016624e41664065820200bc1c7838d07021b2c1e08065014f1abc27b84911a3e1a0c4e1869f06520afc12289950b621062032c065014e240c71040a786921abc42b82bf163a2f44499825c80cb1abc0328e2103ce1e5c6328909105a20342e28049030e062c6fb884880cb1abc1f9821c805f1abc1c681010d960f040f3802f11ba21e447088f50d0a141c29f893f0d3e236c3258493148e15dc03c8566805f0194053838f078e1abc1c6838907020e7401786d1058e012452b847f049e13940598729039e2d8c1b58e50805f0194053838f073a0f1c36786af071a2d6452b88f500ea01241df84e50e5202cc3ff82bf005d01d641885070a7e24fc46d86210c2632ba017c68500920efc272802f0e5202cc4098809102201d41248814877f19ec489439d83ce0e3442b881d10d621843d4886710ca21a434282bf00ea09244364065871a0e041a4839d0202079c03283bf058e240c7108357049d0efe080806506921abc508883a80cb0d541ac885710ca01943fe439d871a0efc29240a787120e3c1ce83fb14ae19ec48d8425109d01963428065014d1b464188af91035093e35787fb1022093c2838d1e88ff212c488842586d614fc41f43fb8d5e087641d821d14210e761c7838d073a221433d8856873b096c1c781e707020404342839d104e217c46e829516c6029c4fb8806873b1a1412d838f0702040452b80a707e619ec5ac883310260a544fb40a7857e1abc2a5836d073a1b1c1a080a716fa324c18143f3903a21ac43485d70092062c3cb81870ff90e3e1c683bf06ce149214dc4d9132214b20bac6b7117d03de183821902ea08342f380f501ee090c582418b839a0fea03ac38f07220e0420984e50092175c36887070e361d4c212842707e601d414d818b181101d603a875d08fd1b461c0841303f21dcc53685a903f61b4447f83028deb0aec00a46f381b2031c00a41b7836e2382377c8e11222220c68d891c8c6f256456644f18c4a196a017cc2517da00ba250c99912b223e41d543fb852a2542187c8f11a85092628389b481f313dc34180f8848b13dc2488c9717d2111c2908b7a836f1394488414d8a6637ba027c5fd1432296a016c02d0fea053402786cb0782006429f850912f209140db87b30492048c4798ab501960dfc35586ad027e2e6a124c02d0fea053436583c1003214fc12286af156906de20581b6848b00b4027821b90de19ec49241b7819e12ea0a6c04f005a057205dc36b0d9100c63118a78805b02ec018814d005905a620384b2829b1b2c1e0801901e2014629f8151135900b601883c10d9602ec0788019049200b41878832805b092405d86cb078203c401689b5124500b602780bb0062014412486cb078200644b388851af214fc48180f115921ccc49c873f07f6037c19d8339005a188c49f865d0d561ab44ab8ae5036e37e2016cac90e6e1be43998939040223dc4278b63052a257412282cd043605a40a6802c87f71abc5e4893f06d6184c5b18bd5059a02ac077430f864e04a629f8a2702521a8a124c04f017600c433d8050836f048457d41638046))) (q (q (ReplayFast.packedGroup 6 0x19ac2c1814d125d015e20185f703ca1684639865f0cca1614702405380a6024c1e281e7005e015c2ff80530a22289c18e869f0cba1b146cc86c30a6a201430b8a56822b208442640a38a1617cc00d405780ae014c049c02f15421974127405781460f1200ec8f109660ffc6e5401b880610dc219809300ae007400d8c72814f0c2c34282b717ea020c1448bf3132d014e0178c9900a600bc08a8161048a21a41e4850b0bfe029a0b0c05303ce00bc08a89070a16329a08ac02f005a04041e081150a1605842f9869f0d4e1a140f08cbc82c3014c0b081b710d2014c1e441b780a600b41b3837906f6037c0e7883082c300bc08a850b0d0a1a7c2fc802e822b014c1e240a78e42100c353869f083610dc11a8cbc80a700bc016810100a617cc62f848712e2186c11883fc80a700bc2888bb3014617fc632869f08361984053853f1356014c0af8c6280a700bc01681010782121c0298a46814f14445d985ff18ca106c5e340a3805e27cc016404196560c744b8402f805e247c02080a70a7e13cc051810d82d22ad2051c02f0146086a053c02f02ba028e017891f005e23cc020802f11ce00b41a488a106f20dec4298817030e028c30d8441106e0a541e5874b0e163184486853f09e605a449f40a3805e00b41bd8817030e0de4429836701be228402088e702021b2c1e08925013e20dc051853f092213cc4d08c8309662bec08a82df0892120c2308ab1148e01ec1588241149a195a04fc049058d0106017891f11e600bc020809f10a618a44a280a70a7e24fc35586ad1736101c24185a304d211aa053c02f014e057204fc0a7013e0104017802d02021b2c1e0825b06fe151c30d8ab50cce1aac3568b9b0906043428e857705a215fa086c40708d6058425c40a7805e247c01788f3013e037c1c48041005e239c016891709ca0d241bc837b10a6205c0c3861b088220dc024829507961d2c3858c61021e2434055853f127e199c355832a813f00bc48f802f014e1abc020861b127e0572020c02f124a053c017891f036e00bc473802d122e139447e87cf11a2040436583c1014e037c1c480a30a7e23cc524834906f6214c40b818703fe2224073895b159a0a4c14c87350e721d0438783390676043408482470272027c02041ff8a7e1f4415b830703fe355417284b903c6103c3108b3f0906082417d8d591432363c1dd41ff860e0adc29f8a4911e6036406382df0f662c9c102865f0cba070c02c893f0c12193412b8d01047106de017891f005e028c473802d106e249429f81b701be0e24479814f06920124524837b10a6205c0c38386836f00bc49280a7029f19ec43740a7805e332a051c99b005f00b408086cb014e028c01784f7029e1a941888cef02eb26d420c414f89ee306c188814e805f07fc05180a7005e00b420b827104ea06dc3678cdd10d224443658883084a039c55a81750a96204213ac27100a2028a138c1ff07e6028c053850704b317ec34f86610cba347a113c6810bd61a7a0ffc0a3014e1b2c18e81ff0d4a029c4ea802d014e028c0ff81b7063a00bc66e896d177e198c51988e1044e244448d8883123a039c2e48413159a1cdc39c87010e3216a436684c4844f2444441884d0c6e1d1c13a837b176d07fe18e8bdb0a0e04a2051c0a70146089c0f381ff0bf63192113c0a3014e1b2c20b81e703fe295c2db852b0c360ff44a98029128a089c206827115b505d60c380b31379028e05389d5014e028c0ba868312d9087618e837b167a29bc16287a282eb029c01681010a36329a051c0a7063a00bc0168c1b1b3a0f0c0f389051212242c27285c90826028c06f806501ce2b344b686370e6e1ce432e87470e021c6453185a9098220343668b0281471abc1b382b9173a135c3628d990d8638a429a80a3002218241a240a782ea029c341821d09ee26b2122c1e703fd08760ba80a709920f120bac21d005a029c4188101078213f412281e702ea20b2122c4fd0d062ca408a81e710590876053802d02021b2c1e08259043a0e3c27b89c3136a0ca420c82448b63246c1cec679120d087612c80a7005a0404365838f09ee270c4da830b04390e3e12c83c4858f0d341c34259814e00b408083c109fa096452b8175873a05d212cc0a718ca171427e89b50d062ca40168101022a0c2c0f3838f11ba2d74485887f1092012406f8295161505d624889a1190614fc46d88f10966112458d846100461164364815f01b6291c1bf800f174601ec04a8258822b12444d08c830a7e12cc16d84610d91029e0168115014e037c0ba81e7105a01444184175882e1b2c16381e702ea07fc2d886cf8bda1a044da8cc3155e12ac20386ad156916c630d85ed0dde1a144d684250d82306423ec4ab154d109633286ab0d5a2b6c6e741698cce1aac3568168858f05d42f68e1512c20de41bd81cf922220444268883052a2b620bac6cb0d3601462838050814f029c41881e7058e20b2053c175014e0b1c47082c7036e127c0248e150c622e2c1a48bf110d2204442680b303921ca20bac3671c290456017802d02ea037c0e78115129a217a08ac6cb03ce045441688310a0e14fc03a86ab0d5a1b3c60a4115839e04541f9c869079319ec48d41ff9c42219208ac049039e079c0ba81ff0b62141c29f8249084a139408a8181030e0f242bf857908fa15441f9867b1246) (ReplayFast.packedGroup 6 0x16f42dd84cb1775082e1418cf70bf618e41498d131546334c49d866504162a2c68483b8848b144452586a30bfe0ca2121c5f91345029e0538214848308640808283008233dc12241c784320a0c67b8887082615442ab84bf0eca09d433c86fb0e022fbc4428611048506ce4da85e30c72355c2e04157959232145d241418d26278c1208831050606aa089c6110b0619c4306849d001e094a07ac2b71a9e0c1c3d2405d80ba0d24089405d81ea013c56f805d009e03d40a086bf0cf237820a0c14102960e3c02780f513920e0424f810112420cac45183831116265c5f183931365017602780f513921b0c360852f15be050405a8187009e0e3c075825d09c203d446a89010fa60e041b38379114621541c2838311160adc185899705f603840fd80330e121c3c389838702ae0cd402e86790de2249c0d98cdb038e20e20a0c0f5009e20641e1838f04ba12f44e4849f15be03ac1c0837b14c630346cc81410a76228c4b583830c0e222c15b830b0ce229bc24e43c3809e03d44e486c306f62b7a1c7c0f5009e2c32089c04f01ea272436186c51b32044c4904387830e02d40aa425d809e03d456f80f5009e0974490434f86920d341a789a884bb097407a804f1232026c58641138a6a044a12ec04f01ea0e3c4904141857235141b383870282366412e86c2871f03d4027888b0706228c1c089c915be0cae15c83670d8a3664361853504bb2df44b540f58cfa03d20a6c2e7029a0b8a07ac0f504ba21a407a825d071e215c345804f13920e0469886e10c6a0cac5e743bd8c42153451d438f81ea097424f838f0cfe05721c7c0f504ba0e0c42c838110d2039c02789c909c21b8c2a88b3b0ed21bf40198afe870f0d9c1fa42c1946a220a12ec67504b9095e22a8256855b0de44fc425d809e272425e8381093e097415680e1056e013c5ba868b1392138425e849f020209a416086e3102e15441c742ad856e1a2c17e8303060e28f43718c95042a003c0df86710a4e127212ec04f13920e0424f82ad070e198c33f88890706037c1b38c9111e609745384387809e0e1c1de8bf1009e27242708381147a1b8c2a884c10f5e1da405a873b0ffe205c40a89e30ff2080417843bd93920e041bd8a710dc21b0c29d86350cf22f521c3c381009e272427086e3068a15441c3838f830e02d43d743878ffe0e0c06f8367039d0d161bd8c32855b013c4e4838101ce222406980eb17b228f43718635110e154444184e102020104698887917de012413a845281eb0ab41c1838101ea2204027868b13921b8431a89111a623744195c6210a8628ea134c68b0dc21b8c13489db12c215a432186c081eb013c4e482ad07022a1c4348381070619d407a42c186f6344453886e10a4618d412bc011194903d602789c9150e0b0412b891e80970adc54780f50095095e34482568583013c4e48a8711050ab61c082ad0d52219c44c8367057229c46cc86c316be184c6e842ad87020ab4354889b10d20e0416042c786ce284a160c68906ce1b8c3708d990aba18d46e742ad8d522a1c433889906ce36643618a710c2614d46e84299890a0ab427842938bc62d0a140c30b139a274a13ac7650cf21bec38088850c3a090e2f68c6c835713f41de40d393c6207a04dc30b1835018e49a854512c5012e1838b7904322e6c298824314321214031804b05ca026c06981aa84e31b8c370855b1b5909a64b08bf913b5095e4cb86e3099a276a122c3fb100d090648b89e3105d073e35786c30d8a36643cb81ce80c3115c030423b8d5a004211acbbd0b3d08c635685351569084e3558df883ff30fc36441cf8c262c3a0dbc00b00061eea0a7c02d009e024e3398908809f19d4016402f8d960f0400c80e50fd500b60e7805310fa073c0178053005a249448f81ff156900b6029891f005a014c479402d80a6053c02981cf10fa014c48f802d00a60dec40b818706ce037c1bc88530692024c44481cf0fa200bc08083c10a0a07fc3608123090e27bc06380d905b615dc0db8a4702e6023c3d98917009e256c14a8836841317bc548409380a60f040168101005e073c104891f080614fc6678505012624bc25d866f0cc212542498d290b46335c5d6802506621ecc0da8bf48413014c104891e841f04dc2a887548413014c0e7849f041211dc40b88f3005e073c28280530246057c4f7420980a6247c01681870296014c49281cf005e04041e0853f0a0a07fc091848711e624fc4f78a470aee06dc693862302e601ec2498853029e00b40808bf30692073c02987d1005e1b2c1e082db05be22841b3830f04760eec160883705f224a414a81cd03f6172c4a783ca83ff141429f86671532218a0f0c6af06ce1b1a0e7c053005e1074016890d039e163c30d85ef03c222241c680e5090e23cc4a281ff0cb6194c1a48a67102e0a3c1408265030e0f2c429874712b219f4437875b088220dc1098acd12ba11e20f0c02f00a624340e781e1102e03940ffc61b128a151c589886315690786029891f00a624340f0867d10dd07860e7802f00a624342f7861b128a16741f88a67005223cc243865b04ca194c140828f069200b405a81870d960f04450875b08820d9c16c83cb056a1d2403c80950ebe0eec54d8917041e138458341cf80a6266a0dbcd270d7e2ada05dc62301750586479891e829b077c19740938a0a)) (q (ReplayFast.packedGroup 6 0x45607384db022a04246b787070aa207e42604161878200c40b084f7039d05863548293120d02c6018880d13c617ec0e787fd0946186c51f847d08e900ce03188530066205a056cd7b1b7900ce0c38031121a222446887cf0d521b2c1e0891f02c200cc49f853f0526349c48b84930aae14b409b80ad01be0d9c19f886f147a1b9405989290c8a35a42bb850511cd02b60c3835915b20e0c177873312b21c4c39f8747066e0f3c123825f0dd6054c3ce80b10159087648384f71221015e282805680c700c411380630d52087466e882d103a152c51f827480c7089c48f8031121a1aa449f86a90fa209c4693861300f6155c03142458cf6213a113c03104ba1b2c113822b103d089e01886a904ba0874134854b11ea037c51f8245044d09d633d8832848b1b2c07586a907820f141e4422780621aa410e83830782207443486cb01d604042838245140e089c42f886710da039c56684e508262e52134c0310d52097410e80310d9603ac35483c1078a241a10ecc0d0a960874416425d923e00c4486814b08ee222435483c1134e23d449f8c0d070e0d2406f886f122e0e0c56687330e7e19ec19d8925026e34a42ab8754831703ac0c5424b89e631c2120c6cb01d6282a115c87f110617ec315421590ca21a428381cf8bf6292a0e3c5f1047900ce48680e101ce245c6b584f3141100c60e7804f038e00cc438835510aa0d5c40c80311241073e02781c70066073c45189c9069d073e02781c70066073c40c8359049621520e7c1c7009e24840278344838f00cc0e781c716da013c4e48aca839f073c0e3804f139200cc1a48a11006621341ac8810839f013c4e4803306921b143618535069239141ac81ce838f00cc0278349038e272461985651819071e4e4834914e20ef429d86c31c8a184c1aa8bce836713643e141418c8e15da08ac0e7137900ce33a8033009e24b4019804f022a050456f41ab8a4e159a0a0c0eb05010456019804f15be013c0198921009e00cc44580eb093e047c474896d1072045448c8d1b1256223c4e94115809e13244e9409b91a609c2031c7d1126a018c29b896280bb178c19a89b504ba18e44d184cb05ea1b92019c09b1c32026c13a80331cc22582019c09b1c32026c08a803304ea09040c3805d093e04044da89e30a3633dc2178b61051e0f2c3a388830c6e244208ac033009e09d407589c901f7178c4da825d0c722efc0d9822b17be16e46c9866d0b0e095a019c03301363862019c09b006634dc13a804f01d6090405a818700ba04542fc82430d3e050407d891507fa221a07dc275009e272459889e3013603ea0a0cb5b0c360b641f985a50ec210c44a583fa822b09d44f1809b0066013c24f81010a3634fc02789c9022900ce04d80331c31034e33e886c8067034c13a8c990832026c120804f139200cc08acb31123a03ee02e8883123604544184033809e272464c88ab01d602d40a5849f0bda27345ad8ca30c360b641f985a50b3e1d84521866b0dfa153c019855d0885034e33e827513c621a404dc275009e03ac04d84e109d6034c141811f0656237a069c275009e03ac04d84e109d60404141811f0356237a04dc09b0282013c13a80eb023e127c2f6861b1b86071a04dc0d304ea381c13a80d30136258402780eb0482052c24f810119ba17b410589c904d22b4c1db837917e603ec4aa8c5884170c2c15b899705fe0ed410a800f000e06d406e8c5881a7013c4e4827501d6090424f811f028e034c0a0861b0bda071e4a282348283127c52b40d38782082c02789c90526051c075811f02820ff406988790092071c401867917de08c444243fd80ba10920a0c10102820174440891511be31843988ac880970adc682868b0fa2148c17e86e30dc205f431a80890096158a13ac67504e90fce651861b0b4a14bc579427584ea247a161c68b0d8a28ec65186131a4e125c2ae852d0dc60cfc51b800f0586163462642758cea09d21d9c53508a909c63458b4504e109d60b084370482052c1d9804f13920fcc0a383fd0fa21a2c24f8d270a0209d431a807b00f2123437086571612251c15b8113133510de24f823113350fce0a383fd0d1615645438803076e140429a83f287fb1a2c63783af1bc50fce24b8ab90ab213ec296841919e6050a1d9c67507f90e1e1f98a3a85272a1c2ac8689153a0a344018ab9028e0ecc1c383b9052605ec20c84d90cde125c12b43b3828e1a242ac8803150e12f41d98bb50a6a125c296833f0d89051e310814687fb090402e804f020222244e483fd1632245a212c0e719610ff634485591572200c280853509f6106414d43fb92de0f2a1fac3b70ac5090633e8240878b151c51d8797077a184c1e28b7f0322155c1fa8d3087e71a24543855907e605c41faca9d051a0ee21e2c54714761e5c1de861316fe155c1e243f38d1215641e2c97d1539090612083c510d10a6e24b855d05350f1612087fd0a8e28ec33c8c3484830904408824106f6013c4e48c0d0a76013c4e48d9909a50f0e3098bd48727184c12b438782e20ee2120c04f068a0e1c40b804f01d60d14120830b139a2fea120c9e30ff20a0c08081ab04810e3e2ab8a9e870f013c1a2898c870b157c37143358bc632344d1432b8d16306c27e85591ac633d2149c4870ab2374a13ac68b0fa22e6c5a286b104e109764da85e30c72) (ReplayFast.packedGroup 6 0x17ec1fd86a684db34ec0fa85fb0d4e0404136851b115a34ec0fa89530b6e2f32136c1f50bf6030435341f5877a2efc45a8823114e09b402085ed11660fcc08e89db0d461f8443a868303e90fd615b8bea84db0fd42f688b307f619e4456826d11610fee28a88b087eb2efc45a826510450ef65df88b5104617e413242478cfe1b2c2f682471a7d0d1630c87c48507132c20b41258bf20492132c04104b2216c08e89610fc221d409288a71a36300a110c5d10441096602082319162141c5e94125980a010652582591166275c34f865f15b6197409282830d4e02941938041078a08c455a8a8916b61a6c5e58a2b090e2d2c21c8aad04ca0244568425984b20292092c0a514960062052c8b10d4e0104632869f115e19843428875077a0c7442d89ab17a5010609288a7014a216c08e8041116102b6048807b091634f2052c125114e32644588bd3024a229c05280ad0689049609288b082eb25ec166413181f213dc0ba4125826222cc0928259823a0fca092c125115a04c45e64125826222cc283812504b20c2c1f942598262141c141841d10ea03e44578259077904c60988051115904c60988bdb07e904c624f84c9115e0a0c2f6841d10460fd408e89610fc221d45c6813087eb19f442d43f38cf6216a1e2c9ab0a7e198463f869e877b208c3f08971136a229c098cd1b1169049653d826c803f007c092411d826222b4068831f19c2047400c41318262006433f8bcd076b0c7c4e6413192be2f32097c2e5025e04c40f681a300b50cf63408e4e854f1b2c075833c83af346c48240878b022b044978abb03ae021a0d5c173035507de11e823f054e07da1bec04f0fd50dae2ee89d7180e141c44742ed8e861cec176833903f638c21aac3710cee1f6a1a3c5391c050cf62ab8a9c86570adc1838a8c8623199433386ab186e348431384b9014a168a053c30b056e1a140538bf485a700b448780310fed0b0e16981ed03ba021c6ec426b867a0a1412941f59a3622ba0f8c1f110b50296188885b014a07c633b88b6837314fc08640a5814a22cc2f6835503721aac3568407198506ee28580a30f6a2bb20dcc5ed06aa199435486ab0d5a2b6c5e540a5814a0c44012858f03ea06e40dd82c303e209ac5d1832b1172252465b84a90d810cae36583470032141c29f86c106561aac356812116362f2a1a3c37d01b5029618880a503ae0d1a1abc67311650d1e42d83458cf622ca060c507116102961a388b701560b0c1a4831110b60714166872713322564012878f01821f8405280a106ae0994135836b111a0d142fd8cdd0caa21d431783950db62b342a888af0d062ce21abc347116e0b0c18880250f1e03140fb837f0bea1abc1aac61b0d8212c4256859d069f197c4d64347862219dc42d43458bf618ac45843378d921b14356861e866b13dc20b432b8cba2b94354801886230b7c161c2c3116109b641187e10492282c342868312e222d4136887485ef13cc66042c38a7e1b2436286ad03090a8633082938a7e12ca140c5570a6a258a134c2a1192a08e212fc01f0d2d0496092813084bb0e0c564422b8a9629ca113c0491c45085615b87b3183e0c2c6a74203958207740f683ea839f232448f41798d6614b20b0c1b503720bea091c4130b9a16b207bc49109e633aa056c505090e2b0420d8e1c80970e0c566403380620404019804b015a20b435486cb01d6188c51d893f1a9a152460a863510062f640bf856301ee02c2056c0330096048c66e80ad031a0b2c35486cb01d6188c2fd82a71476353432a85490c6a2dfa091c04b0062278c10a40ad80621aa4056880d0d9603ac1e0806513c6284431185fb19ba073c1b58a3b140a089c22d85711932153c24789430a4502b61be82031b421b0a03ac6cb016101a63b484be80c71b2c69f404b806600c448686a90c4624fc48f4033809602b401980630246058403486a90d162a8403a406980d21aa434583c1147e371429f8539182a185c361894706fe2f64371860b0ac605e41a3406980d220c210ec2b706161a2c00789b7036a06fc62c84a5196d078e15b830b0d16381462c81f3000a36a44db4161809633740194123809602b4019810113860c441858a07106103de35489c30622124427b868b0d962a8402e8d3f0832236c4c585490a720bdc60a863517b102b6018804b006620b41758064809700cc0318837015a00c4486804b123e1aa4345853f127e1b144a38d311a4d012e018890d0782040415b83070d521a2c3e88b271c0a0b940f181e51aaa19c409181610a3e03dc29c804a81ef28ec21580f71789058635482b70d161f445938e05060e355417281e503c6048c25a80ef009723b402583f51005048e29f8147024612e4282840e81ef083469240ad80c600cc41b8031121a1aa434586cb015a03dc4a38a3d0dc236fc16140f78d521f4463c82b100f602b4248868b0d960adc183867101ee0b0c47686bf0c6a162c32a8e0505ca3824114880a806700cc41b8031105a0584283883082c31b2c0758aa10d5234fc03a40b181d62a8427b8d3f136a106407c40338066018c05889e30d9600c411581610439091e6e286a90d96186c51f8d4d19f9087611381870d9600c410a80b3043a17ec31583c8843b1b2c2fa8a4b0c56142c10e88e11bda039c6b4891c844f061c36580eb0062219448281cf0166))))) (q (q (q (ReplayFast.packedGroup 6 0x227c02b886d172e19ec05583c51245028e069891d12161c5c29f85070d3e063c25e841b0d460c8c02b886d014606e633d8922831f24744858507122a11ec17b8491031d034e02b80d283370dcc1c540ed80ae21b41a486c511f61b24076889f0c5a0d44428418f998e10b420c416b8d5e0d8c36240c386c2045c0cd818f0736030a08bc3e107ca0acc1cd4113864a2a5a07bc5ed180d03ce24884f9096903262a5861b15ed015e48e80c9116a03cc485804f1256015c3578367022503ce02b836711f614fc48e4057822e032445a80f7005a24ac49483fd113e015c44386a901e6214409f87f3077a0a5448e853f078e0e1c40a8ad9122904fe18f896481e7032445a80f7005a24ac354811706f21b143618d9b0a7203ca08bc0c9116a03dc016892b1252242c018811681ef227c48e80f70cea242a089c147022629c207bc0c9116a14fc3398923195204343f9826d01ee1a540dc850508822d52086c53f0a12043207bc78b12961dfc4ac80c9116a015c4438383159a2c0c48a80f7102904be24385051c3903261b880c882271b0c29a809081e718646e340ed8d5a1aac6e340c9923a032456186c90d5a1aac3108dc68193150c29a8d0b1b8d030e15183de8123184c6e3405981b20ba202bc057060a1f341b8891d00b20e8c1d0897280b30f7c1f082a312e5015e45a8059121600c43f9830900ae1a2c48e80c3056e1f3435480c90836051c138848d00f601e40d182811b8e31bc309863510062acc51d86c30cae15a41bc8a19012204d40898601019a104421a40c981e613fc2ac84d1169e106202cc05900ae08ac48e82b70a7e1aa436286c106ce18843098dc70d521a2c2ab8d31092608a202cc33900af22d402c80311216015c06380c9065620d424a80c3125224ac374891d056e14fc50d84b510a2141414a88e516aa2b3c3c5894b0e4a309c50a889f038a0d9c17340c98186078449440bf89722294207405980ae24ac48e88b50fe601640a785090a7e25e202cc0570fe603b405f83091256247445a82b70656058433080590a121bb40974057925622d402b8059809e242a02bc0c3125222d449586e9123a0adc3e681d90156036406480d10efa20543f98187027e0c1c0ea820500b2015c0f040598fe6239402c84ef0b8a2b5456780e10f160be44a586fd070205aa09fc8b5018624a40ec80d10fe6032440a80d90efa24ac3748835058a07842c2813f0e961e0c126826d0d2909362e28a2516a904fe2c280c31252061c37482b7181e0eb444f885106ca04fc53e824d07fe070c17a834083b3030c49482b703b21fcc18482e5058b2bc40f0c673124507660618929116a24ac374891d056e268429f891509ce0b143c5878112961c943b881d9102a0dec1bb82e7196621440e28af1106a0a546138923142a227c2ea88e503c22cb430783f10b210b160618929116a1ba448e86950ce61714491832b15e22d542828c7283b3061c06189290dd20adc607889f06ce0b9c65981d9106a0eb442842298ce20edc3aa858d001e050a0b0c309056e003c0768be705f9030e34984251216030c45a802d006224ac08bc7f319ca2472061c42506160adc16282e105c6009434286a10d46045c061814b01ba028417f822907e9030e162830b0d0a0adc17182e10f9a20540618161169a066c1d1442586160adc16282e105c60094342898301a21df40dac1b5138626da162c30b0d262474212890b0e2e0904162442586161a14351891d0a2a1fcc018837111690b16495802d1169045e1858685056e0b8417189ff004a045c3be82c507e90dde1bb81d905cd032606b80c9121600c43f941d983d207643be44058efe1a521ffc6b90d6e371a1fec929005a03aa1f9c02d006624aa1dec69300661fca19cc91d0a7e28fa136c4e709de247448a8ccf11c9052602088b6827714a40a440e9881607b407485a282730cec19c813902762e6202ac055019e0ef448485ed04d90ef633d886507e60c941de81a5120d0fce33d886506e20acc15189f103260c9454b83e102f60fcc1fdcd2d1a5d0fce28a8906877b0dc41f243218bc618e431f426d9b0e241a0abc41302ad033e192850f138625944b386a70cc217b42fc801f01a20c944b286610a1e270c32e86a70bda17e44b3801f019e12cc136867b13cd09b668f891a819f033c521840e803f354425b8005003d015602a8d6d120d09961b98a1080ab0c9402a4259800e077462441118222028464542318cfe2a820fac40507fe3722092c6770ce621aa08ec357116d029629f8505129224fc0a386130182029407740c188aa004c004801107d20fb425940a58a0a252429f84870aee2ad42ab8927164a141429f84870aee155c060888b129224fc31188550aaa24643ea86c50afe051c30980a5069206040b980d106e20d9c16d82df0fee22e452388a312b601ec14a876d1071030628289490a7e121c2bb8557156a249c06089db0e210306282853f1292121c2bb8557156a3222052c15f135e03bc337866104ad01060fa80a5104608c442d811d06161f8443a8125114e010406088ad026222bc68d88b5049222c2060cbcd008307d4118885b0616029441181250bda010413288b50182223c45842318cf622cc2f68258814b07d434983210bf6029418e823110b507d60fa85fb04da1a0c350426d877a09b43f043bd83ea) (q (ReplayFast.packedGroup 6 0xc9c4e681f6836f03b43e885fb007200d419189e4836303b43e8803b006a17e421c418f81da1f440488d1b0f3e32b433d87aa828f0c8c4a9410d81da1f4401d803719d103b60a380ed0d560502076c00d0006002c07680150a6a150c22a40ed81da06c43ea86e90f62043456183710d5a063c36441b1947e06c20d9c6110ca506c633987ca835f1a1c1c7418f8c421152097c0490f2903d6344829a81db00340058003002a19cc3e5861b01da01dc040807f0cea27c433b87ab007604bc220853f16a624fc34a84db02d103b603b808100fe19d44f886730f9619dc3d58091001a000c005878b129603b407a878f031e0d9c1bc89eb0f4e0e0c56b87a508821f1a0c7c00d0016000c076876f14e2051e03b808100fe19d44f8800d0006002c0f040f592920034001800b0ede0dc44d286c51b32185c29c845481db1dfc4cc8077010201fc33a89f10ce61f2c33b87ab01da1ec41b881470f9a063c36a862f01e9063e048808100fe01dc006800300160e041ca893717fe1abc6a2818f04c20d044c98c1d04a9051e4ac8077010201fc33a89f10ce61f2c33b87ab0122000c00581470f4a2b241c08395126e2ffc357818f0c36359a0a3c03913bd03b63bf899912b219cc3e586770f56024401c803500160e3436a862f01da03d402b8ac90f4a06bc0e340f58bb6344a076c99901220e3436a862f07821b2c03b808100fe19d44f886730f9619dc3d5869305d600ec01c80ed0f9a160468985e10b860cbc033866101a2345a076c99901221b5c2a889590ce61f2c33b87ab0076003401b800b15921e940d7831b193e06dc32f866b159a06ca048c08100fe01dc006800300161eb4048833301da1974342868b0fa21f5407a878f07761ba41c48da70cee19cc33a87ab0f9627c41848307036e1e940a3878b12962c0c61384630ef6392c4c440f581ea1eac076865d06e22b0c3618d990f8e184c1d941478f5a03b434780570d0a1f442e78691001a000c00588cd0d29047e32e8a1081eb1eb4076868501e903b63d6811f01da0034001800b0ede0e946d381d9028e1eaa08fc0ed03b206e408f80ed0f5a0034001800b0e2e005208fc7ad01da07643d586cb0cee1f4408f87c6828f0c3407ac6770fa103b604883330f5a020403f8039001a000c01b800b0f1e03b436583bb06060adc05187aa81db1eb401c803701da03d417f82b7021903d6076800d0006002c11480ed0f5a00e401b81b1028e03b401d800d0006002c3b787c704961f0c05287b709c61e3c07a85d90d2a1e2c4a582190d2602443d68039006e06dc198846704560c0c3bd8381160503d63d680f5021903b6006800300161dbc3c787ad0fa2089c18981b7002a01dc040807f006227c4006800300161dbc35480ed0c55089e3e887ad010201fc03b87c7044e282c4f84147801a000c0058015001a002c00181470f461eb4126876f044e19d43e8424d8f5a051c365811f0fa200340058003045319d43d1411f801a002c00187a3023e337434d8204844f00e4006803712ee06dc01887b1061a0e9417c41478f5a0034001800b044e1f443e385070e2e1a7c3c7802d0ede2524076c53f1476141c0a380ed0c261152113c00d0006002c00a809106660034001800b0a7e089c3c786e90ede25240528a3b0d8a328c0a38613081e115455e85571a62124c0bc815b146d089e0ec810c840b19e43e541d98f5a000c23383051a9d02463d6808100fe01dc49b8091006e00e445d87d5001a002c00182bf06060e643c7802d010201fc03b81d9036e00c44f886770f56076c0f0c53f0029076e1b388fa83b300dc01c88bb0faa00340058003057e0c0c1cc878f005a06c663e810c81231eb401b803900fe01dc040893711761a1404883990cba1f54006800b00061e3c00a87d103b214fc33b81b10f5507660068003001605d602787a281231eb432e807f00ee020449b800b012205d40ec83630d8a264c42e41d980fe01dc04089370f2e02420bac6910f861a143e8817509ce369c34780570cba198401b803911761f54040807f00ee0034001800b0f1e00c437489f103720c1c3d285cf0d2a1e2438281d90a8233ac62a850509721edc1f8822683b31ba42e786950f16252c006800300161dec0c383ad0ece0d94005800d00061ba40c383ad14221d9a0dcc10d0fa1063e040800d06da26241a0834316fa377c22a41759b4e1a143e8879f0612043633b87aa81230034709405780ae21b404881b881a70c9460d409181a6242c048810d1239050630986c081db14cc15385570281028e33b802c81370a34320409180ae21b404886771251024634987f3123a015c43680a3116a00c41f983fd005a240c4858219141624ac4a480a50a0e14fc1948a071476239468180ed013602ac3b180ef1486024204dc7f30092247402b886d0f9a1ca40c0809a81db015c43681c903b618a442840a3923a1fcc02b886d01a6242c38b85070a7e221c0b580ed113e028c330865d05422e3c07589ab138a24fc07383ab01560dcc39988510cf624e449182cd0b2e072459b883481472474069890b0a7e03b438b88870a0e1fcc02b886d0d461a7c1918835031e12f407380a311ca340c02481d912563274538881506e602cc68e817483b32474069890b0a0e1a8c19188350fe6028c47280490e2e14fc34f818f097a340c44380e702d6) (ReplayFast.packedGroup 6 0x167440882c305ed05460cd8c1902a20f2210fc50f16462a4c0b48c7b166907461b9833716a227ec36280150c5a08ea0cdc6ab03a2066c0a041d18792185c2c18e5a83371a4c01688b111c2066c32f8685057e1a0c4418911082607443f7850f15260c942e28a7b1062080433d85ad12361de430b873b0896365c06f41d18d2600b4458847d10620f2430b85f50b3a12ac59b419b8d2600b445886ab03362134534881106b62c8c3f780b305860b24418804903a2246c30b833905ee12ac1f941d183a20b3439586f90bae087c0fd81d9078d0b26191839885871a4c01683c9016622c41498831039200dc024872b0df22afc68c89cc853b0a7449042a9877a238214ec24707910a4e1918cd884f303ac55040c381a203ca001c0030185045e0018116810f000c043424180060b0a0fac00303e9078e00181e2842b000c250420d80060c3a08cc003023106e60018d54836f000c3f141b1800638120d7c0031855063e0018a4482eb000c5b7415580060aa20a9c003143104e600183a2822b000c14e410d80060fa2076c003089d02ee00184448123000c5a6408d80062872044c003168902060018a8a80ff000c52e407780062c22030c00314d5012e001839a807f000c044403b86a604e201bc35b108d00d63748da48057000c1e0800d0f761b2c00c8445089e11440408174801b000c222844f08a2040401b8b9b001a00fc0158034806f000c01887a307da0fbc2288693005a1dbc01b87910d6a30640254037800600c43d180610f1a00ec349802d0ede00cc10c86a901d604041e083ed088a113c22883eb05d62dfc194803711ea090466f878517e20452030c0030d2600b43b7803307de0fb465b86a901d600c43d1810108a20fac5f2821517fe119c025803708ea1e1456c829516621d9a01bc4f7006d00fe03081010ede0244199803f0095018600180310f4600fc3f1402b8dd201fc015803f000600c43d1878b1296111422784510fc631543bd8c0f06b2297c05d8766807f000c01887a308a23062015c00300621e8c03f86e90f161144015807700061c544a58031088a113c22880ab18aa1dec0c38c0f02aa0f3c52f813707023512015c00300621e8c03f86e90e2a1bf44a584450e8a00ac22784510a5e1f8c0558c550ef6061c60783d3079e04240878a5f04f20e041c6839101c202346a2879119021c0c09b876b0dfe054c1d6803f00c100d637480348123000c3dd80310f461114227845114be024406d8c1903b502463dd80310f46000c2288445089e23d452f40818a123064060404b800627ac35483ed088a113c228808115861e3c01887a31a861f8c26d80ab18aa1dec0c3804b194a0b543624035806a1a52025c68b0d121e443c2804b01ce26ea040c00307da0fbc222844f08a201fc3d98cb7059202043c780310f4603042838014810328ec3548c070c86287a03fc6770f1901de60c87e28077000c22880ab016611d43f14039854e0a041068254806f1cb426a4035800617141f483ef0ce628343ba400d80061eec1f483ed09b613b400a82930f45002e31e83a70dc9000e0058003001a00540d7808100fe01dc0068003001600d427e85070a2214543c289f10eae1eec01c876b036e19e43ba40358072024417581af010201fc03b803b006a00340018037001603b42a98c2d021a1dd40c7878501f219e44f8418f801a000c00580ed007606bc6168757006e00d42a987bb0ed6024468d8249037211e2086c00d0006002c01d81af185a1d5c01b80350aa61eec3b5809109920dac68d878481db000c006800b0ed603b43ab8487036103b6006800b000603b43c7802d0ede04343c281af01d634fc1c3818f0ee906be07687d080af06bc02b409b8b4e026a0b0c5a702c102b62d380ac810f021c02b433d867a015a1b5c36b00ad029e2d380a68407080c02b43218642015a12fc5a704bd078e2d381e28417169c105405d80ba015a07dc0fb00ad11f62d386ee88f72abc02b44799702015a124c24900ad11de65f805688b72ecc02b44578b4e2f1208cc11900ad1156301805688871ef402b44419c92015a21bcb8d00ad10d65df8056886332ec02b4415882a015a217cdc100ad10b66da8056885736ec02b44259c0e015a20dcded00ad106664680568823210c02b43ff9b3a015a1fec5a719350fd62e0805687e7294402b43c79a1a015a1e2cae100ad0ef63908056876728f402b43a19986015a1ccc75100ad0e3e6848056871733dc02b438799fe015a1bbc5a715b50db65a4805686cb177c02b4361936a015a1a1cb2f00ad0d062d387c08673275c02b42118422015a103c20700ad0cbe31d8056865716d402b43038c66015a17fc58900ad0836106805685f316cc02b42f78bba015a17ac68700ad0b163468056857f1a0402b42a78bce015a151c5e100ad0a862f580568537169c30042818d1e015a138c5e900ad09b62f28056842f169c10b42618b7a015a12ac5bf00ad093631c80568457161c02b42298b02015a113c5a7083508162d3864083ef169c20c41e18bb6015a0ecc5e300ad071e4cf80568373003400580030f4600c43d880ed0fa20c8c3d28205036f107407687d101220bac01d82191a362e343e6403981da0034001800b036e00e43c7802d0fa900e607687d10cfe00e401a800d0006002c10c896d0bf606dc3c780330f3e))) (q (q (ReplayFast.packedGroup 6 0x23f400a81bb11b2029426d805110520c9c2fa8c1b025223bc26e88ea80a300540dd88d9014a19dc47e805111d6137447780d30341014633b88fd0cf6014447b41bb8cee23f40dd80a509b617e447e8d5f1402073e01688a88377029426d867711fa1f9c0e786a71abe280c01688ef1152138419188eb0376078e33d88f6839f19dc2fc88fc836b11cc237846d0b920fdc66240a5814a19f447541ad948200520d0c8d90ba219dc47e868308e611bc45481e7006224044e487e715ea21ec643838103372a1c00a40a5814a00520c1c47108de11b402485d10da1029633b88fd08e211cc283853f014a00b4454816b0e2e224c43d83950db61e6c39d8ac903050296238846f120203ac052862b03ee171412588ef031305342ca84be830720a459b83230bea04a20b3c03111d50546374838d1185053623784730b5104fe4298063109d048e1de83350d3d041e07589ad194617b42a4853909562aa44b540e98d5a1aac203831081cb10641fa40db890210b204fc00f000e036a04ec6b305a9026615b830705c9019e0d783df034201fa00bc203018e046200ac015123e005c458802d1242019c04c87ef0062091c483409980ce005448f8017116200b40758151076a21a2033c015123e005c458802d12420544434891b00ce1fbc18f8ce10739019e00a891f002e22c4016894902a221a4598884d01d625b448d8921020200c4483816706ce019c18589db084a270c10e81e280cf005448f80df002e22c4016815110d203ac09f87ef00ce2fc449080351062220c16089d1013e0aa2033c37b1b4900d610c8032802f05444348015123e0dc470a80170b6100be0bf83e0802f005c0a8886906e2342c60c402386e2233c5168025063225540f981b50899005600a8e2c8033078403e401782a221a41b8819a802b0544434801511620dc400b86ad0d56373c60c8c3c802f0544434801511620dc40a686c4802b05444348015109a0de41e08023002e0062011c023005e05444348015109a0de41e08693006a30843398c28806b0544434884d06f21bcc19b8549183214e46fa8b00805f05444348015109a0de44838031005e272450840178d52284200ac02310620f0434986731236005449086e900ce03943f78907006a226c1a68389184e1d1c3a5873d13321e0c36a862f0132306400b88e109ea073c161869481330e2435586170b06022e5c2860c806b005449080e5120e008c1e080670fde1ba4339891b1062054443486af06ce022c2a58c190132185c2c1874b0f06082447080178bb22b3a00ac15110d21b2c3548e2d002a0d9c0b340159c5a19cc48d80150d16054443482b70d521b2c0b3861b147e306412084a7117d005600a87ef113638b4339891b004620c40a8886911060b0411d82950b9e27445858ac917e2041c4ac837b006a101200ace2d0d521b2c0b38673123638b40a8886901a2060c011883106f6204400b823b013a2444074801503ba1614172830911060b041008ac90e6e1c04533812311c1060e0a8886903da102c55e81ad1832373c25c86270cd6168a074c15110d20aec167801501d2102c35f8824813b054443480d109f2124455286f50479005e716815110d21aa4339891b00460af424a801704520bd43384017813a226c1a68831052a173c1318883058208044e88ac90306062439987370e7e1be46258017149e235a131c68b02c108f6354868901e622fc60c423b8d5208ea066c61b0789017e18482b700bd02664088bf10759016612686de804705444348a2300460544434831b00b238bc172405982a221a4011831b168e02641b380590cda198c33482b705760054026801904d20ccc10b8239047a054c3248d0681330544434831b142e27fc0668c108047016445887ef0062241c349815110d2008c339891b03ca32d430d85f114420da433585a51832100c28f820c8047054443480230cca0d0a011c15110d20c3c183888304c60d9c44d805911620b0416c8349004620443f78031120e124404c86e90ce6303c48d87470c3617c4510873d1332169460c833b137e304c203409980b222c43f780310132241a131c7ef04c60164458815110d200c448383850de6288c173426382a20d6c4344167924229c40a6c6c31b3214e4498402382a221a402c88b10fde00c448383850de61244187830711061a4c2a5837b006a2ccc53884b914b2238449083f10046246c2e98acf071a059c3c587810302252c3b883cf07a227a40a8886906f622c43f78031120e25d40a681c5109a098c2c8438582a20e14434430f82a221a418783858ce6246c1b4c5851969026604c8422861f016445887ef0062241c0a888690de60c3c172835b8cda0d0e65a842286670a9c1d9838f06860ee2187c151144621a202cc15110d20dc418a836900b238b2066c15110d2033454040599306005428c805885ab01fc1c2803e803b306400e42c39062173c2178a2884571aac11583030c1900ee5ab803a853b0dcc3118bd70a4a1b0a04cc9210c3617c451f8dc518322acc31a8c3b013109fe37086df0caa37c40bf808104fe02241dc423b849a105420d415182a238ca10fc07f0dc505460a88e2083a30d846cf838a83371b2436286ad0d5611fa0a8c693053a00b4458819b1832074442683c9043e1fbc0a882930376238455a86650d5a373c2038627170e) (ReplayFast.packedGroup 6 0x218400d8319063e0c2c45487e7005a00c405888ea8037005c34189cd1386021a00bc8ef002e006c45480a511fa0214000805110c20dc40f38ac30d921aac02b40a591de005c00d88a9000201444308371063202943f38241034a1a9c00a865107c90296000805110c210fc21e843b00e601c403780a509b6073c11d88d911d6060c0da882913aa1f22052c00100a22184454831906e21a8c35386630cba233c3618ac30b32079c043c8f70cf223aa00dc00100a22184238846f003623f401680eb120202944ed8e59010e21ea052c2410476042a00dc08503ce006c05b80a5019a24044a48a3b005f079c01783a2816f079c1d186e91202252451d802f8622186c32288db0cc21b7a00dc1e7000210fc21e843b00e601c403784db045e23642e6801b0dd224043398a3b0c361f2200dc0b70809005e0178017120223bc00d88a90dd203340528084819b1ba4000805110c210fc21e843b00e601c4037847108e60dec1b381bb0f42224c0f383890db21e6c3cc894b11b208bc06680d1181e1f9a066ca75037902960f3800108e203ec36288d90f32078a00dc02f002e0004477805110c20dc400d8317062a0c143f3882910f6139c10080a4805f005c480800100a2218447e802d11520dc418c801b80361b140e08173005d006e0e8830f005e159a00bc00111de0144430847108de1b2c00b88fd01d6006c4ed8cfb1cb221ec45480878fce039c019820119f2131a00dc6a90002014443082410476092c3f388eb158600c4454401785aa0b6400088ef08e211bc00b88d9010e006c0c440b788e211bc713401b8d520004028886109b6137c27388eb0fce079c068801b0d81021e00085c50b9e171c41483c302a60176188865a802f01743b28701002d017600088ef09c611c40e94017800217340a64001802e240435482f5049a1b7c1618001016e218400b890100ba23f420d81bc80bb0ffc17a86a900ba0764212841707e9021633a88ea802f005c33980b710c223f401688a9063210d202bc6ad041100a61b386c2802f000446c80b710c210fc21e843b00e601c403787c90452005c35680291052015c06685d903da0774076849b057a19c40428086819b10fc0378073087610f403880cd0f91015e0168145115100a605b844310c1005e21f806f00e610ec21e80710f9202dc4308087000210fc0378073087610f403887c900ae105c16280b710c20e84066802903ba00ac00b82bd093210c20a2c0b70032218208cc2f70d41015e05b886100ae021e00c88a8810b1ba4162828111de21ec2718a5302a1015e11480b710c2186c65a83a103c2005c23d830304560a040428260802f101c0dd4001800202dc4304001800209b400b4001834222a40008661058a0bd414088ef120221ec0a8838d0cea1e6c475873b045e2b343f380d102cd005e00b8001010e23ac11781190379005e00b808711d600040d088a900ae035c06c80c70056051410181bd8ce623da0a2c2ff08e2104412a887b03f606f44c38145112503ce06881e701e5005e00b88eb010f19d400040179202021c00b416783ce12d2043c22f01a203bc0f38a3b003712ec30981f4802f0004117843f087a10ec039807100de079c33987c9010e005c00d4001834222a447e802d00020afc138890110c22bf452587e70a16059a0d0c0b710c20dc41a983c10d5a06841508c3c87831b146cc83bd83a206821a9c0b710c20dc468542a385861b7a07dc129049d00ee1a9803a80bb017407d412f8ba204ba083c247020d0076117801c810f0a8c04343b9861a2e22094c22f02510ed60f38da2802b15f400a43ad8af600521d3c57900290e8e2bb8014873b15fc00a41a3834600520d3c1a7002906460c88014832b065400a4197832e00521cdc55500290e462998014871f15cc00a41a5834a00521c5c56f00290e16279801486d713fc00a435b8a2600521a1c57100290cde2ba8014866b123400a433389120052188c48700290c3e2b68014860f15ac00a42d98ab6005216ac55700290b0e2ac80148583120c00a42a98a7a0052150c543002909a62a080148333066400a419d833a0052131c5470029092e2b480148493142400a42418a2a005211ec4fd002908ee2838014833f067c00a422f8a0a005210ec4651955015e00a86e9120210ac02b8613041318840d041fd86062ab20f9c6c103cf14fc00a41e388e211cc35486d31201074629a80148377013c47541a18026004400487448253199c35586ad0039042e0b387e6817308bc20f40b7800219dc47e400180a206843f38001115200c447580af84920052000c12900a2074400088eb0cf223dc1b58014800306ec186800111de014427b8360800306843f381291052074446c804910f622f421d87b908e211bc23684e501ce13143b487650dfa1cec37d810b05e2108421380b9015e02dc0fe85d700020f9a0e8c051057e005457781e28377014415f81bb0d41073e2888014837701440ec41a180a20afc0698693064a22a40168901062604a402881d08253014415f82a10d420c9c3f382190d260c8c454802d00662402069cae500290296238846f01ce33e426240518cee23f416580a509b606ec0fb88d900a21f9c27584e5002a23ac47786830922306c50389a11202331c016830d1151014605284db0cee23f400a80511abe361c0e740518cee)) (q (ReplayFast.packedGroup 6 0x16a444b87790e760eaa02ec2af00b9062668d81cf11b905a633f81688307075c46e41698d5205a43108613100a060c0e882d50d4229c41ea8b9e83071aa40b486430c42184c36f82d5100905a635486c314760a840e888050c6a200c370830707ae195a0b3c1d1075901762fe805c82c3184430e8804829b0f7c0d3804a8233073c11e841681db03b404940fb83a20a840a240ed81da00ac22a40ed83c208a4589831100562ad40fe80c983a22012051c0eb0089016618181b280a70bd402c404f9a362372022c2411cb100ae32e894900560324000869300a601140f2829317a603b2022c0010d2625240298041008a000432e804786322732022c0010d2625240298041008a00041b98e14808b032435586ad021601140158001162a1aa432e866506ee046419c830d047a1102022c0010d2625240298040800303240158045000207740ae4045819200ac0f6815c8003011400088b7005603ea021c07b040a195a000c6ab0d5a25240228145017603240e2802b0d5e1974332802d0dd2028c01d82190002173c02181eb009e225c4248295184e1d1c3a589590e3e2c4c721822311ba21fc024816106f9010e4a480a3029900ee01d81e5009e20b2000c61b0d561ab44a48045028a0d9401686e90192071401586af02ce07ac0b4837b009e20343df88c1112e237442483890bb20a5461387470e961cf438f8223008e010c000416983c22d6a0b3c949029b00ac01dc04f10c90006000803a826f000463540e38002038a051c0a312910116015804502b903ce160839c808b03cc33a80448153069c0484045829a03cc03e8371019207ac0ee81e50c3607144a48bad106e214c4fe87f502ce2224022812f03c101161b889fd0fea1abc06f839510c6199c334871b12b21cf417780e1008a02a409b8d23170e205a022c0010e461c3c38d873d0e3a13ac3e788d101562dc402283f90075059e1828c23068207820a6c14d00f905461ca8baa829b0dc406481dd03da186c35686ab0bde1b243ab82a1002103ce03e802b01e617bc46e40f381920794015882d06e207b40ee87a313fa1fac35788970d561ab4402861b038a25240f08b8701e621fc72189c7025d032635686ab0b1e2f5401580c9029a1ab435586650b46167c36485f308be38e20a6c0c90cca1aec575414987ba0e72064c0c9059600ac0ae40ed90b60a4c43740c981921ab433280ed01921ab4334866502920dc44678d291396218a0a4c0c9129200b40a440ed97ee2bac43740c98056032462240e99b2e0bc45c187de8193199464f866901d20b9406486650c4e168c22f89f506e2286c2cf85c5080211644a4802b0d521ab4357866701da1ba407dc675115903b61b880ed061203ec33a8897105a2124456887f184e1d1c4cc83ad0aa226fa07dc12b0cea225c4168849115a21fc61383890e8e08540ca8567074503b61bd8371069219d407d882c81d3032433286270b46117c07680e90cca00ac0a68c9f1059053633482e106e203a43328949009e327c41140fb915a20343f588490dd2314c61c40e9929200ac06486270cca168c2cf845908be171407480ed85b61b22074c6af0cd20b8451883710cea225c45688490dd20e2461387470e9626643c186d70d2a154426d83a2819300ac35686ab013f19d4402402b8d5a1aac332858f080e00ac5ea85a2805703ec2cc802b0a921b240a686ab0d5a101c333802b0a9212e4055816909b603ec2cc81c50b8a2524357834905be032404f80e90dd21a543bf878b1332252c39782cd10b20e2436a83cd0c5e0a3c1608656813f1aac35684070cce00ac2a484b905be03b41ba809e81932524437802d019222da0a6c5ed01f500ae35586ad080e053407d859912920044009802b0f1e03245e7837103ce1b220a6c6ad0d56199c01280090a9212e20a2cbcb0022004c004802a81f71aac35684070cca2832076c6ab0d5a101c33285f11419032635586ad080e19942c78bd50b3a17c435586ad0b1e2f5420386650b3a17b407d8101019203b207dc2cb01f5027e0f381510d561ab420386670cca079c25c8c0b013e189c2d186c9004a0dcc0f740ed8d561ab420386670cca0b2c30d85a301da12e45eb8025013e07ba07dc6ad0d56101c0a285ed029a059c0f380fa82cf1af40a8c24902d1053635587f5068e0d5407d41458d5a1aac332859d0b42189c0a0c6290217004c6e640fb8c361b22079cc2305ba0d0422640ed854219dc43140cd8fb200c442040b986e202de15783de814b065c01f40978666069c00a407383ca2d1a00bc6b309260e441d3820d096a005c296800f0576034406b82db02da050c0d4803f04a221da038c49116f501be16082a90745006e19a807e802f0e9c04b83a28003006c0d088a9002e00040f380a503762404028c6890586200a000c1a11152005c03782c3120206ec0d088a9002e01bc16189010dd20e6c05b800100a221842488cc101e60fc43f3801d11b21734038401d803a04a40a0407188de11b456784ef017101be05b81a1002e00040288861074e0e8c04b831103ee13440b7806f092229fc25a80d1035101be05b83a30622236400081a1115210fc21e843b00e601c403788eb09d206d43e481bb194502de0d088a9002e0dac1c2810a814b0a841de40878d060c64042c23d0d45015e15086c8803723f400b800100a2) (ReplayFast.packedGroup 6 0x586199803e82bf057c0d44151875a0e9c188851c8273159c1d64117845e0c441ce40ed888e0b041d6817f0acd038e1da88fa81b30924077404d84920132063c36311f6112c5af83c28177031c06c80ba81bb0aac13b826f050a0f7a06dc23b1292079c20e858f01b62e446af40db8476079c46d839d0746124c24882d0819303ac4a940b98bf2357a04cc02b00fb079c55a4073800a003c063820d097208bc207405f86222d2a00fc073003e24b44a48ab50171007e00f81e7121d007e33c8927003e1fdc01888b90be201f200fc05f124e007c4d8407381d625b200fc05f003e034418d81b900e609243c34073803e3524286804d83ce25e200fc0d10636017c49382e50cc6007c4ce8710803f034418d81b9168e0b9415d876f18a2013404c805f054e07dc12484b5003e04d4187850280bf17c4221807306360da4064805f0edd03260f2861b06d2169412f876e80e70c6c03940b98ce6249a054c2c3047a133a051c3110469026e31a880305b204e2045c0191889012e0ce803e807714ec60640278232073c21b4025874a09f414583b907161b9200cc0930c3600944878093147e0a840a88093004e0094487801910fe1a2c36181d1100a160c31a860d04b209ac3704027804a1aa4487401985d6038c4568025121e006404981511092009c3f5803b0c3600ac000804b0052225c1c1809b105a0974399873f03a20a8440285830c6a022a04dc61b03ca17c41b4831b168e169412f87a2807717b418f89a2804f006407188ad004a243c0498027121a00cc2f680a91abd00a630d8028804f038c45680190126054442486930c3600ac00086c306f600a44068897030e274441681e50be2288410e80c8804b024c165802501260b2c45680270bde045c04d803b144203ea04dc8ad0146225c1c48093004e17bc016809b0dd205444248c270e8e266436a862f0171028e04d80290125009e04988ad013600640a8884911ba07dc013882d0146036c44b8029805600a206dc02d0b9a1ba406e8c270aa21d1c3a589590f06390c34a887f09b6138c5b989048147054442488ad004e20b414a802d003223742e680930dd21fac567878b12961c946138a15112e07141634027915a00b400c88dd0b9a024c04d86e90d9607942f885a51442167c1fe866d08b21034013859b05ce1fac567878b1296028a04dc61b0125006600c87eb01360cf4076890c8137026c48780e3115a024c11481e10c360fcc11a845f022d026e071809306da0bd412680db082e2f7c0b04025804a026a00cc1010126186c00c802b115a11540d680ed05a5036e12680930452078406d83f30ca6116411a41ad849a0db40f08c5707e505360e8814c80970d341ac804a81c70dc405ec0bd0d561ab407180571009028e1bd8367101a303c44b409381261a4c00188ad005a028c0a88849000622b4349802d121e278c4168295121207340d681b511ba25240dd887f037a136c4ed41bd905a1fac349802d01d6243c05e837b101a082c0c380e10e1906ee3498003115a00b40a88849121e278c41687eb035a24240da88dd0092319c4a4871b0ee625642e580eb0b5506d63498003115a00b40d9c0eb0bf2073c34f41ad8d26000c456802d121e278c0d0c43503b20d8408c80e4809f17fc02740b7862a02da06dc24d04da036c13f86b30d6220120cbc32f049a0eea0c4c2d90dc504560cb81a7022a01fc1ef41838586133a0b4c379134905461bc86230d861b2435586ad029b0a84402413980ee195a09bc197034e00fa096c9490559045e0168693029e00060008ab481c7188472a40dd805a1ba41c4874c817b1b0c3628d990c260322049c093121902e6188865281370dc400089ce80cb0804024812f04422e4c0e58291052e038a025c04b112d000e0328003064620b4186887f064a1fac0b480a901361ed434c8683120a346c46e80ad862210cc21c80ad150502a60e7823d0305026e01289ad0259021611e869e80cb0094001830d06460d840e78119086e04b2025c6311019000e21a8055000500de0d283e2800702141c087eb004a05a44878065105a012c43f8395072e225c001880d017a00dc42482ab06bd00de10088c1006e1c9c39589590df20bc409b80e711ba20ac482404b810a019441686850d4217e40254065870205a448782af07be01941ca8363112d0216042882d0bf61a9c0e788dd010a20b42fd86a709b61fac0a380650d0624142098acd01ce2e52042c04b00bb17e4027c1cf0d4d012e46e87eb009624143418084809700941658d1b10fe03dc52b402590ca0dc402585f911ba17ec4168865063210d401283df07ca01543f580a910fe346c0438904804b009444b804b0bda24242fd882d0b8a219418c843502d2243c14782ab00c221240e6805d0272013a02ec28f011a05bc4cb804f82a221fa012c04b0bf617b4432831906ba260415c8003022e0b8c012804f055601844aa819301b9013e1ae814c8097219418c804b0d4e013c41682af0cb20dc419b8d82809f219418c86a10d0624144b0887f0d4e026c21a404b90ca0c643508683120a258443f86a7086a012c02e882d00aa013a04dc1ad009f073c02787ea80bb0c6405c404b8c5e219418c86a10d0624144b0887f0d4e05a448784350136015430287eb01ce062441682af0cb6017446e89d50826242419a85c90096)))) (q (q (q (ReplayFast.packedGroup 6 0x6f409e83dd02920e7433d82c10fe22ea455a414984762f0a09ec19d0fee067c3f081b1036e06f40a481b50fb610d409e823b0fd606e45d041498622073c0a48a94837b06743fb819f0fc206c40da87db0cee1fd20dbc1b1188106d6561837103fd06c60d8861303ce1fac1508ba9033a1fdc0cf87e10d860dc433e87da833b06d40ce81e703621fac5598343149606da0cec6a9156a1fc451d86210c2637ec16a819d074606fc3fa823b0cf21faa0cec6210c2637ec16a86a90d96191436f80eb033a1fd20dac1bd0fea06d40dfc19d147506f60da86a90d9603ac51d86210c26190c6fd82d50dbd06d60f387eb036a2f843fa419d8c3606720dbc6750fe906c60e881b0836b079c33a87ea83630a846fd41ad8c2618840a2419f86fa079c01686930002067633987f080e3136c1ce8117058201c4462419983ce064e52480348323118c32d4185833a219a0b2c22f03ce35820b1c5491475031e43582b9018d009e013833882c32a8447440a3924e00b445940598146016204bc6b305aa025a08dc0310fe104663f680311209040652d821681ef362c40f40e183ce124418881608173079c6608689058625fc21483a2813702e443586790136058c1b0409b8172026c20e869300c621c4016885b01ee17ec40e80e10fb60404432823b191e215c0988968820302e452a40e18172038207bc0b901ee03843ed40f78d26018c438802d10b6301c42b809b017221ac04288671a362074590823b0cf22192042c683010902e6349806310e200b442d80f710ae17b404d80b9135a2c843538683103a0c9443381cb0fb502e6349806310e200b442d80f710ae026c120823d04761f6c43388650396039c40e82c919da1da405c873b0756216205cc69300c621c4016885b089605ac0e88bf714a9026e42f81cf0171018e080806301361f6c08d8cde820319fc0ab816510b6040435489530fb6350440e8137023204fc42b416582021f6c0188163847621920abc11b02021f6a09dc0890dc5046e33f86a90236163c09d886504762a840f981c10c262ec209dc6790235046610c81cf047a046442f88671a360c8208dc6a90cfe21ac2f68063048e2d6c51f88650062216c1ea824b0dc50406080886b0482018a080c58f01c3090404dc1ad0135035e03c819302fa0fea04dc09b01ae03ac4388d5f17b2190c31a8a3b0a462f3c2a48a56813721ac06b887101d6357c0808cdf16ce207442b80b906c203840e6809a81c302e41c08cdf064a216c0808b67103a0d840ab886701c22b1c14a809b806a188c04d8a3a81c310740fb871b12b20bcc33c80e11316219206bc86b0d2600b442d867900a9026e04d864705820c1c36f88030d662f3a04dc09b01ae0b6429086dd00ee2da45e740d7883a07dc1c08015023613440ab88668137185404d40b98d26217c06b885b005a02e2071c2990069035e42f8a771642044c2fc82bf0cfe1ed40564097812e087a06ac23b0d45032e0f986ab0d5a05144a440c18cce066a025c191009502f606088ad06ea02f2026c0cb0a9606d40cc8249009a04ec0b18ce6818b06140f940c181820dd4020837506f607c2060c0c1134e152c61e8c368183152c0a5819f049e038c33386ab0d5a031400980110182002411d87b3036e035c33b80d4818b152c364845d114a11a41d680c5027605920b0c3a307360072069c137074e0e7416c8160817f12441c284b4806b00d40f380be806b00d40d880d2801f12440078385096a01c410688db08c20aec33289490d920e541a482df05d906c601a86930001048e07382f081cb118c01586c2819f05bc01f400b801604dc1d640bf819e2122007c3851981001e15b868b0ce2079c12781f3000e06c422b85930971001e15b800f000e16140df89b705b602fa069c673109d033e33a8034819b10d40ec812301c900d642980cd019e00d406981bd023208ec0e281c7061a10da0e2c853037a08ec600884880470adc01141bd90a60d84067c853019a033c11d8849037a07140ee86c2838b03340de802b0d561ab44278baf00ae0dc40e241bd90a6033c11d884908c63002067c1d70cba033c42781d3019a079c56182451075033e066885303ae19740f281e303a22b0c41d867d109236cc0de8845019e1a9a0f2c0cd03e61b0c42481dd86e219f441d41d7819a214c34f86a3063220ec0eb884f03ba19f442441e38c2e0c020eec02b03e606f631381bc83af214c06683190389033e42980cd061a20f4191881b019e346c42586830d3d074e33c88488397086425e841d1a360ce411d8440831f08ec34f413f861a2e240c789a2819b04fc2c78853108200b407580cf02020334424823b0d4625240f3824f03e6091441d82db141e391209fc853108200b442a80cf02020334424823b027d033e3ec885304820d840e5802d019e21020e5c7d910a6090442a80eb039604fa067c325019d072e72c81c58cf620ea0e0c5390d5a124c46d41bd8c2e165c5d78539155506ee0f388da806b214c1cc82c9064e21043ec802d006a2152069c1cf08b5033e067867f01a5033e54b869310aa00b44208055019e30040dcc61b139a17b432f8377046906d60cc824904d20e9a0d3c385131502960d380a507c5069e0d383e282cf0b540b341ad8d0a08920cec677122d060e1c284910d12060a0c3c1a3032a00fa0bfc25b06fd) (ReplayFast.packedGroup 6 0x34fc02f8313110a0804354819b0dc21b8c489862f0c7a154416a84130b5e061c6fc877705821c641ce845305522422028c6a90066005c031867f00be0c4c36582411a7e0e1c0438381019a027433d8051012d033616a86df0c7a061c0e883a6813b09043658d3f002e018c04e82c10cf637e204ec08704820e1c3658d3f00be0c4c019801700c6004c020867f013a06040c3808d051a0ec432b80df16fe19ec0e089d1110902761c08015058619ec04bc91318ea2212043c2410d9634fc00b894d00c500ce02f801300821a4c019801700c6025c04e867b010d02c6090839c813b1b2c3f587d70476062a04bc0170cfa018a043c6cb064e090469f8832808f011c6af407f8bda17ec419405f802e19fc06a8bfc808f090409e40178cfe011400980410d5204f4018801901aa08ec12781f3002e0b3c310839280271aa400940258d9606ca009c67f00260acc030807f0311004e33f8013004a011c0a38826808f19fc6a08046804b19fc6a08025008f17e433f81cf01a6025c02f40258cfe1b2c01289cd1a7e011c0ab823b02290096058824d002619fc6a08137027e21e4100862f004a021c62e88df0ef21cec04e832502461f92058c67f1a821b841d4807f00c20cd432c85ed004a027418c8066813b04dc04e80cd035d027633f89cd0cf60092009c6a9002501d648988c70fe1004e00980630cfe0c644d18cfb00ea190c36f824b158501d60098ac500c5004e33d8075004a17b4009861d0582196a009c67b00ea00942f680b106460b2c0808635002619943598dff01ba0024008810d08c61672009c1010c6a19ec03a80250bda02c419182cb0cfe027412b80090022004c336810d0b3a05042d0409d8c7a01d433d80250bda19fc04e810b066a196a085c0750cf6186c012410180ea19ec01285ed13b9037633286b31bfe0024008810b021a168203ac0b106460c94186867b083a0f6403083db01ba385403a883281bb0c841268561082d02c633d867f139a0094159807f0d521b8432489a2814b040411f4087804a021c033c67b00c5019633c8002804b019c3f88065016220cc06e8063063233ec21a824311c600944428201168208f44894025863233ec623802501490376058883300ca019c1d980dd00ea238c11881158cfa000a03ac8850fe2346c48980751471037633f86a91a820c3405240b18cfe051a032c67f00ca051c419406580fe019c032824d03b20cd432c4065874a221410c839f01be0e0456487331272019418c83d500c602c435481e316b20d441664065874a22141c087f115921cdc37c8201119619fc06e80630162090c4d186a30d52238c2e284db03ca0124032889081bb0e9444287f10486238c68d80871225019e65c832500ce28e4066c37100c502c610c82eb0cfe1b2c13987f10162244c0668d1b1542238a006c013001902de31380ab854228ea053c1d1179500d60538908801b0044004800d0f75007e0a48035003e1b2c055831f1292093c09e812d0062006200bc2d5002d02ae00f867f0d46090406a8019006a1b2c4e4813d006204b2053c11b116500d600f8319036a04540aa401f826a00d40da801f023e1a8a00fc23b003219e400f4035826a07b4020401f826a07b40208135036a07a400f82e318b60ba415e81bd0ee9007e09a805d010e04d400f80b7006a244c41988e301ba029c3f888851a360afc06a80ab0d4503760d281de816f06d40db80b7038e0f9409b8ab1051208e2055c13d047a08640538135036a07a426d80ab0092065415c82d701be05d4233802101b9065609a81dd0032065468d8b76832b04d421a417581ce2e5a053c135036a07a415b8685014d007e09a81ed003e03ac45c883911d203543518087036a243c120891903d21fdc0f781cb056e029e0ba80a7032a2fd20e5c88b0396274a0f7c1e905c60ba415e81bd0edd07b6349802d01d60354351824105a504d6349830b063a0c7c09a802d05a620e411d8d5f03da23a43fb888b03b202c468d891883db1a4c09a802d063e09e416941358632010201ac135006904b60968034833f067c01a4115822a00d20c6c18d0069037606e80348047096c01141eb853a00d2085c25b021507a65dc8034823f047c01a41e584ca00d20f1ca11006905d60ba803482ab055401a41df98d200d20eec98f006901de03b803483af096c58b41d384ce00d20e6c29f006901b612d806c838f0a9401a406b84b601aa0e2c25b056907063128034837f188c01a41bd83d200d20dbc1df006906d61b7803483631a241514195842204da0b4c6ad1afd04d60158e00818b1aa4062413387062a12050c133014204d2096c37902d21b140e88344818f061c07940998cee031c04c40ef86220d6c0f380d1022e0e8c07781950acd031e10085cf0d2619d4339898503621de40f3873b00022b246cb8381071a031a06cc9490cea19cc0d8807d124d026604c812d0c3619dc33a8673024a06c41e180d101b104b633b894903e619d40d840298b06252431a860d005204b412c825304d609ec37283071b2106c600c8864818f22cc063889c8133003c04c86750115003e09e82010b9e19d43398125130a24243bc81b103ce1cec48981db15920e1406f8395001e02e449341b18ef21cec091419f8c5a0dcc155828717ad05261bc8034827b06743fb819f0fc206c40da87db036e)) (q (ReplayFast.packedGroup 6 0x1d5424986450c9e192c372808102ee00fc144800902fe0cb40ad81651a960614019800f002301044444009849e3034011400780521aa400386e30dca198431e8017001200fc008838f030e05b459f852d001900460018029075a059c15081e7013e2e6a004c6a9000e1b8c37280170c5e1a2c0298029000601e401883ad02ce098c15081e717360024008880517de003404c8993182a19f415886e7179e01b46a28014806301e426d86a9000e066c37186e5002e18f4317868b0cc2014c014800303020e3c0258187012a023c55a8b3f147629c400f819d001a06fc3218349006205e401b822f00460cb40528033008a003c0c2404590ae072407b83be801f003c68d88e680470d9c0398142800f001c00bc003116e01141ab400780a200a40018007006204f40d183ad02ce013a003c0510052001c12481a3029a0eb2003c0290006001c00b8036800f014403d86a900a600a4001861b0c4206fc00681670096001c011801901522192011c24f067e1d52003c6a9128600dc1278023045e124c003817e80a300a4354800300a200dc12781e703e609241d6862102e206a40ac80bd0eaa0032028c0290006011c0e8804f8542012633a8b9a808f1aa40018ab50cf219d4492404580521aa455a80b7014d0106339888480531aa4001861303e61b0c01b8a3b0d96010433e80350052266a020c6a90006184c0f9803d8cea00de045890c806b026c437402d805a22da019cc4f106d00ae0158033105a079c34980010ce620ca019c6750057000c41b402783ce07cc0658957024e11640584025831a0052011c183070a02e40fb401f8006263440b4015837e052436180e50332024c35589490326000c07d819f0cea218a002c005000603644964005800619dc4964003804e000c00f8a57000a000c0f54013804612ca002c003003e00ac00a800500261a4c0208329005a0b4c01a8685004a249a001c00500261a4c01380030082028c01682d301d6009606d8160800700ac00180330bf2009464c82268067005418c809b004e253401b8015061a009c0028033110a22040988064806700f401b80030056009c00a831901362d64019800500260804097871b12b201143f4891901d2079c0b54045802a0c640fb830d000a03e452b403d8056009c00a831904ea026a01bc02b004e005418c809b04ea005400180270632026c4a684bd002a0c6404d830d000a19ec03a4003815e000c00a83190cfa026a015c015000a004c34985fb0646010401682d301d6063a013c5ed006a010400a830d0646009c0428227004a00ac5ad861b156a01f41ed865b05420d0c1a78234804f0afc0c78026806b00140098693005a041c1694025800a004c0124033800a04f2012c1cf0159008e478840f088e0b0403782d10739005600a8041004a008c2c7805d0d46198432e81bb00c9009600a80410476000c33c802380ba004c21a80230bda1a9c11d81b880470054020843500ba001401288e3102600cc01186a3191e1a0c03a402380ba238c00a8041086a00944098033000a086411d823d00ea008c52b4033802a010421a80050fe220cc03f8b21055e3374027808509b608ec44288e31226000c0738ced082602d43b48cd10dfa00f4084823f014a060414483e2804b0dd40b483c30d862e1c10940238296007c00286850045005600981ec800b004c3498015008200b400285ed01e2357a00ac0050bda004c0898325152606e421a4005800a1a4c00a802d008209045904015800a0c9c06440058d26001408985f90a2e01040168d5e800b004c34980050082028c01680eb008a19ec04d4005848200541758013064a06943538035006e0f94002836316c9001619282410d4e00d401b81a5008e005417583fb000a225407f4005800a016c050401584820094019832516421a9c01a803700aa0124120802500660c940d28b210d4e00d401b804700260cd400a839d0a4236ac2b3404981222dda023c07902f60fea01ac1a500c2194406b80148067004c3498041014600b4075867900261a4c0198041005a222c4b3890e80672c8c001402580261a4c0898a9700820c4c016888a802f1b2c6a681630019004e012801300821b2c00b806300be00cc10c80510652025c0fb806907020ebc06f80471a7e01dc2e28067006a1fc447181830092244c20984e5010e022635481bf03e5021e1a581c9052a088c38d871d0e3e07e449c874b19920f2c08184c280ef292c023c05f002e004c019821900a20ca404b806901120cd41d780df076e0e0403180410cfe1b2c34e823b047a046435480870ba202cc04e8779008e19ec03b8191006902760548087018218bc04e40c18dbe09fc16a8611001902ce019809700260104028823b010e1744354823d0232017c34e801700c608641948069075e037c04483810cfe1b2c07180470ef20274317827f0c3a02a633d8034808f0a540e4834b12961cbc39283cb1992088c0828046813b17445d34097806608640d040698cfe07dc03480c1015101a635480670cfe2dac028801300821b84371863d0aa20b5400680690476092c55a8034810f1f9401888dc80d30b040288033002e018c00986cb1a7e1fc401a88e31226012427282a9082601a41ce86fd0302012c08780b31025019e00b806680a3005c031867b0cfe01445b5803304820e1c04385d10d96) (ReplayFast.packedGroup 5 0x64c198401d8d920d240028003005a007432982a7038a008e0c98124803b0a3c0028003005a18bc324825503f6007437488730f25007644688af10ea04cc63b401b800e00140048017000600b4092800f000e001400481ad0032032c160865b054e000c01681e70cae0cbc00d813d05f20cac2e286c9069207cc3578b3f1b2a004400b802506f600ac00f8023005200bc01881a7003900c60b78111017e03f2017c34905f60b6c05f801d918a0072014c171032d008e0038005001206b400c81e70d920dec00f800f01960b0432d82a700560094001802d0cae0cbc00d813d0b8a0d2400b8071003b0d5c3748c38803709240634019800e00140018009005a002c00bc00f0012001c00280030002186c11481e10542079c02c80fa801f000c007800103ce05740078009000e0014001800103ce00b433a8018801f001c0078311002e079c08b822f003a0e8c07081aa802f001c00280030012002c0164015800e0014001803d0059004609481f2801f001c0028003001200b40928009000e001400781450c42000c00a803703e61abc333866505820ff414d80fb1b2a1b24012837b002e195c102807b0106006c06183850021006e0048007002609240d48138802f08dc119822d03ae0b940e180ba802b00240038005000619d4016401185821884003800501f603cc1d1817302a6010c0d4400f800e0014001802d0892184c065800b8ce6002a006c005000619cc016400b829e22ca004c0030012184c35581f3127a0572004c0030012349c5cd800305420004492805706e219ec01a40099a1e000c00482a100ae00041b881248013343c00886c906e219dc5e7400780061aa400380090c360034561800b05aa0494693400b801a001c005801b001d00460f386750299003601480090c42000c0f381d100920532004c007158a000c35481f302b9001e00380ab0d5200a400180091736001c0f9809e8013001c0e88a3a800f002400386a90006349c16a81d1005e011c48640098ce6188430d800700521aa46fc82d503a200bc0238908800f00a4001800705aa00246878d268013001c1258a3a800f1aa40018007066a0d0c00680090492011c01b400f8dca191451d400d8d1604ea004c19d0d52001c1a18ab506220cd4160833700a600a4001800f0c5e06c436f86e502a2198404081f30112193c32580090a5a00340624009849e127c1c08177007e0024144817f065a056c05e81651a96061401980111a362084471400f8d52001c1a18ab5000604743548053000e0c440fb8343058200a400680f5033a001c1608029001a1aa41a18ab506220cd419b80530006054412781f30112))) (q (q (ReplayFast.packedGroup 3 0x11246ca8003005a06a4041816d004212e44f68409021a008c0bf81d7038a075410381c2804312bc23581d3004201aa013c3a312ae05cc0af4011803a006c0038005001206b400c81f30d5e079c3648011002e0924026818712ae0734068817e804b006c00e8095011a001c0028009035a00640f380cb167e3654364800f005200ac012812b004d00960018025066100ae046815302de11da014c2fb05fa08440674025812a00941bd81c5010606a200ec01b000e001400481ad003207cc357866503ce032c59f82c11b2a004400b800f00060e741d68249070a15441418567027a03b4041807902fa007401c82fd038a) (ReplayFast.packedGroup 2 0x76c003800300020d240028003005a0034459889d0dd20e2460787470e7a266419d820f182d003e001800903a20004003813d002a124c12480c301de004a004c007000a000c004802d001e005c0d6801903ce032c0f986c90582199433386af0036007404a8025002200c4013802106f60492010c0950d92)) (q (ReplayFast.packedGroup 1 0xc00481d100021ab40028ac302490016001800903a200040038005005a04940038009000607440008005005a002c007800903a21ab4362803b003e) (ReplayFast.packedGroup 0 0x1400486ad03a22b0c00180010436))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1860357 : (runProg 6 (evenMask 217) (s1860357,get4 s1860357 0) p1860357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h28 h48 h58 h120 h122 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1860357 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1750,Z2697⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R u120 Z2049 120),(R u121 Z3027 121)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,Z1392,Z2257,Z3382⟩,⟨Z758,Z1553,(R u121 Z2516 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z995 u28 28),Z1840,(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u65 Z415 65),Z4062,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1215 120),(R Z2139 u41 41),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z584,(R Z4152 u48 48),Z584,Z584⟩,Z1437,(R u101 Z2304 101),Z3512⟩,⟨Z801,Z1584,(R Z2591 u122 122),Z3897⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,Z1022,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨Z470,Z4085,Z470,Z470⟩,(R u121 Z1276 121),(R (R Z2193 u41 41) u59 59),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨Z635,Z1495,Z2368,Z3593⟩,⟨(R u65 Z854 65),Z1606,Z2645,Z3922⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4023,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1082,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨Z493,(R Z4107 u48 48),Z493,Z493⟩,(R Z1336 u122 122),Z2227,(R Z3259 u128 128)⟩,⟨Z695,Z1529,Z2427,Z3715⟩,⟨Z903,(R Z1655 u128 128),Z2677,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,Z1756,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4047,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),Z2055,(R u121 Z3037 121)⟩,⟨⟨(R Z569 u28 28),Z4134,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1423,Z2262,Z3433⟩,⟨Z772,Z1557,(R u121 Z2529 121),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1000,Z1845,(R u126 Z2797 126)⟩,⟨⟨Z436,Z4068,Z436,Z436⟩,Z1222,Z2150,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z589,Z4159,Z589,Z589⟩,Z1441,(R u101 Z2317 101),Z3564⟩,⟨Z805,Z1589,(R (R Z2615 u49 49) u59 59),Z3903⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,Z1032,(R u101 Z1892 101),(R u120 Z2892 120)⟩,⟨⟨Z478,(R Z4090 u48 48),Z478,Z478⟩,Z1282,Z2200,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨(R Z651 u69 69),Z1500,(R u126 Z2372 126),Z3615⟩,⟨Z875,Z1626,Z2650,Z3927⟩⟩,⟨⟨⟨Z293,(R Z4027 u48 48),Z293,Z293⟩,Z1119,(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z509,Z4113,Z509,Z509⟩,(R Z1340 u122 122),Z2237,Z3271⟩,⟨(R u7 Z707 7),Z1534,Z2462,Z3724⟩,⟨Z907,(R u101 (R u65 Z1692 65) 101),Z2681,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3973 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,Z1763,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z366 71),Z4053,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨Z573,(R Z4140 u48 48),Z573,Z573⟩,Z1429,Z2266,Z3439⟩,⟨Z788,Z1563,(R Z2564 u49 49),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3992 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1007,Z1855,Z2824⟩,⟨⟨Z451,(R Z4072 u48 48),Z451,Z451⟩,(R u120 Z1227 120),Z2161,(R u121 Z3142 121)⟩,⟨Z596,Z1446,Z2347,Z3572⟩,⟨Z811,Z1594,Z2623,Z3910⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,Z1060,(R u101 Z1899 101),(R u120 Z2904 120)⟩,⟨⟨Z482,Z4097,Z482,Z482⟩,Z1316,Z2218,Z3231⟩,⟨Z656,Z1505,Z2382,Z3641⟩,⟨Z882,(R Z1631 u28 28),Z2657,Z3934⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4033,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2248 u48 48),Z3322⟩,⟨(R u71 Z739 71),(R u126 Z1539 126),Z2472,Z3776⟩,⟨Z912,Z1712,(R u120 Z2686 120),Z3954⟩⟩⟩,⟨⟨⟨⟨Z61,Z3979,Z61,Z61⟩,Z970,Z1814,(R u126 Z2788 126)⟩,⟨⟨(R u71 Z370 71),Z4057,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,(R u121 Z2106 121),Z3087⟩,⟨⟨Z577,Z4146,Z577,Z577⟩,Z1433,Z2270,Z3485⟩,⟨Z797,Z1580,Z2580,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,Z1869,(R u120 Z2837 120)⟩,⟨⟨Z456,Z4078,Z456,Z456⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨Z602,(R (R Z1469 u25 25) u61 61),(R u126 Z2361 126),Z3578⟩,⟨(R u65 Z845 65),Z1600,Z2641,Z3917⟩⟩,⟨⟨⟨Z189,Z4018,Z189,Z189⟩,(R Z1075 u69 69),(R u101 Z1932 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,Z1325,Z2222,(R Z3236 u59 59)⟩,⟨Z681,Z1514,Z2414,Z3660⟩,⟨Z895,Z1637,Z2667,Z3941⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4038,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z540,Z4121,Z540,Z540⟩,Z1388,Z2253,Z3335⟩,⟨(R u71 Z746 71),(R u126 Z1544 126),(R Z2484 u128 128),Z3792⟩,⟨Z916,Z1727,(R u120 Z2690 120),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1752,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z330 71),(R Z4043 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,Z1393,Z2259,Z3384⟩,⟨Z761,Z1554,(R u121 Z2519 121),Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z996 u28 28),Z1841,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u65 Z418 65),Z4064,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1217 120),Z2144,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z585,Z4153,Z585,Z585⟩,Z1438,(R u101 Z2310 101),Z3514⟩,⟨Z802,Z1585,(R Z2592 u122 122),Z3898⟩⟩,⟨⟨⟨Z157,Z4004,Z157,Z157⟩,Z1023,(R u101 Z1889 101),(R u120 Z2886 120)⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,(R u121 Z1277 121),(R (R Z2194 u41 41) u59 59),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨(R Z646 u69 69),Z1496,(R u126 Z2369 126),Z3596⟩,⟨Z859,Z1610,Z2646,Z3924⟩⟩,⟨⟨⟨Z286,Z4024,Z286,Z286⟩,Z1091,(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,(R Z1337 u122 122),Z2231,(R Z3260 u128 128)⟩,⟨Z700,(R u126 Z1530 126),Z2430,Z3716⟩,⟨Z904,(R Z1657 u128 128),(R u120 Z2678 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z1758,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R u120 Z2056 120),(R u121 Z3038 121)⟩,⟨⟨(R Z570 u28 28),Z4135,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1424,Z2263,Z3434⟩,⟨Z775,Z1558,(R u121 Z2532 121),Z3864⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1001,Z1846,Z2798⟩,⟨⟨Z440,Z4069,Z440,Z440⟩,(R u120 Z1223 120),Z2154,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z591,Z4161,Z591,Z591⟩,Z1442,(R u101 Z2320 101),Z3568⟩,⟨Z807,Z1590,(R (R Z2616 u49 49) u59 59),Z3904⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,Z1051,(R u101 Z1895 101),(R u120 Z2897 120)⟩,⟨⟨Z479,Z4091,Z479,Z479⟩,Z1288,Z2201,Z3211⟩,⟨Z652,Z1501,(R u126 Z2374 126),Z3616⟩,⟨Z876,(R Z1627 u28 28),Z2651,Z3928⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4028,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1120,Z1957,(R u121 Z2942 121)⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,Z1341,Z2238,(R (R (R Z3285 u48 48) u56 56) u62 62)⟩,⟨(R u7 Z722 7),(R u126 Z1535 126),Z2463,Z3727⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),Z2682,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,Z1773,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u71 Z367 71),Z4054,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,(R u121 Z2096 121),Z3052⟩,⟨⟨Z574,Z4141,Z574,Z574⟩,Z1430,Z2267,Z3452⟩,⟨Z790,Z1565,Z2573,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1009,Z1865,(R u120 Z2833 120)⟩,⟨⟨Z452,Z4073,Z452,Z452⟩,(R u120 Z1228 120),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨Z597,Z1447,Z2356,Z3574⟩,⟨(R (R Z833 u25 25) u49 49),Z1595,Z2626,Z3912⟩⟩,⟨⟨⟨Z186,Z4014,Z186,Z186⟩,(R Z1070 u69 69),(R u101 Z1901 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z483,Z4098,Z483,Z483⟩,Z1319,Z2219,(R (R Z3232 u59 59) u61 61)⟩,⟨Z673,Z1508,(R Z2404 u48 48),Z3652⟩,⟨Z891,(R Z1632 u28 28),Z2661,Z3937⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4034,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z529,(R Z4118 u48 48),Z529,Z529⟩,(R (R Z1366 u28 28) u59 59),Z2250,Z3327⟩,⟨(R u71 Z740 71),(R u126 Z1541 126),Z2474,Z3784⟩,⟨Z913,Z1724,Z2687,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z991 u28 28),Z1817,(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z386,(R Z4058 u48 48),Z386,Z386⟩,Z1199,(R u121 Z2109 121),Z3088⟩,⟨⟨Z578,(R Z4147 u48 48),Z578,Z578⟩,Z1434,Z2271,Z3508⟩,⟨Z798,Z1581,Z2586,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,(R u121 Z1270 121),(R Z2169 u122 122),(R u126 Z3193 126)⟩,⟨Z605,(R (R Z1470 u25 25) u61 61),(R u126 Z2365 126),Z3579⟩,⟨(R u65 Z847 65),Z1603,Z2642,Z3919⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,Z1076,(R u101 Z1933 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z487,Z4104,Z487,Z487⟩,Z1326,Z2223,(R (R Z3237 u59 59) u61 61)⟩,⟨Z684,Z1517,Z2418,Z3663⟩,⟨Z897,Z1643,(R u120 Z2674 120),Z3942⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,Z1389,Z2254,Z3338⟩,⟨(R u71 Z748 71),(R u126 Z1545 126),(R Z2485 u128 128),Z3830⟩,⟨Z917,Z1730,(R u120 Z2691 120),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z1753,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z331 71),Z4044,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),(R u120 Z2053 120),(R u121 Z3029 121)⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,Z1421,Z2260,Z3385⟩,⟨Z769,Z1555,(R u121 Z2523 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z997,Z1842,(R u120 Z2795 120)⟩,⟨⟨(R u65 Z422 65),Z4066,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1219,Z2147,(R Z3102 u122 122)⟩,⟨⟨Z586,Z4155,Z586,Z586⟩,Z1439,(R u101 Z2311 101),Z3515⟩,⟨Z803,Z1586,(R Z2593 u122 122),Z3900⟩⟩,⟨⟨⟨Z158,Z4005,Z158,Z158⟩,Z1025,(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,(R u121 Z1279 121),(R Z2195 u59 59),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨(R Z647 u69 69),Z1498,Z2370,Z3613⟩,⟨Z864,Z1615,Z2647,(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,Z1113,(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,(R Z1338 u122 122),Z2232,(R Z3261 u128 128)⟩,⟨Z702,Z1531,Z2432,Z3721⟩,⟨Z905,(R Z1658 u128 128),(R u120 Z2679 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1760,Z2748⟩,⟨⟨(R u7 Z340 7),Z4050,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R u120 Z2057 120),(R u121 Z3039 121)⟩,⟨⟨(R Z571 u28 28),Z4137,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1427,Z2264,Z3436⟩,⟨(R Z780 u48 48),Z1560,Z2537,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1003,Z1847,(R u126 Z2799 126)⟩,⟨⟨Z441,Z4070,Z441,Z441⟩,(R u120 Z1224 120),Z2156,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z593,Z4166,Z593,Z593⟩,Z1443,Z2325,Z3569⟩,⟨Z808,Z1591,(R (R Z2618 u49 49) u59 59),Z3906⟩⟩,⟨⟨⟨Z181,(R Z4010 u48 48),Z181,Z181⟩,Z1054,(R u101 Z1896 101),(R u120 Z2898 120)⟩,⟨⟨Z480,Z4092,Z480,Z480⟩,(R (R Z1309 u25 25) u28 28),Z2203,Z3219⟩,⟨Z653,Z1502,(R u126 Z2375 126),Z3619⟩,⟨Z877,(R Z1628 u28 28),Z2655,Z3930⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1121,(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121)⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2239,Z3319⟩,⟨(R u71 Z733 71),(R u126 Z1536 126),Z2465,Z3752⟩,⟨Z910,(R u101 (R u65 Z1703 65) 101),(R u120 Z2684 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,Z1799,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1193,(R u121 Z2100 121),(R (R Z3077 u28 28) u59 59)⟩,⟨⟨Z575,Z4142,Z575,Z575⟩,Z1431,Z2268,Z3458⟩,⟨Z791,Z1566,Z2577,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1010,Z1866,(R u120 Z2834 120)⟩,⟨⟨Z453,Z4074,Z453,Z453⟩,Z1229,(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨Z598,Z1461,(R u126 Z2358 126),Z3575⟩,⟨(R u65 Z840 65),Z1597,Z2627,Z3914⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,Z1320,Z2220,(R (R Z3233 u59 59) u61 61)⟩,⟨Z675,Z1511,Z2409,Z3656⟩,⟨Z892,Z1633,Z2662,Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4035,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z535,(R Z4119 u48 48),Z535,Z535⟩,Z1372,Z2251,Z3330⟩,⟨(R u71 Z742 71),(R u126 Z1542 126),Z2479,Z3789⟩,⟨Z914,Z1725,Z2688,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z992 u28 28),Z1818,(R u120 Z2791 120)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,Z1210,Z2112,Z3098⟩,⟨⟨Z581,(R Z4148 u48 48),Z581,Z581⟩,Z1435,Z2273,Z3509⟩,⟨Z799,Z1582,(R Z2588 u122 122),Z3889⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z1020,(R u37 Z1879 37),(R u120 Z2841 120)⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,(R u121 Z1271 121),Z2170,(R u126 Z3194 126)⟩,⟨Z609,Z1475,Z2366,Z3589⟩,⟨(R u65 Z849 65),Z1604,Z2643,Z3920⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,Z1077,(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨Z488,Z4105,Z488,Z488⟩,Z1328,Z2225,Z3257⟩,⟨Z685,Z1527,Z2420,Z3689⟩,⟨Z899,Z1644,Z2675,Z3943⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4040,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),Z2011,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,Z1390,Z2255,Z3339⟩,⟨(R u71 Z749 71),(R u126 Z1546 126),(R Z2486 u128 128),Z3854⟩,⟨Z919,Z1737,(R u120 Z2692 120),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,Z1755,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z332 71),Z4045,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R u120 Z2054 120),(R u121 Z3036 121)⟩,⟨⟨Z564,(R Z4133 u48 48),Z564,Z564⟩,Z1422,Z2261,Z3432⟩,⟨Z770,Z1556,(R u121 Z2525 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z998,Z1843,(R u126 Z2796 126)⟩,⟨⟨(R u65 Z424 65),Z4067,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1221 120),Z2148,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z588,Z4157,Z588,Z588⟩,Z1440,(R u101 Z2313 101),Z3563⟩,⟨Z804,Z1588,Z2594,Z3902⟩⟩,⟨⟨⟨Z160,Z4007,Z160,Z160⟩,Z1028,(R u101 Z1891 101),(R u120 Z2891 120)⟩,⟨⟨Z476,(R Z4089 u48 48),Z476,Z476⟩,(R u121 Z1280 121),(R (R Z2196 u41 41) u59 59),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R Z649 u69 69),Z1499,(R u126 Z2371 126),Z3614⟩,⟨Z865,Z1616,Z2649,(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z291,Z4026,Z291,Z291⟩,Z1116,(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4111,Z503,Z503⟩,(R Z1339 u122 122),Z2233,(R Z3262 u128 128)⟩,⟨Z704,(R u126 Z1533 126),Z2434,Z3722⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,Z1761,Z2753⟩,⟨⟨(R u71 Z365 71),Z4052,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2059,(R u121 Z3040 121)⟩,⟨⟨(R Z572 u28 28),Z4139,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1428,Z2265,Z3437⟩,⟨Z787,Z1562,Z2541,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1006,Z1849,Z2806⟩,⟨⟨Z443,Z4071,Z443,Z443⟩,(R u120 Z1226 120),Z2158,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z595,Z1445,Z2329,Z3570⟩,⟨Z810,Z1592,(R Z2619 u59 59),Z3908⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,Z1058,(R u101 Z1898 101),(R u120 Z2901 120)⟩,⟨⟨Z481,Z4094,Z481,Z481⟩,Z1315,Z2217,Z3221⟩,⟨Z654,Z1503,Z2377,Z3620⟩,⟨Z879,(R Z1629 u28 28),Z2656,Z3933⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4031,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1123,(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z523,Z4116,Z523,Z523⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2243,Z3321⟩,⟨(R u71 Z736 71),Z1537,Z2468,Z3763⟩,⟨Z911,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120),(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3977,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,Z1813,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,(R u121 Z2102 121),Z3086⟩,⟨⟨Z576,Z4144,Z576,Z576⟩,Z1432,Z2269,Z3469⟩,⟨Z794,Z1571,Z2579,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3996,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1014,Z1868,(R u120 Z2836 120)⟩,⟨⟨Z454,Z4076,Z454,Z454⟩,(R u121 Z1265 121),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨Z599,(R Z1468 u25 25),Z2359,Z3577⟩,⟨(R u65 Z843 65),Z1598,Z2630,Z3916⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,(R Z1073 u69 69),(R u37 Z1914 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z485,Z4102,Z485,Z485⟩,Z1322,Z2221,(R (R Z3234 u59 59) u61 61)⟩,⟨Z678,Z1512,Z2411,Z3658⟩,⟨Z894,Z1634,Z2663,Z3940⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,Z1373,Z2252,Z3332⟩,⟨(R u71 Z745 71),Z1543,(R Z2482 u128 128),Z3791⟩,⟨Z915,Z1726,Z2689,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z994 u28 28),Z1839,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1212 120),Z2117,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z583,(R Z4150 u48 48),Z583,Z583⟩,Z1436,Z2274,Z3510⟩,⟨Z800,Z1583,(R Z2589 u122 122),Z3896⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,Z1021,(R u37 Z1880 37),Z2850⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R u121 Z1274 121),(R (R Z2191 u41 41) u59 59),(R u126 Z3204 126)⟩,⟨Z628,Z1476,(R u126 Z2367 126),Z3591⟩,⟨(R u65 Z853 65),Z1605,Z2644,Z3921⟩⟩,⟨⟨⟨Z264,Z4022,Z264,Z264⟩,Z1079,(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨Z490,Z4106,Z490,Z490⟩,Z1331,Z2226,(R Z3258 u128 128)⟩,⟨Z690,Z1528,Z2424,Z3708⟩,⟨Z901,(R Z1654 u128 128),Z2676,Z3944⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4041,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R (R Z2035 u48 48) u56 56),(R u121 Z3026 121)⟩,⟨⟨Z545,Z4127,Z545,Z545⟩,Z1391,Z2256,Z3373⟩,⟨(R u71 Z751 71),Z1547,(R Z2487 u128 128),Z3858⟩,⟨Z922,Z1749,Z2693,Z3963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1860357 ok1860357)
