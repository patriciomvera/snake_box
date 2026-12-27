import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2456845 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 10994736874783114616866) (lf 122609976533143) (lf 3440961)) (node (lf 1433745) (lf 97318390276241) (lf 7047258153) (lf 12214919222)) (node (lf 88520954929289) (lf 8389140525) (lf 140203773452463) (lf 131952670539816)) (node (lf 2886000675) (lf 117111478853765) (lf 140203773386943) (lf 126456722931776))) (node (node (lf 4630683653) (lf 97318390292621) (lf 139103053766813) (lf 3318163)) (node (lf 14026940553) (lf 1387137825643986964) (lf 16040960235) (lf 10470227996)) (node (lf 120409073885339) (lf 69823216705591) (lf 9445818464107210014896) (lf 139649520484396)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 3252619) (lf 16912449603))) (node (node (lf 1237127) (lf 7449485359) (lf 761937) (lf 3441009)) (node (lf 1243008891726479364) (lf 101717107974313) (lf 68726792429613) (lf 16912679036)) (node (lf 990879889489084564) (lf 105015911309471) (lf 1876181) (lf 102266795671606)) (node (lf 30239321546787) (lf 5436448837) (lf 3211543) (lf 16107044943))) (node (node (lf 86321394720901) (lf 62125695688745) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 7822230218758660702340) (lf 104466155389082) (lf 62129856929895) (lf 138548935098396)) (node (lf 14966579355) (lf 1153027620231119024) (lf 8523833435) (lf 13087752250)) (node (lf 6715398561535624495238) (lf 909391) (lf 3326251) (lf 17047404670)))) (node (node (node (lf 1597573) (lf 102815948431523) (lf 14430027926) (lf 3195205)) (node (lf 927837191354318982) (lf 132503030833297) (lf 128108608659625) (lf 1638535)) (node (lf 720660063086346376) (lf 8389042205) (lf 9372026984762097385646) (lf 100067101294636)) (node (lf 11476983971) (lf 8412670172896167502018) (lf 140203706269886) (lf 1638467))) (node (node (lf 13221568645) (lf 130303739125901) (lf 139103053652125) (lf 3391845)) (node (lf 1204243) (lf 11437512784544503578662) (lf 1941613) (lf 12215058486)) (node (lf 981871590655615122) (lf 69823216672799) (lf 9445818463007429755056) (lf 12080144436)) (node (lf 99517413531813) (lf 647245) (lf 3547567) (lf 1736904))) (node (node (lf 22541129293829) (lf 7449600047) (lf 7181475939) (lf 3252619)) (node (lf 117108257235091) (lf 101717107875993) (lf 130307900350637) (lf 98966515908636)) (node (lf 1302559) (lf 140200551833775) (lf 1040503) (lf 13423263798)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 3359011) (lf 17046683727))) (node (node (lf 112711552868493) (lf 62125695672337) (lf 130857454854310) (lf 3383707)) (node (lf 1252017190627065862) (lf 4362559517) (lf 69826572574767) (lf 100066832859176)) (node (lf 1318945) (lf 1153027619828400288) (lf 8389501021) (lf 125356808634426)) (node (lf 1384489) (lf 1958095) (lf 3375413) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 129205167022243) (lf 14832853147) (lf 3293511)) (node (lf 5435957257) (lf 132504104607889) (lf 132506789388489) (lf 1753095)) (node (lf 828750302635262088) (lf 1564735) (lf 13577312605488510992464) (lf 13423181868)) (node (lf 55528894275619) (lf 1468216364241534982) (lf 141304224686273) (lf 1736899))) (node (node (lf 13221666949) (lf 130303739076749) (lf 1826911) (lf 3359079)) (node (lf 82814444134824463330082835) (lf 105015777091735) (lf 59930565189677) (lf 1597592)) (node (lf 6241361941) (lf 106115691405471) (lf 1007715) (lf 13893009460)) (node (lf 125905424130181) (lf 1679555) (lf 3211535) (lf 16107765872))) (node (node (lf 92919001325701) (lf 11745452199) (lf 13134568226422340206628) (lf 3449251)) (node (lf 99516339658901) (lf 106115288604825) (lf 139104396091565) (lf 13087506460)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 8523800631) (lf 14362787894)) (node (lf 127004935774371) (lf 13758931085) (lf 3309863) (lf 15436775526))) (node (node (lf 918820095555379332) (lf 91880723694654925561987088) (lf 62129454243941) (lf 1245191)) (node (lf 118208171548823) (lf 8389091381) (lf 110621361574202983892762670) (lf 13087604776)) (node (lf 88521357631641) (lf 811075) (lf 2089087) (lf 139650460008506)) (node (lf 10920940892388331913224) (lf 132505178579145) (lf 3408183) (lf 138554572243056)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 8389369933) (lf 3260747)) (node (lf 10805715085) (lf 3959873587) (lf 1080992019110461640) (lf 16107233392)) (node (lf 102815008792731) (lf 69823350956087) (lf 132507192107241) (lf 125355869110316)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 141304157569216) (lf 15302418532))) (node (node (lf 188423) (lf 1062944631225090188) (lf 140202699579551) (lf 3309935)) (node (lf 84672462880915) (lf 101167352037526) (lf 68727060930637) (lf 1753240)) (node (lf 86322065875085) (lf 140200686117047) (lf 13651140118577370775602) (lf 126455917625396)) (node (lf 8412490009117514285188) (lf 1925315) (lf 3326223) (lf 1736911))) (node (node (lf 110512261177481) (lf 16040452263) (lf 1892455) (lf 3187075)) (node (lf 117110136316053) (lf 94905178124557991190806554) (lf 9298240007368016167116) (lf 14362574876)) (node (lf 12819112095) (lf 141300197744817) (lf 8389615723) (lf 138550679928886)) (node (lf 100617059360931) (lf 8707854109071898083468) (lf 3457321) (lf 15302574180))) (node (node (lf 647199) (lf 106114751783081) (lf 62129454243881) (lf 11543830572)) (node (lf 118209782210711) (lf 4362510381) (lf 132507192058031) (lf 14228455464)) (node (lf 106113677893785) (lf 1459208065340948484) (lf 14093884496544902398014) (lf 13893107776)) (node (lf 6789194545579406164104) (lf 1080978823360118928) (lf 3244349) (lf 6789194545579406164104))))) (node (node (node (node (lf 1106053) (lf 10994736881380318609451) (lf 14899929286) (lf 3522881)) (node (lf 1302663) (lf 132503030833321) (lf 7584161833) (lf 12483354682)) (node (lf 101715094462601) (lf 8389140509) (lf 9372026984762366017742) (lf 138549740404776)) (node (lf 87650737709102135901454371) (lf 125907571875973) (lf 140754603065534) (lf 131954281152576))) (node (node (lf 9463472261) (lf 130304007577771) (lf 139103053717709) (lf 3490145)) (node (lf 11879587985) (lf 101167217803412) (lf 15906726059) (lf 11275534376)) (node (lf 102815008776339) (lf 69823216705583) (lf 8892402629997261095088) (lf 100067638165556)) (node (lf 125905424130211) (lf 1044945627757707400) (lf 3285391) (lf 16913031292))) (node (node (lf 1368199) (lf 7449468971) (lf 6241787937) (lf 3457393)) (node (lf 1243022086335799300) (lf 101717107974297) (lf 110016824868412175078228012) (lf 17046896766)) (node (lf 990879889489084556) (lf 140200551866551) (lf 1876149) (lf 105565330604086)) (node (lf 30239724216359) (lf 7315529805) (lf 3277079) (lf 16107823216))) (node (node (lf 95117487743109) (lf 26941055115281) (lf 131407277777095) (lf 3441021)) (node (lf 7822230220957683957892) (lf 12550750362) (lf 69826572574827) (lf 139648446742556)) (node (lf 12819095703) (lf 1153027620231119008) (lf 8523833403) (lf 13423296570)) (node (lf 8486285992611741450374) (lf 1712335) (lf 3522861) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 122060220711062) (lf 3227973)) (node (lf 1187857) (lf 106114751733905) (lf 132506789404873) (lf 1105999)) (node (lf 828750302635278484) (lf 8388976669) (lf 9372022478413690945710) (lf 102266124582956)) (node (lf 93469629776035) (lf 8412634141899923931268) (lf 141304359002353) (lf 1638595))) (node (node (lf 11074117765) (lf 97318390243469) (lf 1135028616763703500) (lf 3424613)) (node (lf 1543675923) (lf 11437512784544503578646) (lf 62129722712165) (lf 12483493946)) (node (lf 981886983952621714) (lf 96114251527134608856825886) (lf 1007735) (lf 13087703092)) (node (lf 95119098552453) (lf 745551) (lf 3211529) (lf 1753288))) (node (node (lf 1188959098322862084) (lf 11879702695) (lf 6778806307) (lf 3375481)) (node (lf 99516339626131) (lf 106115288703145) (lf 139104127639725) (lf 100066027552796)) (node (lf 2214846487) (lf 140200551833759) (lf 974951) (lf 12214460470)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 3391779) (lf 17047347326))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 127558852591782) (lf 3408255)) (node (lf 100615582834835) (lf 8389140539) (lf 69826438291503) (lf 102265856147496)) (node (lf 4362346527) (lf 565315) (lf 1711436586065690716) (lf 126456320278586)) (node (lf 10920940892388331929636) (lf 1712209) (lf 3391797) (lf 131956831289446)))) (node (node (node (lf 1597603) (lf 837765199746654370) (lf 14967070875) (lf 3342663)) (node (lf 3288604689) (lf 8855234388183685070992) (lf 132506789388457) (lf 1753223)) (node (lf 1269787) (lf 35738356244535) (lf 13577312605488510992432) (lf 13892943916)) (node (lf 29140078370853) (lf 127008023060679) (lf 141304291885296) (lf 1753155))) (node (node (lf 13221798021) (lf 792728653582860428) (lf 8523604059) (lf 3309933)) (node (lf 10134659219) (lf 855785096552431766) (lf 68727060930661) (lf 1638552)) (node (lf 88521223397525) (lf 140200686117051) (lf 1007667) (lf 14228553780)) (node (lf 99517413499013) (lf 1794253) (lf 3244303) (lf 16913072252))) (node (node (lf 110511187370117) (lf 12819226795) (lf 13134550210374361710628) (lf 3473785)) (node (lf 117108525703317) (lf 864792845495992488) (lf 132507057627309) (lf 13423050780)) (node (lf 6375858207) (lf 1581121) (lf 7986798647) (lf 125356540198966)) (node (lf 100617059377319) (lf 15906611405) (lf 3326247) (lf 16107864176))) (node (node (lf 918828891648401540) (lf 97318524526761) (lf 7047274597) (lf 1245319)) (node (lf 118209782161559) (lf 3959791645) (lf 132507192090855) (lf 13423149096)) (node (lf 106113677910173) (lf 1614019) (lf 69826438225983) (lf 12885450816)) (node (lf 128104447402149) (lf 132505178546321) (lf 3424567) (lf 139654083887216)))) (node (node (node (lf 2483101701) (lf 7315267629) (lf 8389369885) (lf 3293515)) (node (lf 11879456909) (lf 3691405347) (lf 1049465172316979368) (lf 16912449543)) (node (lf 120407194837147) (lf 69823350956079) (lf 132507192107217) (lf 126455380754476)) (node (lf 55528894341157) (lf 128107132035269) (lf 3162371) (lf 15436636262))) (node (node (lf 319495) (lf 1062946280693858444) (lf 1144036915530023070) (lf 3342703)) (node (lf 1220629) (lf 855785096552431766) (lf 68727060930605) (lf 15302066276)) (node (lf 121506572230805) (lf 140200686117039) (lf 2072805) (lf 131953475846196)) (node (lf 8412526037914533249156) (lf 1925339) (lf 3358995) (lf 1753167))) (node (node (lf 110512261243017) (lf 16040583343) (lf 108203214782563847118798918) (lf 3219847)) (node (lf 99516339626117) (lf 105015911211163) (lf 9298240007368016167084) (lf 125354795368476)) (node (lf 14966595743) (lf 141300197744801) (lf 8389615707) (lf 139650191573046)) (node (lf 127005338427555) (lf 663631) (lf 3522857) (lf 15436791910))) (node (node (lf 647215) (lf 132503030849705) (lf 7047274537) (lf 12080021511)) (node (lf 6715326495144419672198) (lf 4362510365) (lf 140203907735727) (lf 14362673192)) (node (lf 106113677893777) (lf 117111747322053) (lf 14093884496544365527102) (lf 14228652096)) (node (lf 8560118005452542083208) (lf 1522266157645053970) (lf 3277117) (lf 8560118005452542083208))))) (node (node (node (node (lf 1204357) (lf 10994736881380318601250) (lf 122060220711062) (lf 3547567)) (node (lf 1433759) (lf 106114751766673) (lf 132506789404901) (lf 12885426183)) (node (lf 101715094446217) (lf 3557138461) (lf 8855513644349823500462) (lf 139649252048936)) (node (lf 11208532131) (lf 117111747289221) (lf 140754602934462) (lf 138551351017536))) (node (node (lf 10000343173) (lf 95119232770189) (lf 121510330736797) (lf 3514795)) (node (lf 14027202705) (lf 1499191) (lf 16040943787) (lf 11543969836)) (node (lf 120409073901723) (lf 69823216705567) (lf 9445818464107209818288) (lf 102266661453876)) (node (lf 99517413499043) (lf 1044949476249747592) (lf 3350935) (lf 17047249022))) (node (node (lf 1630343) (lf 4228243495) (lf 1585318752055590944) (lf 3482023)) (node (lf 86321931657363) (lf 106115288719529) (lf 139104396091627) (lf 92369446043676)) (node (lf 990878240020267148) (lf 140200551866543) (lf 1745077) (lf 12214362166)) (node (lf 56628540153895) (lf 6241755205) (lf 3195163) (lf 16912449615))) (node (node (lf 95118293082253) (lf 62125695672361) (lf 131407143297191) (lf 3473789)) (node (lf 1237015) (lf 4362559541) (lf 69826572574823) (lf 94569274638376)) (node (lf 14966579351) (lf 1153027620231053472) (lf 2072701) (lf 14228602938)) (node (lf 8486322024707362447494) (lf 1695943) (lf 3178801) (lf 131956697071716)))) (node (node (node (lf 1335431) (lf 102816082649251) (lf 6376104027) (lf 3293509)) (node (lf 2214731785) (lf 132504104607913) (lf 132506789404841) (lf 1736711)) (node (lf 828746454143238280) (lf 11658630516849915559964) (lf 1974385) (lf 105564659515436)) (node (lf 1351717) (lf 8412670172895966150788) (lf 141304359002305) (lf 1597519))) (node (node (lf 13221601413) (lf 130304007577765) (lf 995415378645057692) (lf 3457381)) (node (lf 1812127763) (lf 11437512780695877238806) (lf 62129722712109) (lf 12886147136)) (node (lf 1286173) (lf 106115691405495) (lf 974947) (lf 13423247412)) (node (lf 125905692598437) (lf 876623) (lf 3227913) (lf 15302459492))) (node (node (lf 84122371432581) (lf 12819243183) (lf 1876069) (lf 3408249)) (node (lf 117108525670547) (lf 106115288703129) (lf 132507057823917) (lf 102265050841116)) (node (lf 2080595991) (lf 9371810785588751483038) (lf 974903) (lf 13893025846)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 3211559) (lf 1753300))) (node (node (lf 112710479093893) (lf 62126769446953) (lf 130857387475110) (lf 3441023)) (node (lf 118207768879251) (lf 3959857197) (lf 110620845065368920025317422) (lf 105564391079976)) (node (lf 2214830097) (lf 581699) (lf 16980484317) (lf 131953878499386)) (node (lf 10920940888539839889416) (lf 7583965261) (lf 3522869) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 1053937981860438178) (lf 1810525) (lf 3195211)) (node (lf 5436219409) (lf 8855301943827497287824) (lf 128108474212521) (lf 15301927012)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 13577312605488242360368) (lf 14228488236)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 141304291885248) (lf 1753283))) (node (node (lf 7231862348606289805445) (lf 1062946280693907620) (lf 8523603999) (lf 3211631)) (node (lf 10403094675) (lf 104465954168998) (lf 62129722662989) (lf 1245263)) (node (lf 88521223397517) (lf 106115691372719) (lf 811091) (lf 14362771508)) (node (lf 125905692565637) (lf 1925325) (lf 3260687) (lf 17047289982))) (node (node (lf 92919001391241) (lf 16040452267) (lf 13134568226422339960868) (lf 3506553)) (node (lf 99516071190661) (lf 833265998702641304) (lf 130307497500845) (lf 13892812828)) (node (lf 10805829787) (lf 1441187619047604256) (lf 25233899624) (lf 126456051843126)) (node (lf 127005338443943) (lf 14832738445) (lf 3375401) (lf 16913170556))) (node (node (lf 918828892453707908) (lf 106114751783085) (lf 57731273498665) (lf 10470088732)) (node (lf 100615985488019) (lf 8389091373) (lf 140203907735787) (lf 11274936360)) (node (lf 106113677910169) (lf 1630403) (lf 14093884496544902529118) (lf 13087801408)) (node (lf 97318121808009) (lf 1080978823360118984) (lf 3522871) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 90673421184014633310388236) (lf 139103053766869) (lf 3342667)) (node (lf 10805715081) (lf 3691405331) (lf 1925227) (lf 16912539772)) (node (lf 102814874558611) (lf 69823350956063) (lf 132507191877809) (lf 131952938975276)) (node (lf 55528894275589) (lf 1044949476249747652) (lf 3195139) (lf 16107044931))) (node (node (lf 581639) (lf 1433647) (lf 778333) (lf 3375473)) (node (lf 29139004465171) (lf 104465886920854) (lf 62129722466349) (lf 15436284006)) (node (lf 121506572230797) (lf 140200686117023) (lf 2072789) (lf 138550545711156)) (node (lf 8412526040113757855876) (lf 1053962173398220994) (lf 3178773) (lf 1753295))) (node (node (lf 6198790635083801870468) (lf 8781505959783715651750) (lf 108203214782563847118798886) (lf 3375485)) (node (lf 117108525670533) (lf 12752216234) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 10671579287) (lf 106115288670369) (lf 8389615675) (lf 105565599039546)) (node (lf 127005875298467) (lf 647239) (lf 3195179) (lf 16107880560))) (node (node (lf 9961593105864873607174) (lf 132504104607919) (lf 7584161893) (lf 12080701492)) (node (lf 7896026205551422750854) (lf 8389140533) (lf 140203773485287) (lf 125355600674856)) (node (lf 106113677861009) (lf 112713432342661) (lf 14093884494345342271550) (lf 14362869824)) (node (lf 8560118009301034123400) (lf 14832804037) (lf 3277119) (lf 8560118009301034123400))))) (node (node (node (node (lf 1335429) (lf 102816082665643) (lf 14899929238) (lf 3178821)) (node (lf 1695903) (lf 132504104607917) (lf 128108608659657) (lf 12886007872)) (node (lf 6789122479188201341064) (lf 8389042221) (lf 9372026984762365821102) (lf 98967589650476)) (node (lf 11476967587) (lf 125908377182341) (lf 1153061708313116862) (lf 139650862661696))) (node (node (lf 11074084997) (lf 130303739125925) (lf 139103053717661) (lf 3375461)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 130857723322538) (lf 12080840756)) (node (lf 120409073868947) (lf 69823216672815) (lf 9445818464106941382832) (lf 105565196386356)) (node (lf 125905692565667) (lf 1044949476249731208) (lf 3482023) (lf 1638479))) (node (node (lf 1122313) (lf 7449468967) (lf 6913040483) (lf 3359091)) (node (lf 99516071190675) (lf 106115288719513) (lf 132507057873069) (lf 94568469331996)) (node (lf 990879889489035404) (lf 140200551866527) (lf 138553767657652) (lf 13087719478)) (node (lf 56628540203047) (lf 14027432133) (lf 3178785) (lf 16913129596))) (node (node (lf 112710479126669) (lf 62126769446957) (lf 130857454854342) (lf 3359103)) (node (lf 30238650327059) (lf 4362559533) (lf 62129856897071) (lf 98967321215016)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 8389615709) (lf 14362820666)) (node (lf 8486322024707295297670) (lf 1827023) (lf 3326257) (lf 138553766936676)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 14967087323) (lf 3227975)) (node (lf 3288473609) (lf 132503030800529) (lf 128108608430249) (lf 1736839)) (node (lf 828750302635278472) (lf 11658900736126495326236) (lf 62129856946225) (lf 13087637548)) (node (lf 55528088969251) (lf 1630279) (lf 141304358904001) (lf 1736771))) (node (node (lf 11074183301) (lf 130304007577741) (lf 1135028616763637916) (lf 3539301)) (node (lf 5570224147) (lf 11437512784544503480342) (lf 68726792478821) (lf 1245251)) (node (lf 2214830101) (lf 106115691405487) (lf 974899) (lf 12080242740)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 3162383) (lf 15436677222))) (node (node (lf 92918464454789) (lf 16040468655) (lf 13134568226422340206660) (lf 3424633)) (node (lf 86321931657349) (lf 101716973658265) (lf 139104396091597) (lf 105563585773596)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 8523800679) (lf 14228570166)) (node (lf 100616656707747) (lf 15906480325) (lf 3227943) (lf 15302557796))) (node (node (lf 112711552966797) (lf 62125695639569) (lf 1908841) (lf 3539327)) (node (lf 100615985504407) (lf 3959857181) (lf 110621361578709332567638062) (lf 11274838056)) (node (lf 10625612834976808796176) (lf 680003) (lf 140754468831452) (lf 138550948364346)) (node (lf 10920940892388331929608) (lf 7583965201) (lf 3359031) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 1053944579064422562) (lf 8389369947) (lf 3244363)) (node (lf 9731940489) (lf 3691421747) (lf 132506789159081) (lf 15436144742)) (node (lf 87421711769747) (lf 35738356211759) (lf 13577312604388730732592) (lf 14362705964)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 141304291786944) (lf 15301640259))) (node (node (lf 73735) (lf 1062946280693907596) (lf 140202699612375) (lf 3285391)) (node (lf 10403111059) (lf 104465954168982) (lf 62129722662957) (lf 1736856)) (node (lf 121506840682651) (lf 106115691372703) (lf 811059) (lf 125356405981236)) (node (lf 8412526040113757855906) (lf 1794243) (lf 3293455) (lf 1736783))) (node (node (lf 110511187435657) (lf 12819226791) (lf 1062977070777794724) (lf 3539321)) (node (lf 117108257235077) (lf 1531963) (lf 139104127393965) (lf 14228357148)) (node (lf 10805829783) (lf 106115691389105) (lf 8523849851) (lf 131953610063926)) (node (lf 127005875314855) (lf 15906480269) (lf 3408169) (lf 17047388286))) (node (node (lf 647185) (lf 132503030849709) (lf 7584161895) (lf 11275395112)) (node (lf 118209782145171) (lf 8389091357) (lf 140203907735783) (lf 13892911144)) (node (lf 88521223381137) (lf 1613893) (lf 14093884496544902529086) (lf 13423345728)) (node (lf 128104984289445) (lf 941365585509941392) (lf 3359035) (lf 128104984289445)))) (node (node (node (lf 2483200005) (lf 97318390292645) (lf 121510733455517) (lf 3227987)) (node (lf 11879456905) (lf 1482805) (lf 7449960491) (lf 17046757502)) (node (lf 120407060603027) (lf 34638576148527) (lf 9445818464107210014928) (lf 138550008840236)) (node (lf 95119098552483) (lf 936859236700815496) (lf 3227907) (lf 16107724912))) (node (node (lf 1122439) (lf 4228259887) (lf 6376005665) (lf 3408241)) (node (lf 29139004465157) (lf 106115288719541) (lf 68726792429645) (lf 16107372656)) (node (lf 720662262378037388) (lf 105015911309487) (lf 2072757) (lf 139650057355316)) (node (lf 1368103) (lf 1679437) (lf 3227925) (lf 15301640271))) (node (node (lf 1155085) (lf 1450033) (lf 108203214755541699262988326) (lf 3391869)) (node (lf 117110136348821) (lf 12752216218) (lf 1957999) (lf 131951865233436)) (node (lf 12819095707) (lf 869299194036617376) (lf 8523833451) (lf 12482797626)) (node (lf 127005875364007) (lf 778319) (lf 3309867) (lf 16913186940))) (node (node (lf 1302673) (lf 106114751766697) (lf 62129454227497) (lf 12214255623)) (node (lf 101715094462613) (lf 4362444829) (lf 131407411994799) (lf 126455112319016)) (node (lf 1335331) (lf 125908377215173) (lf 141304358887647) (lf 125357211287616)) (node (lf 8560118009301034107016) (lf 120960574849172) (lf 3350935) (lf 8560118009301034107016))))))
set_option maxRecDepth 524288 in
private def p2456845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfda1fcc3e307f10fd61f183f481fb010407e40fb808203ea408c2511021079602181e483c7010c0f1450587d214120f0c04303c1079e02181e688770f9c21d438986e60e221c5c3730715140e1f485028a0f0fa4283450987d214221ccc3750731142e1f4850a872f0dd41cb48f584aa23d22bec3e70af924e6223845c91bb0e4c23345b5872623722cec5b500f900062ce8000926f013c0fc49358902120c3f2493390160aa22fbc6690bed210e0518842926314dc150492f8502022229cc6690a7109de1448277011124b610482dc9027015c4094615875e13b430a865b0c6924ae333864a81f303e415b492987a60f5411b49278082010c15e49258112248e02080430565248610582dc9007155c44f88030ad5247e1e483d30a4919660cb87e48c6f027c01a44a18942160a2d7c5af1219171e18482f10d9916be1998817114105be03e816f0b5e19642e34351810201fc1a845fd81ca011c084432b865617f403e45b58c6e16d248ec28702f6204a466c5491199246e0cb871892330f4c2154917852e22ba48ac41105bd244e2a6875090270fcc409491180ca04fa1c6c3730719243e1888364921b0ccc1b2490b85a20da2484c0f3080d218615b82b501de2182483c1d3056924160b180889207103c20148c18a922302480c3cd07920e72323c4df0c8d20f61b1836902c620f247fc337066a02221a5c28b10790d261a4834b011123f6079810e91f7015405348f98906155247bc0e50862101a47ac4a5042923ce0cf8209046523c6104818a91df075427c846891db155c2bc48eb80ca23aa446c889111a23ae0bb81468b3719642cd80008c171924305465180b607f2327c64f0ca219022d6c6490b5920fe162883e91d309fc1b048e785960a8a472c2fd0f0d187630e83ae91c7065c23f81f091c306fc15e48cb888e11d445588cb08a1237e14b82ac90830ae415b82571081237602d83a291b3011c46c48db832e213a46cc1bf03dd235e0bd88448ccb0a1413a80888bcb09c42f2807c8c5b15ac332862c8b6316c403e48d5888e116a469c1610255176603782388b4f169c2ec48d183ae0ad2467c0f7057123362a6875a8c2f185c1d748cb9072175a464c0f30811231e02381f0916f02dc45b48c581e60ada461c179028d23062a587ee917f03cc16482b6917b05e42b783d7028d22ee1468528820304040fc4619839e0ad22d1c3af0b46186245cc06f04750c7e0e1831f055122de0ae812a916b082c11c48b381e60ae2458c393090e11aa457c553038a0aa2456c03900760ab2455c475038a07aa0dec32d05bd06de0db8007037917f62da86370bf922a60ad85bd81460222060c0010182166c32c85bc914f131428f48a589e6119a44ec0ef011109ee13d80888da7227436986d70d421b6445286dd08e6150436d48a588de1b4433a839310a603b4451801508d60744362854109021b6a451c05307020e8a450c29104fa022244fc5490aa9093e051824f0111227635085550a96153436e86d90d96226e369889981e6214a44bc44708a122561f78516872b0e64247839491271284283825b04aa0b72448c08f011a0d522bec161082610ea2bdc57d0a5615ea447c52f0a6615e2446c0651111222e2a883210555222643e8089110f04641a082de90fb081c43e488584ae07f2441c4e50a21102e1c9840a9103047405c487f8c2a0eba43ec33f05b921ee3a082ed0e1121e61a28347011121de190878690eb0824171487386220b7a422c32f108921c60aa885985be0b8c0ac885890df09cc044486d86860ada435c855109921a617c82e50e15219e19d833d011121960fe818503fd218e19682b690c3074c044485f85fa1b0242ec2090469216e17c82fd0e3d216612980888fff15342aa87ff109d215e0d4828303fd07ee0eb81fa90ab18b42aa85a70ca5214e1c984088ccb19143324851839e0ae2427c29705412136223847308a5212e19c858290930054423c37306ea0e8a422c331011120fe0e9883e90870934420c159011120fe19a82b2900309e40e981fc8c532004314483d84f2022241dc63f10731984314483786660b7a41ac3a507460f1c1c6480988fa1554404835490670e4c23545c58b82196c2e24831906209fc141878290631c34146871c905320a43bd45cd840217742e6482f819204322eec65b0bb920b616782d10e4d20ae23985548f231e4400a476188ee1552315c6510c551a0e3b08683002920a606c810c904f0b3416786ec904b14fc2a287d490470ab4410c5ef0ba9207e0b08128903b0c842bc462580fa0ebc2d8865b0c29188e31286228beb199c31e45a98b5217d2333c6690ccd206e328864e903318c43254647886215d22f9c66d0ca217ca2f6c5a90bd914e63238538902f046416f48158aa6117429b82ac8b73019411d45a580fa16942dc481380ca029a408c18903cd203e02380a6901b08ec11b8187042d197e330865e901717bc32546318cd218c22f7c6690bdd06e6002800f0371202632786510c011686000807d0b3a196c2d8459f800216842cf46038b52180a403c0e50555201600083af0b3e192430b48038cbe2006330864c8fff19342f5c6610bd517962d786590bc91ff616d82368ff712340eb81fc87730ee400a47f9838a117429b82a8838f071c273845c8fef1fdc3f184770fc91fde23e84730fd5) (ReplayFast.packedGroup 6 0x1b56002800f037516f6126892e83630c2417d8784834706c40d1837508d50c7636a831c82ab05542de49e38ee20bdc371425784a6095c0c549e1837e07e24c5c4491315277e1bb83fe93bb0b44145827911fe022415dc0ef0575276e075882e92630ddc05d893108a5181e184876f0a7a1d922cdc59b0c0e0de20fdc2c903f5276616480ef021d06460c8859e93af065c22a4217847608cc263821693a305ec4e849d589e623724e9c4f308d127460b98088932b22c44ca88dc921705e4485424f86720d8c1b08157049d273e2a5847b0aa92736238893e8b43070c0e085a081f7059407d49cb8bde18c4156845f01ca0e3c204493f9292139449f45c58aa211ac23381bf09be171434749c981a60ffa4e3c6671291271641c89b4912f12cc0cb889682af055c15b49b382f605cc47f89b29387113c4e0c5310ad526fe23f819703d526f627484e30c4926ee25182169373101c15c825702ce0d324dbc4710a9e139446a49b586ee113a4d9c66506c1258639281970ed112ae25589608af713944a4857b0abe250a4d8c5610ae925060cb8940935f12dc28949ad82f60a2c1b445f38be625224d5c2fd05d61c924d4c10f021a05dc071428f84a20a3a4d3c9a5125a19da4d2c11d05bd0a3e0c4821484f70a3c13d49a3852e0c6415549a1807a181430b499f8a6615da44ec2c711fe0ad415b81df113926462588990933b065413284b71195266e14d829d000116ae00e804b06f2176c2d54999850e0d924cbc28706d1265612c81e093270a142dc499188922552276c5dd0c6a13b2120c247048207aa4c7c2410c292636224844e863f0a6418f498b8c2e112c2cf49838532260a4c4c2eb05e21c9a4c3c299115d2616190857693070c8416c498184be144a4bfc4e30aed25f619c82b6897312e42b5497b829e053416c4979915a19fa4b7c44b12dd25de035803492eb0ce415a47c789be129a3dcc7c70026002400886768cfb1ee433e47c38f86004c0048011002925ce2a6872292e30ca419385b092df063c228494b8a2e252c1f785b0803707ac00d81ee92db032c06d867292d7259414c874492d3097c0f5496787c20f7c2ba496586de0dc429c43258ac610d4192494b8a2e144c1f6894a92bf158c19184e90aed1bde37b895e92c706cc1514961896a185a4afc0090026004430d45cf8b9e07324aec4e50a9e15d24adc4ab089211424acc515087e15ea4abc4e30956144a192c3250af10216042807f052924fe2fa85128cfb002433e493b89be160a48dc36906c60cdc33247798ef224fa18ec0091275064e0c9891a86370c6c18e85b29283111c23a84508e631cc44a04955832a11424a9c74d002600240088668907720ec28949518876100a4a7c25703c525362b189489297138c2f149498a9e13942bb49478aa6071423a844708bd2516268856e928710cc21a8624822b002408a494180260044004865a927f004c00880090cc117162f98576822b00440098610815b02b408a85c501d124f633385769277004c00886428cfb004c33e492584ca145a449c551055121fe27e846690e3057405b80fc90c30194119481189fa129a3d2c28104e624923d1c32d058e0d7c33280ef056d1e7e13f82d106bd1e6e1c3803309b208ea3ccc92100211e561ff8791816a0b7a3c6c2db06b208da3c5c05707e6029a114c229044e00d23bac12103791d1e2a488c103ba187a395c68b05bd1c3e08c834105c11bc61a182dc8da3013c05346b184ea0a1434fc8450112046417046998d8a065c36d4695852e0aaa347c29705511a2e09383b68d131ee4104820b001219f600886748cf308dc11984c7099a004c00481ba8b5f1de410580090ef2082410580110cc1021e2c785ae8107020c04340158d32005233bc69d0da119ce33986b08cd31a0433446618d0e198232dc67d0cb519d634787908c931a4c32446458d2e1912321c6750c85188634a86208c3f1a7c30f461b8cee186a308c6790c21183e344860e872b0f941ca45ff8d1617fa1bac04506e90ef6021881087330f941cc439787ca0e5a01ec3dd06da00f2009c0130779002600483bc802300441de40158f3e0052368c7a300291ac635880148cd31d1c00a46618eea005232dc72b002919263ca80148c8b1e6c00a46438da20052310c7990029187e3d280148c371bc400a46118e1e0052307c78b002917fe3c68014876f0edc00a437586ea00521d8c3b100290dce1b980148bcf17fc2f345e18bfe17822e9c5ff0ba50ebe31083ae80fb188403e460d8c421832304c6210c210fee32483fa8b9f19242e745bf8c9216fa302c6490c1d178e32d887e8003196c00045db8cb618222e5c6050bb5172630285e28b6f19842db45bb8c8a190a0c1c669030502c633480b087f7187c1fd43af8c360eba0c1c5c9030516de2e58182816316ec058407d8b6e01f22d9c5b300f920f6020883c908f0b24430461587c218521f4c3e91125021e0438870906b211c41a48bd885222f2477c54b0ec120ae2a5882a838f154c0e348b5899622d2445c473112d0e561ba839490030a6444544f1858a20020e6c03b0399072601d81c8839700ec0e543fb86de0fea277c3e109dd13b61f084ec87230f84278437986d60de2025c037009500f601e839081d300e407448a9891a23ba127c3e9049d0fde1f388a880bb00fc02e43e387c6)) (q (ReplayFast.packedGroup 6 0xa7427082af029601f2527c19714dd196638086590e7521862a282310a7a218443a8a4702be003443d8209034e293c25482370d6229a452d87f094d3003443d82090462069c2a284a9046e1ac4534873714df1f9c535c2fd0efd29a6006887b041208c40d3854510ea291c254823702be093404480a508f20c4425987030e7a1fb44e784470c9619342f78839122e114c3ac83770de21424253801314af10941ec4a4f8a7a292c3328a5694970c44534834308f2292c37e87010dfe1ba44f586291439292e5258a4f14ba1e0a525ca4b0e0529a623c8a611182298c3f887e70fda21544f54a639182298c3f287eb14cb1554314888a94c729bc335c66b14d1295e23c853d065a1ff4422836905aa034c47584151182235c3f887e70fda23bc31489ea91af155432688390cbe15ac298855708a21fa2430c00d10f6082411881a70a8a210c4308237046619e4254818d11ae05a41888a6510f20d0c0bb86a30d7e295c3f187810eaa15345314a5794ae1b02532ca6108f205640b4831114ca05dc044833f149629ac52d866b14df1ce4536c2fd0f0129ae53487f494cb1b045328a698f0e299e17e873e94cb298423c86bf0cd61f8c3c088c114c709b4404466b8aae252449f866b04da20e44f7877e94c31b9c3818a5f85fa1bb252eca550f01296e39d8a5985fa1e0a52bca3d14ab1c9c3bf87431446225a525c7850fe209b45254a538fc61ce446d8754946f1bf43808705139a1bfa0d3c1a7146e08e2528c5571291293e5278a5105fa1c0c13687f094a31cec13686e6949f292c17e87370e461b9c465873894971c0c3ac87e711961fb2523c20905ba0b8c0af8231001a21ec13b88610cf128de2648a36947b217c35342318412003443d806f00ca004c422887905c6057c444834f04ae096c11884a690c30824006819f10c20b8c12b8a3b82be022226bc4d70996004a33cc23709a619e251bc4d5002528d61268a3488f328dc51d87e308f21f9251dc47508fe1faa51bc6fd0e0211c437f4a23852e288c4574a358d620d3a277c4b308a901f61f085b100fa000431c801b04da13ba515c321112521ee09088749077120c315881b08a214b447c47fd86660b72340c32f05c104e6272883a80cf28f4033411f8a4e0f2c2904067946a019c143811f0d020d7c09c874d8e4615143a74139853e1d3c3a6806f00d604e451d8140827301ac06681390cd20824170474d828e034c06e80cd05aa23cc3344681823e019c1438a350d021d34422806502861ff409084d3098e254a08fca3500ce1d043898759023e08961788722823f28d403382870d021d345258a4706be0d4451b86810e9a051c0a082a300de01ac0af8225034a08c4044866904b6047c253895280cf019c3ad874d0d02021c3a0887b14561d62525c2cd1473151435b4a2b85ea1c2243dc53f10f61c8a033ca4b146a28e40a3806702820a442b88a2b0eb21644524836512a604841a84a2b946a28e45258147012e1c24527830714561c8a51dc1211476254a527c1110d51293610882e2949728e451a8147149a0f445254a4d946a051c039802d14970ffc3a74a49898a15ba51aca350e9d291e2c789ff147e05cc4504a4580d608ea51aca3514871514391420f865e083a51fc36906c60a444334a35946a1a043a6874f146628fc17883070e821c2414384c7041608dc032869e948315043a94a3f946a1d3c51980810d021d341788741108a083e10782dc947b05e43544a3b934a0b74108866894731d3c06986a8946f037c3a74a358eb2109c3a74a33884a107c4a94a31840e08ca517c12105bd28b625182dc80c305ec030814694570b343544a298a7a1d3a1c4c3890069241601f836906c6093404f8904944f0b1c15b4a25911e22ba478c19f11e1288e2d4862e934715444d14a2189a6131c3dc4a1f824205124dec20b098e13cc25349a185a20154083479b870a1e6a26ec36d13410856005821489b7136c1da84dc8f3700b43cd494387c226f22d0c03b0b411fe62a987f887bf0f7c4a149a187be2682508c2c51421225e23c88968b370dac2cd4841808621020d1c489034528762a68554932b121c4ca4937850224da4f9c58f13e51d1e3a388cc810701fc04149d5891627524b6c0d112d91c4e2c88944822b1c4c08a4395808a0e521ccc04507310e5e02283968f97051c0a0806b023a187a395c7cb00121caa50dc18903c5286610382dc942f082c1714a158032030207ec07f00aa03f4087472b8f96004c008861e844f018c0028033004e087c11382df014e0f6409b8128842b049c007800507761cac10a82e294270cb415a4937835624da4dac4a9136920ce0eb848f1065268621989a0942328244d688fe81f323fc07c8088941f074c19f82b4941b10a42b74a0b833612dc4f54a0986c20d8c13c89d0940f04740a24a058572058c15a4a038d4e0bf435645758aae15d2500c3430b0527fe1b4836106762742014c02903f1010e02080430571013e140804f13fb06ac0ff49fb93f61cf4176871e93f70bc417a87068c8f0e4c46e8647080527362ab84b3139923d647a858893f31dec133871493ef0d7c12e89d0842b094c10a49f5865a0d824f9c33b13e313ec2c149ef896627aa4f6c55112e216c421a857893d7111c238845093d3016c0ff49e783ba0ae24f2c10b004a043a497c0290719) (q (ReplayFast.packedGroup 6 0x1be22f8c1a50e65151e43d820903ba062c0d282310296159407381a70a8d175e14b847f0176051c20a8233031a08dc254812d0ad6280c33185f10c5613bc270836b004214b44bc82ab0b9f02ac06045a38b4600340738007001e082411886b10466069443d814b0aca173c0a380e10f4602ec437818d034e175c2fdc6f909021f3a2ebc7330ffe1d3a2e7c9290855168e073859782f21ada26bc3111259130e1048231046e003443d8013125a204451a443f87a6050a206c5370a5a0aa21ecc8f70af10f0e300864112b20d52187c8ab1042245a0a5c87b02960c3c26b8a210fe10c3e0a58209046208e40d280e7148e1f4a0a5c0e710f6082411881a70f9e00340a5820905ba21e411883470b7a1bc4073887b0faa135c11c8237031a069412f8843014a1be423e830f0cae0f0a187c47d061e20e432683c3943a1d3a187c5cb0bda1ccc23e830f002620443a788ab0fa10c6e0f581bf0315076e11b82330952063428b81f107d6203a0a5c87b041208c40d3817f07b2052c4798237046612a426b818d0d361f143f387f50e0611f42a4889f04da192c32b864d0ca6199c30185cb107216ec0f881eb09c227ac28b85130a6210fc04884e90632173c18d414b83b6143443d82090462069c10c825f029608b420684830b461f9c3df87970fd2152444f82dd0c96194c18886670b760f0c0098429093b165c2b743c3893a129c26f85770a2614542b083c3075e18cc26145a387b2103424180e7001a21ec104823104be052c0d2822d033e06340ed850d0fae1ccc3ea889f0c96195c326865305ba199c30185ed107216ec1888843049a0d5414a80a5061e1f1a206c0e70296067c37c414b81ce21ec1048231029608e21ecc1db078b039c3bd430f88520f64498814683b7039c006887b041208c435882370297135c3ea40e7801a21ec1048231034e086416b817f025a151429e814b10de2184496831103b6062c0c685d7046e19e425483c50d361f143d0873d0fce1fc4240840d0fea152444f864b0cae193432985ef0cce180c2f688390b7613844eb85370a620a842bb802109d210fc3c2830f065a21142fc85fb0eb2022c2cf859d01ce1a5221fc57904da0d5421f8516881b12043d0869b0ffa1bc43c2875904da153450e87ff0c96195c2f785cb0d2a07c40558a14878b003443d82090462069c0a5886f10c215142eb8679125a076c0c5818d046e12a449a831108b2168c39d879d0fca1a142b885570a92155446b864b0cae193433385cb107223b42bb824109c2275c2068449078a1852342c73b126a21d452c45a3801a21ec1048231034e052c43788610a8a175c33c892d03b6062c0c68237095224d41888219025a1a1439b85a30e7e1ff437888790e4e1c8c41d826d0a9a287432085171012195c1f581690b96231c05345a3862215242d18727107609b440486410cda145c21f88ec8b4715242ab872f0e520c4416b83531076227c401866d0c9a0c344768577107217ec20684e309de0f142d1468590f6082411881a7029621bc43085450bae19e44968237095224d418886850a92227c401864b0cce10f44764685829621bc1188861001a082443d81a70a8a24b40ed818b031a175c33c8237095224d4188817f025a21d447286f114d60bf434287730e8615343ff88f90c9619342f788390d2a275c0558021018121d63fe832d108a23343ad817b11ae21d43ff4a038bd6197c46d856b10eb02ec20a81468baf08240a581db031624b4437823110c21514006887b034e1ac4116884310ea057c13b85d7126a280c0a38415084a28f44088012947b28f452f8a4f14cf0bf439b4a5f85fa1cea527c4b31006299a51ec7870efe1e0c51dc4b31005280e0698a028baf00344968231108621d40af82770412052c0ed818b045a1ac412f831110de218429e854510f6069c3f387850fe212042eb86f10fea152444f88090c96194c33385bb1476051c0698a3c947710943e3c0130f8e25622ebc53d041200344968231108621d40af814b10de218443d81a70fce12042a2873d03b6062c116818d146a1d6440887ff002602ec212814683b724b4188814b10de08c4430853d0a8a003443d8209034e06fc0c281db03ba08cc11c825f0d6212a443a815f011209dc2eb873d0fce1d643f8854d137e208434745d7947629ac240819703d617542eb85a70bde20e432984510a6e14b415488f90ead28ee39b8723090215342aa864b0c9a17bc32f82a90a6615ac353841501a623aa478c2fd0e8508c6118892c90df07444784861801a082429e85450dce1c0c43085450dce14f4381887b0412069c37e8237046619e4254818d0e0211f443787050a920bf437688d7113e105432b864d0bda20e42708537054202ec0a381790d4521be3fe8a5e90c31ac452f45bd801a23cc140886e8297052c49644e1846e08cc254818d08a1052e118853d09c2052c43d8209034e15142de8237046619e4254818d14961ff42c945bd82960034104853d0a8a1ac4523859889c308c400688f30502093451d8874829708c4006887502be052c2de88f282971514118853d10ea291c0af800d10f608240d3817f08f221840c6823304be0934358808901161964530807d8622293c33d87290e6e1cf43938739139a152c4e784470e7e20243258657068617bc31885cb0e4622bc3fc81c7038a) (ReplayFast.packedGroup 6 0x1b8417e86ce8c6723943fa462f814202940fe45f18a5a17c22f9c47f08a117c625b847f12a910761dd841d0bd31f543708425083e1ee2211c427083a108c18e45d782f21e7a2dec0f3144d16b623e8a1c8b37036c2cac06b028914be0bc835e8a13192c2aa41838896060a281c18903c1135e07582b88097012c2d685b28987071411644438356291221fc1a911cd0f9e14c8a2a87cb0cb41b141e58a9607921efc5710b290d3e0cb81ec861f0a5c18c8892854f0f941f384030f7907962398a64834f202c2aa418b9072193444f410588ee152c42a8a0a810b26b44228a0880fb0384342800d041208c403e808505ba0d1c0f2818b0e760694119823910860f4c082418b81ce038434287330412039c070886f0b460b7437c8311054e1dea042c0e10d0a151c2d1886f00fa21ec1048231034e0c3c18d81a5046608e40c584d3049602141a743c5926a1c0218dc73709021b9a187c30f0a1a17c4070430f81c21a142a385a310de003443d82090462069c0a5807d077e0c3c391867b0e521cdc373873b0e4e1cfc26981e50cf20c642ab8551143a08e408c825f0c96195c326818d05c2199c30185cb0cbe210c476857703e2050c1208891082a15ac25783de861f0694119823907a6134c43080a3020b1afc068814681c30824082800d046201f438781e509ae038209cc13913d5095e3e784b30fa5079613b84d3046d03861188209020a1c3c2de86f100fa0ed40a580e7001a21ec0d384790a0603840f281a5046608e412f84a90fa61f5c2ab893f0fa1079612b81e5095208dc12f830f0efe1e043c389cd0f050c3e3e984b314cd095e0c686590466097c187831b0c5d079623c856514c62982070c32d01c1041603e83b50296039c006887b041208c40d381e50d621ff44798237046624a425484d3031a069428180e1062221140bd8147017604143ab85f30ea5041637c81050e6e1f943f18297054214bc2f44105820a1cec39c873f09ca27ac2a98557127a189a082c8db0bd217bc48b87d081c30824118800d0d6208cc0d2818500fa08dc1e5892901ce001c00789f704ba1a7c4e880a7028e041407041e580fa052c006887b041208c40d381e5125a095c42183c5033e16f411c8119087d0f160f2863284af082447982370dda134c12b430f84be09dc51b41e583ca0c3c49641e583ca01f40a58209046208dc11984d3034a296a187c1e503d201f4006887b041208c40d3825f10860f14187823909520f4c26981470fca1fac3ab80d10cb2232a187c25f0622079443d82090462069c0c681a5148e0c3a1e2c00d1086097c18881e500fa039c003887b041208c40d3800f078a08e40c681a501c20c3c09f811904ed0f1626987d283cb07a41048231078a0694119818b049607921e2c00d10f6082411881a7078a052c3178a67032e21d21e2c87b041208c40d3814b078a09b426143c589ae297203ec14b001a21ec1048231034e004c49682e30622046403e8239046e129c0c681a504be1ac413b824d078a110c28486f1061e130c52e430f8fd61d5c3f2830f0e75130e17e87370e721c8c25988ca888701f410482e30232151c26143c58412003443d82e3023208c403e823704ee1ac411c81a50b7a24b40a581a70dda095c34286e680fb08c4104800d10f60b8c08c85bd125a0c440a581a700fa110c1e286fd0dda1ac43fe85a304661c1437f818d0bad0f161188209001a166c0d282330d6201f41e2459b84620824006887b00260b8c08c85bd098e01f4221866b034e18bc2cd466b90f6082411881a708f211fc2d1877e8c5f063411986b10efe065c393459b888601f4254887b125a0c440a582090462069c2cd87270d0a1e0433586f114a9166e221800d10f612a41188209125a0c440a580e7034e05fc35887fd0b460cb42cd88448be71d543ad85d793de155c4e386268b37166c39b87530fc61fa448b85570be5166e0bd859b13d61f422cdc6270cce166c39c8a510e7d166e31785ed0c4e14bc3aa87ef14a6155c2eb452f8cce17bc48b8a510eb5110e03e800d10f6004c26384a90462082417181190b7a24b418881a70fca1e0c38086b10b460cb411984790fd61d5c0c681a5088e1cec511845080fb21ec00984c700fa039c3e9407d8462082417181190b7a039c03e86f887830344151425784ae069417e86e684af0c4410482330316095c12f81e50de228da18dc2af05fa1cdc4e6873e855f1f8c0cb873883b722ac3a7407d83b609b41a9887b0026131c254823104120b8c08c85bd125a052c2b280e7034e01f426384790952082418881a50316095c0f286f104da001c00787470aaa195c32986030b760d5428b87d70886200a03ec479041205fc525818d10c2022c03e41db801a21ec00984c7125a0c440a582090462069c40785f11042076c43c42a78296203c28685a310de21ec1048231034e069411c886103b62082116c2af0a5e0a9a0edc4b304da11fc0bf854d143a202432586570c9a194c0b485ef0b9620e42dd81db0a2e08b40c5831b037e06643e3840d055e0a7422780390782166a410c0e70a8e1d3a2f8c5a310de08c410488210be2218243ac0e70e652186119818b04960a522f8c68501ce17c2410c5470b46020403f834f869e24b2407c0e710f6082411881a70f9d1f1e49a854d12662872342c14b05fa168c1e2463381ce)))) (q (q (ReplayFast.packedGroup 6 0xc560708a64846326cc069897881c3038416182310dce1ccc39283150e6a03cc203853d0862273c39e892b11d908c6070823113110af629e86f88463038429e89b281c30b0c070823101e61cd2118c2c301c21b9c23d873304621cf44e7864b0c62199c39a8409071e101c21888ed06220af40df845f088e150439b42318586038407fc53d0e650386161823101fe11640708a6908b203845414a6985f20bec36386d701ae0324321840704120cfe2be82e281c3034c48980e105630be438a4231846203cc158833f14a6196219fc2c314a6216c490833e94a714f43e642318462196411882fb141314f436b48cd8a7a1c52118c4590462297c22c81e2867f04b417e89c70bd229aa118c1e30f9a29a43d588cd1412109c084838106f6051c02b8649046201ca0f1ca890812078c0228341067e02245018a5294d305dc17c82e50e2e1d9c0708a6895130e5c4644a87833e07e4139828101112a1617482e50d912a0e39a8a8185f61b6253fc00300a205c413981ab14fb074c0fc4a7b834206bc33a417180a2033c53c810702e2022253cc05502ee041a511c171144529de13b823a929f0ae44a782b694eb0b7415a8251143529ce0b8813e94c3108453041e394e6078a501c03f1405002e005811d12220222539c2bd03120b72538c42102811f1e3e3815f027d078e15e82dd04a2078a537c25b072929b6067865a8c1318242e84a6990aa002c5344a6b81a62334073887514d3000c3244a5d80d619d252cc0d31225216e42d873d06021c1a525c6e705fa1c0a434c8690e4a0b9c383406d885201b40a34a339356262439e4953818a033c33b4927818a033c3244913818a033c33a48cd81d62202460c25f0465077e0ef833f057903de07b875b01711f6e39a824f849e1f6c2a5854d0eaa1af407988c1119a0ce451348cd8a96093c3e8824f0a961e042a686bd11821f6c29e8a588b7b15043e845a38a7a1fb2127c54d0b7a233448986a9049e1ba43a4839300b6123c2da887f074a0f1c4a98437080514b61728766849f093c2a689270b7a1d6452588cd0a9a14ac1788309060e1d0436587090666168c0bc8067134a1d5c3348483019e01ac0a384150e9e28cc2a08a110ea612a4296493d8a821f622dec9271496093c4668339058e248c2de87df13ba0c2418386d90e2e05e43d14927849e292c466854d0d521b0419c82f106120c1c35586a10d4a1dd42d18921134a249c51a867310aa24f435b424f8a9a093c52d8a29119a292c19c85bc94b714f435b4a358012004c51a424f919a292c2c689130d720ce41638923049d296640780f314b5292e52588cd0a9a29743be874301e629a43a1865913121c3c1a18685124e269452c866094d32974532c53d0ef5296e17e8a5a94bb292c466854d14ba0bf417d89c7101e19644c4870f0d3a034c1a189210bd221d252ec56514ba15345328a6792b21d3a532ca4b1132298e29e87a894bb292c52e87cc94c310a40044a5d94ba297e17e87de94bb244c46682fb05f20b9436c87170ece034c2138343124e21d252dc9890cb21c3c34e8343134e296642a8a55819e0134529c177021129462a0877a949f22643d44a4b8d6e11a629e8468919b15243f086c3119a291e44c87b4948b0b240eb82b29143075c4504a3f852214a251ec1d7114207f2200c4010b1118b60be8175011114b6316852c90c703cc4314a3780ae044251ac0110ce528ae085811101e201540444a2382ee022250ac0090022004c3104a118416204213dc27b0ff50d2616483489413109c4e44813851205dc40940a58a3e0294290434980860d2442349ff80ae27fa501c057011127fe0bb811093ef0b240eb82b893cb01444f2810d108600bc0fc49ef818a1982234c85f0d590e56236839508d1273627e846c93130a7c4e6898905fa1d724e6c9cd0f0925e64bc89eb85f60b9436649dd8fbe0bc43b349d18faa0bc43b249cd85ca1dba4e3c77b05fa1f524d9c77b135b0b943b249798eba0bbc36747db8a961f6a49fc93f0f61256629e8758927f11f43d64423884617a249ec0dd084a018249ac2ef0dc124ce004801100261922498c4810f59246e34f8008920b004400980090c891ef631484528a5b14b43de469f884a1a7a47fc38107fd23ce009860e91e3133c1f8851e808301040228408849f093c42542a781760ddc15348e58a761f52153c41507fd03ee07d8402810b0a9c042407d854e01f2070c2a701c11a1615386848a8f0a9c2a345a3854e168a46bc2a712090d2e153834a8cf30a9c33c48cb854e27fa463c2a7147d052e153814a81cf0a9c0734231854e08c20aac2a702a9228615389dc81f30a9c07c489d854e2842449c2a71365224615389d0911b0a9c44e427b854e09ea444c2a712350026153800880230a9c0084799854e1e62332c2a70cc91e9615387a48d630a9c3584013854e004a3d1c2a70f4521ee15388fe90870a9c4214349854e0d2243cc2a710f1219e1538866907b0a9c41e4087854e021a423c2a7108d09de153827690830a9c4204875854e2232430c2a711412166153885890ab0a9c4444845854e2112044c2a70111208653687ec901f23c43ac47218e420c1c3fa47c7827e051c208812a8f7b065c25984508eb715f4203474780de08cc494802f028d1c3e42d8785060e1c3234fc0dd0cd70e141ff46598362) (ReplayFast.packedGroup 6 0x5c0a5877b0faa0c0c36b82fd06021ccc15887148d0b09ec03e866087d306a415142b1859e06a41e0414b8aca20943bd873305f61ccc36b89b30e661ea43e6877b002e09ec158805b0aca052c33a8913035601ac01a88b506fa19f4090842107d1167623988d487b309cc51842318d0a273a073c5ef0cce0f6434a4017802e08c4073859d0d9e1a763c283090b851a16405891681cf00fc00b82310a7a1df43a186850c96039c2e1c5450e4d039e3c285c306220c843ae870f05ba0b7c073820b0242246a342c6ed0aaa120453445c3852e170a073c27b01ce19820afc7a10aae2592021c2dd02be0b8a00bc231002e010c2a287348087005c11880430b9f151437340438b3a08c400b803f0085170e2f78667055623dc47640438086290a2e0c5450e79010e2a28042845b1c7c175870a8087010c18c873d0e72150418d85550c96199c4768431045a1cb200bc0170b3a297a00bc03f053e08c42ce80171495151e1c985c4802f0a7c407854105fa151c00b430f8902155200bc6e105f20a7c3d0869b0e3e1f9c24081970aaa1ffc3258a330bde09ec07389a3061e19dc05581c1002e03022cec53d04611656029803482bf057c094453381aa258a296c4c50cf9130e0e085ce893b047450b8010846308c43bd4489838a24e2118c2310df10aa64cf82a88717069442e4231871608c41a6c3030fa908c61a682310f990e2e36b87cd07161be2206c83500660e8a1c5c38b069a0c6420682310faa150c2fd85550c96199c24488ec8463103429d85fb0aaa192c18c8231091310c43d4822d8cce17bc11642318aaa192c33385ef111e0aac0728230881b010c3e8422d8726102c072822c87170e2c3e64247848e0aa21c5c6f9081a0d341c5804306321ccc3ea87d10f52155c1c984870b89103637c834d0a760e2e2fd838b0aa9010e02189ce845b08b415581bf0a6615dc26f846c87d3033c2ca438b8632192c2f781fb0cae17b4021878f0e661a743e787d113461a3c17c827b11b6070438a80ab01821a1400b8674869b00fc3a7427b818a04ea135c18d115507ee01c803b045900b6016838a83c7033c4f7413b81da2202074c12114e101162f786671449010e23d83190cae172c32586670c6217bc0e288af09861fe4206845f053a223c01c83e109d60db421a80e90b82170c4cd859d04d6006a01fc03f008a010c3da87e101c3016c16480f311920c54428834c8087011401f80430586036418a87e0808700fc39f8043007e291c3f04043807e1e1c02287e100860bec371404381e6034c0f18042808b00fc3eb404385ca1dc201fc043008a0b24070803f00aa151409d875b03ae211c5028a6f011104ee02280e100b607ea070c0430a8a0114164804302761f3416480f3062a232442880e083f70e5c46487cc8277031c075810c80870114021868704f601143be80f311920e5c0fd877a80870114164813b0086233c54187cd0592034c24480ef0f561cd44ff8089141e14b209dc13b07d22a3a244c0d30592042c53c884087d3011416480f3062a232449e8851072e016c1a6873305f61b5a1a6c82f01ae0dd209dc13b14c909ee467877c83f7016c1648851021a20bc06b8660827704ec13d88188347075c24481a303f509ee02282c90086233c541413b808a20641648043119e075c1ca8a05056a096c044834d00aa05dc13d811107d2141c24e84a502760b8a467c1d7059203cc46488cf148a21444f28374903314ec29e804505921f3c3e680f311920ae41c781bf103124f61648315018a24f240cc7d1088e11cc2aa881908bd24f616480f3062a232442880cf06e920a61f983a48eb70b0c07983150812279c06380e181aa0dd2022c04501c21e043be88990eed011602280e10eb60b0c06380d501b21f443e680f30812279c1ba475b808a0384414875b03be226e06986588eb71d6c3e648299052011444d873501a62a0244dc7cd105314f4070875b949e1f42118c8530f5101161188045146614f4022869d93661cca022c04504630b0c18a85450f99011607082310089151e17d83030e7908c617d81df8e721cd4079840907261cb207bc93d0f99038e2de87e2808b038402286dd11361b62022c0e3008a1cd2071c0e101c6297c07980f71042077c42d82fd0a8e1a7433b806b14aa02240ecc11914e5038e5298045910e03cc0f1840903be011404481770212025c3ad813e81c308c43be89a90462038422c80f308120e5c07181d901b21dea0ecc72712f2034c3bd40e381e61a1c22c82b9129e0adc007800703b20d040448a03021e05dc414872714d6038a4d4c23101c20cfe18a877c84630cfc11880e1135203644dc876705ca1cd24dcc0f313720ada19fc2311352034c06c80e108b22a0c07982b9129e101c0ec8a1b067d26a607082311352151418a8a8f8fbe0bf439a49a98a7a08c64d482310eca2a2e17587d4846326a4545853f04621cca4d4c9a901c21f3422c80f30812010c15c82b7129e0e5c0ec83410112280c08781770faa2a3618186d69353116407087cd01e61024021894f05720adc1cb800f000e07641a08089140614fc4d44a8b81c22a263e6831581e60434085809d1081038616180e10e4e1dec18a80d314d714f432c431581c20b0c393877b062a14f44c44a698a821dfa18ac0e105861c9c18a81b108b21b3c3be80f303c5)) (q (ReplayFast.packedGroup 6 0x2223f7c3bb00851f4619682dc8f5f0fbc13785168b7b01f434b883a8ac3158407187eb0c761ce412785bd0fc61fdc4cd86dd0d7a1ebc3e8853d13921fb41bb84b31246193441c89d70dfe20843c0c17905a21d5602d81108ac315843e841ff80b60b440ff468182661a02312c36906c60a1442245a38c761ce4178830706121dac38d86dd018a033c46a45618c761ce42b0876b0d7a034c17786dc8ac31af42b0871b0c761ce406983050db915862b086dd1316168a2b0c0dd019a2352071c0e30f5d0cbe03e869710c6109420f8645120a01ac49c40e38c761ce4071832f0dfe065c46087810c4a16443f68481049e155432b85ed05e21dac326865f06121b74183871b1072163c3f785570d2e158415080bb0eaa12a426384d30ad6241420a81210d0205023aac63b0e72038c19788c10f0218942c887ed06121b74183871b05e21dac03e844d0d2e205c48e89928ac301f431d87390dfe065c22686970a6e0a5c22887550952158442a891d8376009c48e4817908a251440b46258c761ce4312876b0c120bc43f646258c4a1eba343c99f02f622444228686933f0d8c4d483688c4b1af44608781133e1a5c4d0871b134618924d5c845102d26a61488844934718ec1838738934305e440988451331267e36e899b8c4a262e31d83090e710cbe46087810d2e0a34197898b0ed6261c35e498b91821e04197828d0c761ce417786dd12161af24c3c2d112ed189630487ec87d3218c0a0432f91821e042c887ed0c761ce4286869705e20c24183876b0dba1c6c03e832f0c8a18940d5806b09a6131c1ec890511221f4420f83e8865f18ec39c83070e360c2436e82f10ed61e0434b811d134a1a041978331130e002a41dc06500d6211441d4987819a1f42460c3530c761ce441086098a7a1f422adc55b082e15aa25dc4bb12490c9e19386089137009c053481d8ac62072343c27d06c119861b48363066e0d2a31dc5450fa116e616481cf0b720d22276c1c109da08021f4c06b113505460a882aa808f1a040a140178ef6170c00b8a510efd005e3568785049e12042aa865713120c1c38685cb0d0e011c5118017068a28620f1c4a913ad011e03e81e30902093c14f81e9130e1dec00b8425083e18ec2d786610de201ac1698111008e009c46083e8930f01f40a3814100d604743304985849e100c21b801691a7104c469497981da10224bbc36906c205f4422496b82fa0da249ac96b0b8e24d24b5c73d05ee1b220dbc1b7030a0e522e8c1cd06f218342e849678ac6261240fc879103e16140b082de8c4b0864418844284c309bc13086248ab31564257856a84ab0b7412a858292cb0fcc293496380fa1a924a7ca3908d31a9c35b835308d125161978a18927b2114516493984161ac411b46819122081c34044ef88fa13ba435c47310d5248e23e85548a1f143c455462b849e15522f8c47f0c56206c2f885548f7709943dd400d839e003248fc313130d20a6248882891eb18b400b43e9832e07c20cec41f143d06460ce819085830b041f4480791ea0b720a2c5ef100d02660a280990281205e40b808892372704228481f811221e44f8450586860ad2252c58b1289095625282550a091eee23f819503d5080e3dd82028d23104c40f400389a6000a101c7930d2218920c1c2030305244e4b385570f8923fe0a2814100ca216247bca0700de1272001c00300d606cc53b48f380fa1c2246ac07d0c89215e167849710ad233e39c83930e6904ee2a4857106a604ea42bc05b10ad231e25182e2913703740a3402d805a0ffa447c0d711fd220601983728ce7033406e867290c7109431dc41f0939174e2e9863a8f2f1f7c07986c08ebf1d7c2b1896a88a70dac1b8879708fa114a42ec2c111a120ee4d286448c13199c2f784e903860aa22dac609007901fe1d9807e878719b41e14475896620ea116c301045911c62a98474844f123c2da40e7849e039a03fc07f044d04e6238813890b70b1451e422d860608b23e5c3711315122603e87ca82e3000c0b8447588ea1222006c00d150d211e2c788c6906b0b1c431482f82fa268234ac24f0d291a3e127868e9033093c47c475b81a21d6a30dc35314650f0616683c087a31344510402d87a200b2281c2510a0516e602a81f8845b0d4c1758a33045a0ac436645798b7215e430d40db8022002447940cb8dc2032c06d41cb8302072a3fcc36b06e2113a14aca2f0f71045e103829481eb03d408b80b88f0f0154088475b818a29b230dc61b035206840d786108c371b940d981a50c3516e62bc89230546034406a82b7056a0b7c16e80ef03120edc094457981d60ada06dc6e101b619da1eac92907aa247c12a880c848b091422e456190aa0a242dc413b802e1ada01fc561086615e200bc017007e04ec2a2873e8277005c09d86328d0b120450e45478a7a1f5a0a5c05b06fa00d209dc53d007f1f5c00bc14b0a8a00fc09d87430296005c393875b11361df42a383210eba1ddc387865900b61a140d5838112ed151e3be87850aae1ddc2a080e70efe192c2aa846f08e6151c3c0413b829615143ad8a8f02961d6c00b87870e7a0c0c36480d31356216c09d807d0cb601440d5806b006a0e04396478782961d6c3c380168f6b15043d6478785fa1964387898901a601f409d867700a206ac035803507021eca3adc53d0297) (q (ReplayFast.packedGroup 6 0x1f141edc4b308fa0f6c327462b8d6a0eb41d583a900f601e403b82030c560f74327c5450e5d18ae24588ff0fc60e4c3358259074603c450143e19236244c495889e87b70f841ed864f0c5524f61c9840292731fac35a43c7874a0e8c1e38008864f15441934579858615e2080c2d1020118ee168863a90c70b1c4314905892e24120abc15902ad235616888d4844705f411149358aa2259a40ec5511039168e16385a280830b14020422d8aca08b244cc0811131247616b8934810f021c4f98858914f13cc453491b8a7a1eda48bc591051a2272327c64f0a2123fe1c9846a87bb0f7422388ff0f7d0f7612788ff0f7e11cc1ee85098c621422482c28d0ca123fe2a087b687bb0f741f0845a91eb27e43e94833899620ca3f7c5410d7514ce16685328d631ac4119468b850209cc04441018c5a074c080883e8c771fbc31d43e9823a0fa204cc0990d16050212ac34304a923ce16480eb10d9237624b89e891b3082c264823891ab05f43c348d182fa1e6a465c17d0dfd0ade161882f108a0ada463c48f00b620621d3c3cd07920e9a328c2d10ca12306358866504420464023486390c605d60ba879491630b3435b48a9872625e2452c4f3094d00a6440802881c303841cb88c891230cbc16f48638fa20d8419a862c8fdf218c02a88448fa30b1c1b18369052221121acc2d106b20aec1a5476189ca093c4b3866192561d8232ec2c910c5136616e8207011105c60b883d781de022211fc1d50111023e178865d0ed9012e0e28297049e0ab448b814f11560d3c11f808f00950abe312888902ea1992111c28b11f504ce099876d0a7a1e0c11187f1055e15142a0873b09b613641d983d307ae0f3c02180150cc2011c1474661816a0ffa021c00f041201f4021465d86120c1c36f807d0e39128e41a87dc855f14f43f88545118e128c1dd873b055e0054021807d060e1c72157c73b023a0a3e18486de84471e0c1578223077600141478043084e0374030428f89521f443ab87f1051e1fcc2ab80050fde018420a856b0cba17bc2a2873b145a224418886950d7e039452a406180c22242111c53d04450abe29e82ae8b7b066c0f242af8946088e35f82af07a616f2099c7830eda0ccc3e981330b1a1ff411182de8083010433045a38082168a159c0410565158602085608d030104340462580821892343c0410d0d228602089aa903f010440f489d8082261a023c041008d226602088f49127010449c4891808224f2446c041144522060208880911301044bb487f808223fa41dc041107521d602088748c5b0104316487b808228aa40cc041103102160208084869701041a548798082232a423c041108d0556020815481f3010407c486780822272430c0411125216602088908dff010437f485580822222332c0410cc90dce0208372876f01041db4849808221221dcc04107711ac602086b0876301041d847a380821e8a422c04110f5210e0208842900f010443c479b8082219a043c041010d09de02082768f2b010443043f780820fda345c04110b112860208854865f0104422408980820222111c4a30666088c4d28a2f02321f0c1e984a1002a01f419744a1808203740308089040e0cba111c4a306661284345800504451a2e02080150d1600441e983cf0f291286104832e8447088c147c0d70d7d088e003869109460ccc2a0880709b2088c3cd83d307fd04ce3c183330b0a01043c18333051e1f4c41b84a1082605843e183d3079e1e541ff869101be04cc069836306ca0d2c16a432f8a82136a147c7830d7e01041638505145a1bc41478251065d0e161c28a5690fb1d0447986ca88b31d0c36580670ead06de132851281f703ec20440e3836e038a12ac45904a921be45280e290bb2174071486391a2038a42dc45914e9068e0d180e290a7279c071483b9142038a419ca1101c520864e680e2844f089c071481990b6038a408c9f701c50e561ca80e288f3116423c47fb9066038a3fbc9bd01c5102e20580e28fdb21bc07146478c8e038a3f5c89901c517162e280e28fc72374071476b932a038a39cc9d501c51c6e4e980e28dff223407146dd9022038a35ec87f01c51a5e45480e28d2722c4071466b90a6038a0eac1d501c5119623280e283a3074407141dd83ba038a1c9c39301c513e627c80e28a03140407144fd89fa038a279c4f301c513fe27f80e283af075c071446388c6038a246c48d01c5123e24780e28937116424d4487890e038a245c48b01c50ef622c83bc83cf11640f3446d88da038a235c46b01c5119e23380e28c8b11643fb44f789ee038a1ccc4590731142e22c850a8933116424c439788b20e5a31dc7fb01c5121624280e2808301043494609816a234a1f2c2c707c9174e2e983908b7b035c33545a380b603cc47e883f0c590ace163835f04be1994077810711b20aca2b0c7a310fa18b2197c62d0f450abe2a084d881c71af42b0863b0e721a5c30487ed10420c2417883070b461b743b5871b02f201f42de813f03b2104408e86650c8a0cbc1e98905041608cc0d586bd0c761ce430488210fda168c2b083090dba05e4178876b060e1c6c2de813f0822076403e811d0c8a0cbc1e9890509921f8c25480e30fd6105437f8479055e206423a864d0cc6205e41c891a865f1a5c33285bd0ac20cbc11b823b0856081c01383c9014e) (ReplayFast.packedGroup 6 0x8ea012c07d004a0ed41dd820b093a187c03588930d62132426584c7031a06ac3f487f50fe61c14023841508e9011e03e8025076a0eec24e861f041601ac3588893005e0182012c2551182099c34080250e56048402380651121009603e806f0286047408c861f005e1d1c012823b040e0f2c053808884cf095424481790d8509563eb8425083e1caa125c24f11bd08e614b834f0bfa0ab207cc845120e03e2115c5450fad08a647e80f31132210207ac0c701d60ada052c0eb018a29e407a8088810f12a43e987d7089a021c3ea81e900f21ccc3a782290eca26cc17782ed13e61b5c38a88591332211c284879b05aa0294409849a845315bc03c8733103e08a43bd83330a12160a114c2f905f61c5436b8289085210840328689046d021e3e980790e661f5c2b28087138d07d625a85a4809309bc02481f08347204407581a2837301e44d6873282c30cbc16e40838ed61f3203cc54300f21c54412808306021dea041c6b7104a020c03c8715059a0c2c17a86d70d0e1d92051c1950c9d026e44185f51299020e3e787d301361d94051874f03721be40b087d70472020c198834b113a1ada041c2cb06c20d8c041834a82c31f4c3a781b90df211f403c8715096e07d43bd883706660b2c2c2836102c20d2a0fac7d30e9e01e438a8267143a194c2dd81f51276144a0fac80705fe14aa0dcc0790e2a1a3409c8157933a09940ca847d096e28742f886570c9a19042e588390a2e144c0f88241132211541f6801d07220de43068638827309940ca847d096e227c2f8864b0cae1934320866d064e172c41c851703e2255422a83ed07de007429883790bb616c2051c09b0eca01e409c832d057e27d41b1815701460d2c149824b056904e604d87650fa61f3c23e80790e2a12dc3bd88f502721be42f886410a26137c50086b482731dec04d87650d6a0d0c12a885c813701e438a809b05ce1dea04dc6b70fa60b5c3e780790e2a12dc16681b90ae208a436b817901a20f041b48363031a097c126813901360d44149883d03ea041a04dc2cd02f20d8c1b483c101a2219c04d86fe845301e4179871483731adc16b80790e2a1f5c0dc82f30dad06e6166817901a20f0443c8363067a1e6c1a5809b813606e43e3407980f220920b3c07b0d6d01e60b3876505d61dec03c82290a86095a114c1670eca1adc166862b132d01e60b387650a7e1f542c080790fa60a1c11585970a7e1f540b3859b0ec901e60b387650a7e1f542ae80790c9a197c17b86d70ad610541148597045722c41b442298d6e0f04115822880f318dc29f87d502ce1d9450e874f00f2166a114c0d1118505660ac82288c6f11f42a187ce8c530bac3b2458185d61dea03cc2bf00f113661c9890282cf059c3bd86b7059a0aba0b3c6b502ce161440383330ef61364295c6610dad13660b385850e960ccc181877a843f15244764167904a059c3bd821f09b20b8c10386b7111a2a3226cc21f02ce1dec26c82e305be08244038a8d12da244226cc6b50ef508e609d877a82cf087c16f81670cca22c444486b6843f104c0b0843b043e136411c88070c6d13660b0852b043e08e440384d8843f160410f4475896611d2295c1a5036619d408e86d703521be40c685430f9e1edc3bd853f0b1e1f5420d87d304ae11d623a86630ad614ac29889230c5217ca3dbc1a5036619d408e87a7951a1d2e29f87d4843f0b7c20982dd041619f40b08207011201a4496857f104a1d2c3bd8637043e1e9c546463785be104c16e820b0cfa0584103808900d224b43db81290cea02744b687a7079a18da3dbc2df02c220943a5877b023a2a323d3c09d134a0f4c33a81b304751d2e33287fd121a081c31686b68473160c209882500860ccc16d877b151a027408e80650cea06cc11c853f123114b6267852c8cc31984090811d0d6e03443a5871500fa027403286750366013401a853f079a10aa3a5c30110491986330871506021f54397c2f90deb14fc399466186a6198437a8733138e1adc03e8a59142e21fc21084290cf91bd6330807d12da1adc09d87d7100e01940bb813e8d6b04ec3eb466186a61d944d982eb104a1cca327c4c103c910b6524842d041e2282284c7cf08f6152c26f850908e118ae0bc859b85ee1b5a1e7c297049e208c1a740878faa274418480870dad08a6129808882ab01541a4409d80fa25b404c862b11ee19d40d9859b00d604643278155047608cc1e78207045202740444155908628640aa464f8cfa1a244908843046518ae03e8141028e047452e461d8aae185e33089488133048404c45ff86f2182c1d440778e721f32025c077009512ae03b84aa84c301dc13045e580ee20122f1c0770f9505be03b816e8b6701dc2f245b180ee27b22bdc0770af5168603b85a0865701dc19545a580ee252a1f0c07712e10ebe03b83ae87bb01dc2f143db80ee18721d6c0770b490eae03b85b0875301dc30b420380ee16ca03dc8630fa101e6430885480ef1edc1d683ab075201ec03c807707b6152c2a682030e9624e43d343db8a821efc48d87c507ba0f6c3e043dd8c560eb41d583a900f601e403b87a704061ad41c083e10dea125c2a2872f07ba23fc45481d10bfd0f861d6807700f601e41d483ab04061e9c2a087bf0902193c1ee848b0fc60f8427b87c88c57244c3e0862b0f4d244e2a087bf1236))))) (q (q (q (ReplayFast.packedGroup 6 0x2541f683ad065215ea0bfc4ad097a13744d883a881d302ec03c87330d1a1e3c09686b7018205e403d88bd015603a43a786950cfa0c44107836505222282014c007005101ce0cd845480471c540bf807300461c320bfc6c70a8a14f438383090e3d008e01186a482e3140c16e411583aa1942084c50d1062125c2904073919a0d4c387807282030c5c12340a589be260204fc5ef052e092c347814f0756080c2ee80010322060a039c17f0e29008e05287090a9a034c04f82d1059a1b943838023082a0ffc388837706fe1c640c984810aaa193441c84550ad20402011c09f059a1c1c16886e501a605e405287090a9a008c1ff871106ee0dec1bf83810e32064c43581150212015c039411581ca120438880a50e1215342aa864b0bde092c0df81410a7a21c438f88ff08ea122c38e4023813e0b3438382d10dca034c0bc80a50e12109c20f8425022a008c08480e50e2e03c4388810307261c4439c80a512a2208435e8503090e136c36e4103838a273c405824a80471c5c04f8425083e0454213871f059a1c1c069817902e2040c178870b149a04fc011861082e3109c38f827b05e21c2a081c09f0206109420f8115030e061402684070c2205c42be418791a6101a0c2c119041e022204fc09f02f2034c1ff871107020dec4ff807380e6051a04fc7170a7a05e4069810b01e2039408880a50e12107c212811502fe061432585ef0d2a092c46b8311037e0d7c1a58795013e1b942c98293038a14042008820830b0294384854d0aaa11bc388805b14061b944e784ff0fc505fe2a2870682e308443fe401f889e263422383908033006400f81ec82ab144c0b885108197280c47e40a5819605543838715057e029435241558e2a040406582f10e16055438b4171812a16ca0aac8350d49040629e871e8197032c38a853d0e1d03e60ee848b11fd038624781d081971c5435287070586029606c83150e2d01d614188dc801b003403a80f3005e0b2415c81d701c21dea03ac2c901e6214403a82d705ca0ba417582e701962a1443480a514fe196a065c53f0e3e032c160407581e60b2403a8545027608ac436853f045a1dba03ac2c901e6214403a872510d227ac0528a7f0d0501d616480f30572075c070807501c70bec3994075859203cc45f8341141e022402a886d10a201d412780e280eb1b243ad8a78801b00bc3be800d05f20c0439a853f0fbd003603a82c9005e1df407c876710da03bc00688f30c920d241a181e90e2e15e449087a500c606ac541823b124e28bc43a83d3126503e617282e905ce1cd436c82b10e2d003603a802f0efa0b240e78505001a1d9c1738716801b01d416484d702aa0d245028937001a1922075c2c902e101d603a873501d61b643f0802f0efa04ec06982f905fa0b9438b87df0ece109c43a4075805e1df403a87e081d700bc3be87e101d601d439a40eb805e0bec3be40e39132043a052c2c91166074c05240758a8a04ea020c27314f900ce02889fc805f03e4164803309e218b40808075005e19d4075810e805f00cc2788041005e095203ac0e301c201d43d5410180820b240c288650696026e19b82ba80eb038c0708399020213c431682c911462764424834b10c900ce0718041059211bc0f981af0b46125c24a83990066099c4ed8075073e0fac0bf864900820634071819f030e0c4419681a101361f641e284b70e2d026e44587e90fca026c3b441a18c4e199c0d04187859218620bfc2c912e901d616489db092a01040f981f708de0ddc440839b06f605fc0c3819f0b46038c020818d054a07a403a817d0c5a211411e825d09be1f642a58447109a189c318845b08ba16d40e4407585921d540698075044621141af4267835e168c3e64033873200cc01787cd111e23541cf83c907f1040607580c9020106be071839711921eaa080c2c9107e18b40834041835e01041338100835f06bc0e982550c5a073c16480f9021e03ac079864901ae1f3207cc2c900b6015407c87aa84ab18b416488d507ae042a0d7c2c906b222cc0fc805b0f55068e02a89e083431f743f0894d0ecd03d63ea80d70ced038e16481d71076038c07a81f881c7038c07ac0550dfd038e41d863b03ae0b2437f808101c6217407a81a1035e22cc19c839481c71bfc0be8081103211bc0d1818d107618ec12a81d70592197445982b906220ce43ed844d000e067c07184df0a0e0ed43e6853d0222034c03a88fb07d60f2c25a87970966144431e863f0cce20e422885310aee278a25ac7370fce12261788768889b075c16488b30cba0ce415c80eb0dfe05f4040883b0c760e540178110872b0ee42838394879720ec31d88c70f610f163d885a30fb90e1e17e838587461fc208bc38700d600d40ce88d9001213541c285d91172028408b43a38a7a1f4a02cc0590fb9002e06289a5100e0d141a38177001501662378645078a24fc0e883930cd6100c0b287d311fe1f8c12c808900b20e8c1c0801501da1afa0e8c1d111fd0d4647f840b037e0d3e072824a8663035c029810885ff1a9c17886c0858b235419742b78dbe1c74460876c855b0b4415642b58d561a844b18672802f005c36742ad851a0d7a14dc5450df10a26166852e84cf09e43164255858a075c50940258aca0bc418487210ee2009437140618b3e178c0c7829b038216da023c28500c6) (ReplayFast.packedGroup 6 0x1d401143d587aa008a04ec09d0045100610c89fa8017002c0114047808e008a08bc11700450fe64198022855f0abc01143e98a66008a021c04300450f8e345802287b30fa401143d78fda008a1e8c56100450f2e3fb8022878b189401142b38566008a1e0c89300450ede4a28022874f175c011439f87b2008a1ccc4a500450e5643f80228723285c01142b18562008a1c5c4430045000e0018022870f215c0114385893a008a1c0c813004501f603e802286ff10fc011437b87a2008a1bac67900450d662708022869724b4011407f80fe008a10ac2190429013e0278022869323a40114217842e008a1a0c9a700450c963448022862f16bc01143158f32008a189c79f00450ba6332802285cf1c4c01142d98f1a008a16bc92900450b063d18022857f248401142bd91d6008a15dc8b500450ae6250802280cb0194011406380c6008a117c22f00450886110802284eb09d4011420b8416008a154c4c9004501ae035802284130824011427f84fe008a109c21904250a4e4068022846f08dc011406f80de008a034c069004508d611a8022847708ec011428f898e008a144c4d300450a1e2688022835706ac011419f833e008a0d2c1a5004506ce0d98022836b06d401142818502008a141c283004506a60d48022850b0a14011427b8842026213bc32d10b5081e1c282470e76081c14742738716008a133c53f0fe1091e2a287d2840f1afc12382cf05a2081a123c24701a61f4a123c7d3048e151439d4247870e1e0c0bc87550f61081e3c183870e75069e103802280330a5c127864b0bde22b432b85cb0bda071400c88da80cf1d243a786a900ce1ba4514875906121b2c0d3880e80cf1d3c4ac82470e9e273c520864d1072159444b83090eae1b2c033880e848f1d3c3a887490d520e4c0e986e9048e223c2a088a30a7a10543a9848b0eb2065c23a8756848f1aa43a8874f0e9222a4334853d0eb20c1c178830910f908ce119802283a722a41c9805b091e03844518848838f003437d80570de5069e069878081270fbc28a80930889064e27280f6811f157c4bf40258aca00943194015811e00520b7c47b0a9a15540b781a7048e099c23d864b053217bc457831101ee137c0e981c7032509a62a286c8838f071432582990bde22bc18886570b96071c13482730faa0bc43994273838a192c14c8541023e111c3f3827185e21cda134c73505e21f7a133c2470c9617bc48f825d94ca005a123c64b05de09742f7891f14ca091c0d3425d85ee209439e41a7838a192c2f783e7034e09562a387f4834f0a6432585ef115e069c0b7847b038a0c441f386570b960bdc17886e3038e1cfa0b7c64b08f6071414c86b90d6e047c22387ee811b05bc046809303dd091e14c864b0bde22bc18880f709be074e2c68582834f0c4c43b40b3821e02cc088404b80f21cca00cc1970032012a07bc54d08f607140e9863108c20e3c0d3881501ca10240e9863108e203da0e9c47b03a5069e23d854d034d071e1e08289031a25a20c2c39308d61f8c0df84df055105fe22384e50aa2192c32986310cce16ec4db81c7030a00f40bf86130c0a179c25585110a260fbc1384245929e1ab211ec265135d08b625b8924845321141b042118a92185a107c4cd0045080e2a5859c835b12540d681fe83ef1204237893111fe1f620f9c2cd06be251431641f1802600240088374823f154c4e540a1835a008a040c527023e0f8c3178081014207b643281e683bb0ec41db842a83b70f341d38463073d075e180872680af03cc1638a2712fa08a402b884483a7192c50e41d1883212e20e5c855004507261438022835f09dc33c401f803e144a0d0c34505b906060c08193923a06462a286d68303060437186a10b1a0b4429f86c905da008c13f88e911a20da20c0c1910d960c842b182990a9a07a429f86c90ec21b4c32585ef0bee199c400868f103a0c944af893505da10cc27180ad05b206042e681ca832300bc3504187805e296a0c2c4331361060e15e870282cf296c360413794721a9a074c24904890216376800d0e85007629e801c80ef09a444a407388fa01ca00ec77b004600743e980770fa6164429d87cf00f21ccc2de808501d21be2042c7d30b2214ec3e7847300f21ccc12785550b2214ec3e780790e66066c32b85cb05da1d9410d813703b501de3d48591010a12a4506856f084201dc33e40858b2202140b3874e826f164444381bd0eea0cb43ca852d06ca04dc2b740858b2214ec01180850bf603a6146890b0d6d02162c880790e66093c2aa85910a761f3c03c87330336192c32b864d0bde17b441c82ed109e115422887650042112c074401d8ef6008c0c180790e66061400e82ed0eca021416886b6814b02941b2401d804614ec3e786f9003a1f5c23f8265096e17c40ab86410e9e144c26f884a803b1f3c01180790e661a3423f8265096e227c09c86570c9a194c2e588390b761eec471896f13ae144c00e8516830b01e4399853b020a1f3a0c1c77b0b1a1f5c2a4853b0f9e248c32688390306282c37a41838b1a1f5c2a489230ca616ec32688390cae172c23e84b70f521a340c186f904ca065409c87bb12de144c28b81f108aa007627483ed003a17420c1c6f50b1a1f5c2a489230c9a20e423e84b700e60ddc3e682270d6d05fe272803d0c2618140bf88830a26)) (q (ReplayFast.packedGroup 6 0xed41dd83850cee082c42f8391023201ac1cf8a4b035e1fc413682bf0622254c1278089057206b40da802705a61f9c4048169022101060da8116801b158c2a48241064615da005c0390076092c33f40038006002c21787d4801714ec001c00b0fa6000c09d802505f2012c180858b0fa9002e00183530a1a0be402585990e5e000e3e78353001a000c3e98041008e002c4e385990095002e37c826d0d6e04ec012804f001601f433a8a5904f601ac03a888d00da19f402883f90b4e194c4e74075834e0682028c3250cfa1bc41fc82bb04d61d3a027c76505ca1bd2020c34d0a7e038a001c13b004a000c02382fb0096162c1a640038d6e04ec01283530082013c1e5800b00fa000c33a89c714c20e62027c13b004a0d4c3b281b90b162a2a020c00d0df21f3c35b813b004a0104025858b0faa18a4001c04b0b161ccc068800b00fa027433a8807068e013403581b30702000c1c44041939e193441c850d02760094172894105fa1d943ea800b00fa162c1cc8675010e2984014c343057d00363e786b7029611cc22381f700521f4c141800d0e9e2874326883900820b3c39982e50eca073403e867514b201440d5806b071626d401a40418fa607dc027819f0081013e3e986750356010603a87a880531f3c35b814b03ee04ec01283530a1a00a43a7804f00820734399804b0a7e1662027c2c9033e073c2dc8a0507c50106164867514b201440d5806b008200d4075888d0502013c368839b093100a60fb844708e616b4326883900520b3c39982e505f61d94023807d0cea296402881ab00d6076401a89b5083d00a615281f705621ccc17282fb0eca011c03e867514b201440d5806b04ea076401a81e707c600a20fbc1f70e660b3c0d480c70545052e35b814b0f5107de09d802505ca0bec0fb87648297052c39982b185621e9a0a5c13b004a0b9417d8765008e0f5c52c800b0cea01ac0d5827503b2052c446839f027e0484192414d835600d2056c14d0159043e0b2810e813b01f404e89a5122a0b7c33a842b0232000a217c2fd085d10f621e821e885f150c39944218416129a20fc3e30715098e1ee8263131e0f842bb43d9837608cc4dd823a864328bc02342538a3614641ce41f78016011a0c2c147008d041e1668252812f025c08340f987e628fa041c1f70a8207dc472818503ee120c23d846f004a155c0f487330f521f4c04180f90e9e1f341c986930b8a140c188832105ba1d9207cc0f90f99020e0f480830e9e1adc18dc7eb0f9906162a181f681070a940414171830a23fc188817083ef12040f481f706360f062a287ce83ef12043ec802509020f043f385570f5a152423d846f07261aec0fb83d90fd606fc204866f0ea603942d488de87b3191c01243c1890206721d3c421008d0aa620f8046833b14f43e740db8e5a0c1c06d40e7825a10ba06dc72d01b61acc396830905e2011c3b1817900fa29643d483d90c1e1a7c03581d9033a002410583c1073e06bc154893e81b71acc06d86f305a20c1c17887630612011c0bc83a700fa0cbc52c878681b70c1c22587490d66227c32585570f52036c18880e70f55036e1788763089a1ffc05d8309008e05e403e83d90c1e0afc517869f01b511360cb87b48897112c178876288971acc41a87aa889311242588450837306e43bd441185a209e41af44078eb203dc38143c785a604421cfc3e3035608ca18ec1d70e790c560d381ae85b7093c4b942a7802e1bb2144c0670e4509d60d5839e81bf037c0234269865e0b820aac05b092e1ce41c980e1130a0f1a07ec055016603f20a9c27f06d103a6074815302a909561bb822b882a106c1ff80d381a6011a0e6c2fb008d007617c801c83230e0c113401d860a0074023402584aa08ac012873e830312dc0ca86570c9a172c41c87bb048226444b785d30399049e1778606824b0d4c16888270dcd011e36b82690322049409386990d8a1b6c02386df08fa1b4c32688390dae12cc23a85f30ace14dc0344127808e1b7c09381810d9a1a841688a090dc20c1c1578275062618b42c981a70ff909d61998592808f1b5c0c885650a8a1b2402386a083232824370412783221b2453586d6824b150436b401f8ca616ec3268839003d008e13f802281c3123c02d80e111522122023c0470cb1048e07b850f111502d616381cb0c5a0cd413a836080d317ac41c865f0542275c153856a808f048c02382df0b8d011e18485c7060e01a40928411024e048c1a580b50c861b5c06b83b707fe0224440804682470c241a9850d0b8e0c1c22582c108b21b4c3258311066600942ab80e70db102d61848307041e1b6c25483530a1a171c22582c108b21b4c32688390cae17b415686c50902236c4eb80bb13be1b5a034c307061202d4034828f05120c7205ac3090d2204a40ae80b480d30c242e383070896072405b8069046e0b6c1b2858f0afa02d620386d880d302dc05a830906a614342e3830708960b0422c812306220cbc41780690d8a0c7411883ca8247171c0918307062a01a41db80888897171c1838443876e18b221fc8cb05810fee1a9829708b1094e129888905220cba129c36302ea22220fec3fb075107b60f681fc849b081c38042198966270a0d6c253049a08ca011c1ad004507ce0f98022835f06bc01140338066008a00ec21900390106020802280eb) (q (ReplayFast.packedGroup 6 0x69c16b403582861dfc138803506421f3c0ce81f7027e033406e82750c4104fe3e7877f04a2084c154813e8427072450a820b051e010c11b821300ca09a201ac77f04e2050c35d877f078a0f9416887530dfa00d419087d90f9e1dfc1e0873706220c5411882a903ea1eb2190c77f04e206743f383c10e6e12243e7877f02d60d2c19183208287050c3b443218efe1f3c128816b06960c9415482bf142909c60bc86ba849705ec0b98221822a022201ac7cf0efe05e41258365055208f41748a15023200d2104c39309b2240421541dd80ca06140238121023a10ac16b80630641050e0ce87e7078209c2067c17906be0ba408c82e1041208840238143019e03140ee432184120772125c34b02f20c84125433386c606bc174432584960c8e06680dd0c410c5618a832e86431e440678620849705040c2811d04950c5603282b7030a048408e80dd0086188217dc16b06410b960b581ce857b00241b242bb8f2a25aa077c0ef144d096e07182cd02f20d8c1b481af0f29094e26f80f70275094611e806f0309092e035862082e3122c0b842299122046404441cb839605cc0bd82e9045108ee0bd8088841b0a2c00441b38366083208ac1b70229084e090811d142a1884105806b046d083608c82de80e30194044402b846e08d4015807083cf0fcc29241e182d2073a0c8c00902c5060606882a280c7018c1e983c9113608ea041c9230be20604320808283130a44071836682c704ec07181ce822b069c16e410d8322038207cc11d05bd03d608a862c80ff01fc13c862d0eaa1eca03fc7d50a8a034c39e807f060a09fa03fc7d506be1b0406480f502fa18b4106816080bb093c2aa86570bda192c2f787b3005e1d6442780bb05a2016c088810d02f20394177830504961dbc0df82af120a07da016c02d0309000e001802900a7009c39e40038a8a000a027c48d0e35004612d81e703da0154004c1af035a0222003ca63000e0e4c529400780120ecc29e8a630b2214ec245853f08d6119c27c825114b6014c16881e1000e0e3412980f90ade0224207804f0a3a00440b1840b0f99014e531848b08ce13e452d862d00120ecc2c8853b0a7a0da428e804f873a24bc1d2401186c20d9431682d48013298c2458591009e0024002805310de00441f884cf11e203e42b782bd09f20f341d0805d00f60784235404f94c61644245807f009e1c6c00983f1099e0aec294853f03920c14467404f89160624232804f11e2004a03fca630916119c531848b0b2213cc00984cf120215ba029c53d14c60e4c3e640098a7a298c24582e504261c6c0048a6307e2122c2c884cf0ade147c29e86b700a601fa128c59100f6296a109c48b0b220bec1f983f1001213cc262804f085a1484128821303910bee2458591114e0024267837d0a3e11941ce42e58a7a19d20fac66b03ea24f2171c2d102f20da2164c04704761b5409542bd891a22ea15dc22d0add0ae62458964856f01940a142b188620394205429580ca061212ec27b0f0a0c2412e427b8a7a010213ac20900860484171426d881207d60b281f484d704741c8413f82420502096c14b039d01c60968070825304b40944047827e011a0a1c143008d05060a0804682e705cc023406580ca011a035c06b008d033e067804681bb0374023417b82f6011a0bbc177008d05e60bc80468483109c02340c5818a011a066c0cd008d0346068804680df01bc023423d884a011a116c429008d04860908046827b04f4023411b8236011a08cc119008d04d609a8046823b047402341f78ae2164a0fac5710875079e2b8850a83b715c428340258b1200920ecc5850049073e2c18024839b161c01241b989fa00920dbc345004906ce1a38024835f0cf401241ad867600920d5c4370049068621c8024833f1404012416b866600920b4c3390049052e27d8024828f13d4012413b89ee009208bc57f004903ae1a1802481c7163c01240a78b1a0092034c19700d102761da83d48137120c0db409986d617fa043c47f0459020e23f823c80ff0f240ed4073896e01ca03ec1c9056d01d62ab857680db152c4354051858e026a027c4c511490106001877a806b082c1704027804e00a629e8002804f0bec02382fd05f20d4c4c4807d10be254c01380290eb200d4020805100da013c1ca406d80fa047408c8677011201ac0d3839e80a301f44a9806500aa0af40bb8281027e029c09083c90f7100d603e895306220c644398295004a0464037807505ba0d044468089028e013401a4041853e292c17e80410fe209b4013835313120bec023885f05f201f44a9824f00a202643dc806f028e05a41aa8601103623e2028c2fd05f6009c2f44041804e217c1a9898905f6011c17e82f9053e0104027c4230005010603e895301320af41ca87b9023201bc18a8088806b0f2403f83cd006900a6023807d12a617a415e82b8804f0d4c4c482fb008e217c17e82f900fa254c34d87a1049e0a7c1da83bb04160e4415f838502320c4433b806b073e292c0d787f104da009c045804f0eb200a4012808311f2192c32b8653103604ec33386030b7601041aa87e7078600fc0b584e903ea250a027c35305f20bec023898900fa0bf41da83bb070a19dc035820b10be0e4408c839f004e05dc4a9804d054a0a7c1a983c6804f0a7c17d804705f20d4c4c4807d05fa) (ReplayFast.packedGroup 6 0x1f5435b807f0e6600d406c84810052013405380b505b6065c3c7874f01ea001c3e980939246049c3ff86570caa194c0b580bf017a172c31185bb062a18b4098809281eb1d3c07b84df0052029c17782e505ad0366014804d0df20b440538153069205f4004407f80fe1f52052c13b0392067204dc27f05c501fe35b809b03d200a4053804d006a05e405a82db00fe029449186570bda1ccc3a788db0176036407a83a7045a0b3c33e40f58052013406c83a70ada0352049c1cf03b20d9426f843104be0ba404989bf0292168206cc0a70ade0614032822f05790296014810f00ff00a4053804d016a0b6c01a809b00fe1f4c49186570c9a172c41c80a505110356026802902d606bc00482e900ca0b22052c029006a03dc0b7812309be0b944b0407f8052029c02680b502f207a41a9850d050e072422c836504a601fc290409b8d6e00a410686f880ff041424d404d806a026c0268175104a01fa026c07f048e01fc026802901aa1acc014807f014a0c2c12d40d581c604ec0ce879504fa06bc0e6816507ee068435c82cd0216036403c40a580fe099c0268029000e047a04dc07f053601fc51c8029009a01fc08382cb0106036406a80e10f99020e24787550c5a09e407a407f810601fc01a804d0052029415c80a7000e1cec25b85f10c82026c26f81e102ae1c8a052c08300fe029415c40fd805e1a9a052c07f009a00a435386e7024a1ccc07e872c810701fc0268029006a020c39e80a508021c940b581630e7605d624081950be211d432084410975029603f80830e7a0294014415b8e660a0439640a58d4e1b9c0bc812505ea1c940b5841106be0a2c114408380fe00a4053827a80ff0c140528035009a00a403f8481060e093c0ad80830fe1056e183811f8f6604ec0ce8291032101fe03f80a5023d01fe0148179014a0c1c20087030ede0b440b5807f06bd029618280a482231be4017874e814b14f435b8029009a001c02c80a7006a093c0bc820d014a0444041c15701050446014853d009a043e00387d2814b093425b824f1246194c2dd82ed0dd605ac05282e481fb029c02d81d301fa002418a81d90c5a043c044404d809a28e4088412d86c204b41b4414b84821ada096c17b0011044602681110d4e047e18386c08223013452d40a381c605ac096836503b2056c11d404d81460134083c5450f5103be0f3836102ea0d8a051c04d01461cb418387b28147298c026c03501de12dc088804d0536028a077c0a3005200d40a582c30a7e03bc18587f081df038c083811f01de0bcc3a0411f81c6094c08f81108587028c014824d0577038c10dc54500f1079e0d782bb0011052e014825b048d028e0a580a28313038c077414b860a03fc15c411f8952073c082c1af00121e540f340ef81de052c0f040ef858e05a4316818901de0222051c04d006a028c25b81050dce04460ca81e4814700a40bc804d006a028c39d811102d20b1c08f83070fe1047e053836282230e8c08f40a3805201340bc80e3014605a41638110814700a401a82c3023e1b9c051873c823f11cc223819b07f6019c18387030fbe071408f85d50c4e22ac10d8954858700a4071801d04f714f4025411186ce03bc3ca404d806a00a4088804d06162092026c03503d2013412681050052044413d82b986161cf213dc03503d20134126810501fd03f6017817d01f90136014805b05a200bc14680e3092e01341b0411180b60b4401781e902f209ec12682810572034408842b9820a1cca140c0d30ea908360bc82d1014e0d8c10682e284f70a340718497009a0d9a138c26b0e4d013644281ec805300a4532804c805300a4026415584d60c1c0eb413f82aa1dda026c04d027e0be418e826b8a8a010209fc78500820c1c2e1411b82360502026c27b0099014e3be81d30eed013609f804d00a601020bbc5450cf504f63c481d30f25013609f804d027a0104013814d8a8a1a9a09ec02700820c0c0d480d30e5a0bac02d872500e209d411e82a90e620ff41358391077204f40a6413f809a00d402085450f0a1c9c18481770e4e1ab4020813f131105560aa877c827f081c038823d05521de418b813e80e3034c038417780821e1415c87270d5a034c259847d03d209c4491864d1072197c178875d02ee06cc03882510502019420a82a9062e27041ac41b980d61652026c27b009903ae0dc842080e305dc038404d80821514161804d1495037637586f301a605dc51b81b2809b0b0c020804d00a71514029404d808215141618041009a11a401a802701d60c0c06e861a81d7065432781de81bb034c075817701ba0b7c12881210e610136169861b08d20c0c180817701a60c0413a81b300ca011c08e8111009a009c32d42c380821a7415341ef8586036419f417782ee06ca048c09103dd0c560cf81ce80b300d423e805885af181c39242b780ca0adc304818481fb0b4407e422582d605a41128740859f06e40e7422193a21cca0e5c2c70395009626f8024836706cc11041a983520b3c0c042b986121c9a138c54d010909a61848722836f09d408e865a80e306cc08a8071030904b60db812c833b038c15c8190806b0f0439b819d0fce0c2401a421382d60b7201ac3c10e6e06743f383070069050e3c38008806b0f0439b8027006904fe0a3828f094d037607582be819b048408c842b0112)))) (q (q (ReplayFast.packedGroup 6 0x18c01a80150a920c3c32b85ed05da066c03e800707f60a8405d87df0faa02a63d9802983ea00a449e40a780060972031c167006a00542a4830f05da000c00c806308b201f4251876c80fb01ec3b788350fbd01460df805080f7164403d407180fa01c41268245014b001c3604093872607d410a80fa80fb00d4038824d033609140f284a90d8216440a5856e80e301c4126807d02f2001c38182d10fbe1f54069807f8d2e21ea03ec003027e1bb2038c063006a11cc00a819b0306007402e4063800629943c2404d86ca0b7c08c879480530aa42098140802b00a40268015006a01fc031807114720b3406e824707d20b3420d847505ee06341518545018e1d9433a816b069501c600a8a39009a0054014806300fe0bdc2a2811b01561d92031c07100c6005451c8029009a005401a807f059a0fa4068818102f206340d2810b08ea10542a28141016e19d2038c01500520aec1234063809a00540148025804a1a8c35b80df06fd00960d4829a804304d4170401580fe01340148035014e005401086a700e21cec03181e905ee1c940b5834b020e120420d8475033212cc2b282db0aaa193432988390cbe16ec2ad8559004a0862038c06301c60abc17b82d680c7018c0bc841501821ccc03280d3001205041af82e902ba042a031c0630e7612041a98475031a06640c780a90a9a1f6c16d82251189008618482f100421aac08a82850365018e07181c9025900860cb8481049e155432b85ed05e2193432f88390aca018c259847509de256c2ad8451083214dc15080210131018e04980e302f20d4c3b6816b0582033c1af845901a604cc03e801904a203ac0524015814e01fc0f4804d0052005435382d5061205a417886ab04ea06f40d9810f023a0a14032817b0762018c35b82b5030900560538035090201fc2b2804d00520b1c16d85550c9a194c41c865f0b76005420d826905ee156416b816b06960c2400f873b096611d410c855b03320096399807106ee02641ff83bf07da039c288840f004901c606480d70cb5007e0b580e304a6073a00ac03500fe029c2408029058e0b6c2aa864d0cbe20e432585ef009a0d4c0bc80150cf61ca439180710e7612cc4b7855b016a06340cc80a9082a1064060873300d6034c0a08113036e1c942ae8299063e0954326883912de192c2fb844f131a14d42f183dd07520f6c31a85bf0bc2007c061820104c225ec05840a98aaa193432f84b30e5219ec41c856b0432157439983770e4a0c3406982750bf2167c054865b03721cb205ac4810aaa19342598839016a13bc1bb822b0e65030620a818501a61cca038c015005205e402681c901c60d9400480650f161cb200ac03500fe029c2408029058e0b6c2aa864d0cbe20e432b85ed032e005425984ef08ea256c22984510ab6106429b83a90542182c0108378802b00d403f80a7090200a416382db0aaa195c2f6819705e205e4026835307f6116415080bb00320054071876d0fa6094409980eb00e2029615487c2802b00d4053807f090200a416382db0aaa01341a984590032065c32b85ed07f60a84178864b0bde002c0bc864d1072005405287f908aa02d40108415018201f448740a5806a029c0cb84810aaa195c2f682a10176013401481e9095202941b281c90f610296026802902d600240d6835701aa01941dd8292802b05e4052876d02d607641b280f905d200540b283310fa502d632f88168033120400c40a780fe029c06c807f009a00a418486e7016a0bdc03f40dd81c603ba06cc3090d4d029e03f804d0052036405380e301ba1a9c351827f022a0bc4355411582d6092c1af40dd822e0bc40bc811b01ba05e408a411b8df21d940b58312822f05e43738733022b0c4c0698281001209441fa80650445036603f8029009a036435b86a7020a0bc4355824b04a20452087c2df05ba0484087411582d60bec16e810f841628d2082c2f10569036603f804d00520b4409286f905e21bac0bc80d304a201c415486f70416084a053c093025a09fc351407f904a01fa049c12d02f20cca03fc04d005200d403f853d014e03640f4873d0d82024c07181270fe205ac0828759058e041e13b843e820b065c127830f0c9a20e432b85cb024e048c3d987df0cd622a449e80f1035604a416f40938d821cf40498759058e0abc09340938d821cf408281970902093c3d087b3014a024c3f84105854a07a420384df05ca049a06cc07f0a7a036436040f5891e07fa06cc07f0a7a1cf40148703014e013417780b585ae05ac18980ab822a18b2053c07f0a7a1b04026802900fe14f439e824f006a05e406980a70e06120418786570b9602ac3ac8169056502ae03f853d0052013439e8035015602d43d940c18d1e130c34a40b581a6029c381824f061e195c2e5864d1072065c07187f10246120432585ef02f208e40df87df127a0e4c08b846c815700d403f853d0e7a00a402680d3014e1c0c0cb848102f2093c3d0869b03961d6405a80d90fe2248c3ff864b0c9a17bc41c80f506220024347869500ca070405581850182107401081e301a903d6069817904a20b3c1b284230f72046c17440d98052013403f80d3014e05e40e48365001201940c2841d06f6035205ac1cb0eb2120412780b50fe2006449140b582f207241b2800900ca1e2c3d940a782f20b440a1831280ff) (q (ReplayFast.packedGroup 6 0x5e403180830dd5010e00e81c9006a00542aa864d0cbe192c33385ef02f2034c12884150552200c2ac84a9097e010c1898311055600fc05781fc8087007437580430ded01ae0068037006a01ac3ac85450d0a006439e406b801a00d4027874d0d0a05bc3258631128e0e3c2a280d302f2007400a87350e4a017c041404f802a153c1a98035032e0c3c0f2801909661162021c20b008608d41ba806b037500de00e8015006a1adc3a78179006e1a140c9801902de1f4c3998765039202dc16680cf03ba0cba006c035001a013c0038a5b02f20b1c29f802f0a7a1ccc37c87d3049e0c3c32b85cb00a20d7c19a83370f9a032c3d4404f801a013c034806f8d82007403780df05fe0ad2037c01d0a8a1a9c17886ab065a0afc039804880d3007400a81cb02f20b1c01780d3087e15140fb81c906be0cd4422833700ca061402382a9116e04ac42986d5042d013e006801d002a1adc0e58179058e00a60fb81c906be2114032878b0f510036006853d001a001c02c80150a92007435b874f02f21f3401d87330052155437c864b062617bc188868f037e01dc3d4403b8aca2092014c0350e9e1a1432b85ed0c961f3435b88db01761ea40bc801d002a0e4c05a876504ea017c04c400d803a0034012803b0d6e1b0435186a7020a1ae435b80290d650126024825100de0502014c0150052123c0b9817b047e23fa01dc00d0075004e22c80130dd100ee01b80d302f20074012801500d200ec0c187df05a2013a034c03701a605e400e80150dce049439a804f813601fc0fb403b806e00ec37d80630f5500ee00e817901a6094400a8029005a1054154805f05e207c401c824d07961bac02782d103aa21ea01cc015006a11f451d4037803a005437c80330027026c28681f6801b00d4240800d007200dc01d868d0cfe0f3c0bb400d801a1adc360814d002a152401a830f0d521adc24081e9003a0a7c1788013020a0b5435586bf03920f2c024806900e705ec04e406f824228d2034c07306bd012611e82a91469003600a8179001a1f543ef80d3015100360bc803509020d4c00a800d0e9e11643a880d3096600a44018415005900360bc8015001a034c02485450e5a00a439a4049801a00740bc80d304a200d400a868509020a7c00980db00521f744ee83cb01060aa44994013852e00d432680150aae12cc034400d806a005434286570b96192c33385f70bde155c0bc84810a9200740248733009602dc16681f7030214340e48013031a0d7c3b28311001a24d40478800809300d400a86850c9a197c2ab8481053e065c3ff82210176004c3e9825703a2156c0244013803a07241e581dd065e029c0c28141013201bc0908012814f00740ee80cd05bd023e01f80ad011e127c4c140a5838200d42d0859f09561eba018c6e70e6a00c43964051803a00d412f82e900a226fa04ec3b7045102660c2814100d6047433a408f803a00541f3893509da260a043c2d104fe0c4c188832f03461a3a038c27f01e9000600a80350bca0004047895704de0f82024c0350902005444f864d1072195c2e5864b064e199c2f784b30a9213bc4ad845107ba026429b804907560f840a88070810709d40c283ff028201ac08e837280f300d400a85491246194c2dd864b0cce18c423e84b30aae007422384e50c3a03a44ae4073852a0cba019c24d003a1be401580330e660e1c3d440338f520104168801d0392125c02d803310ca19d41848179016500ae126801d0faa010437c802b0d6d017e481826d080500ae0e482d1050e0b9c2c88917013a026c1a4815302fa0564015401d80e6017c00e8079060200d400a83070e4e19ec35382f50e4a04e439188350e6901e604180791471020e03c801d060e1a9a03cc0830a8a020c00e805f0a1a00542b281f700f1020e041801d010e029418386e6810f021c00e40a5802a007406d830b00c5024e0e9873480c70b440314087860e1cca041c155003901de24788fe803b0074039c05f002a143429f81f70435007600e80a5006a017c00a82650a1a01642a484b70be20c3c32086570c9a01dc04385cb10720fb447185ab00e50076053801d01061ecc37981870e91020e00e80a701061b9c07e87228107017c00a8549006a12dc0cd81e50106299c52d87030ff61f7a041c1c700cd0076041872d003a1eca041c0a70106024c29e873c81270054152805f0a1a016401a84b703360794176801d0e061f7c3b7805d0125020e3ea801d0e6500c6416822701c200c404140a780061c9c001801d0f0901c62a883e111d9018e0bc828080bf017c18580b080bf018c2a28063016201c405380b706a617ec35b878f0d1a1be4166817900be2a2422c405f806a065400a85570982152450e82f50c96195c32681e51006199c2e485cb1072105420b8419089225bc0c283af04c6017c2ef81eb043a070c10240a78a8a02dc47382cb0d6e29ec0bc80a70f9902de06880df0d6d02d633385ef103a0ac440040b1904a018a055c2a502e1029e076810a80e309ac031c063061601c4052c0ff0e7901c6182806380c61a9c031807103ae005401a84c10a921ccc06980a5032a120418788030c9a105441c89df08a902960bc86e7024a056a03ec2c5055901c6031873b00061cf4393859104f5018e183807100fa1afc03e824500c6029203ec07d003a1fc203ec0a702f2) (ReplayFast.packedGroup 6 0x1400187cd003607d400b401b80061f3401983bb0036005a016c0030f510086001802c8037009c3f18393004219ac12c80f103b6280c00d8088805b00b43ea403580061cca019c0030d6d00c606982b2801b0034103402d853e036a000c10d000100ae0da800080530284000402380460002013c487000100963b5800080431a4c000401d890a000200dc829000100662488000802b0e0c000401388ae0002007c20f000100362498000800f14ec00040058a860002001c5410003001400e8035000600041b587730f1e001c2a287290d5e00bc3778197024e01b421f4007800600043c7877306e20dac1b680150a9200d43a286af0a8a1ca414b800d0dde001c23985550c9618c43af815f136e245c3ce400d89021a140cb87bc800f000c00780008007001418180028003001400e800d00260104000874f004201043998825000e1d9441a87cc800f0bdc002400180261a3400680150a9200d400d8027000211cc2aa801902fe00aa000c013001a006c01387d5002a1f3434680410a9200d4002801d000e1f4c02c8923004a192c32b864d0caa194c2f786670bda20e431185bb0052065c19388db12b602fc05e812f02621ea41c9802d088a0fb41f7809f038216840008329007d00b600a8431086610d420280a5069d00a600987cd001a1be43d48041003a016c0388393091e103200dc7330a7e010400e873307d20b3402580150f9a001401a87d503ee106c28681c90066120417b88030eca12a41398675018e07cc07680b906b60cbc04b82d880270034009801b03de1c9c29e81b10009006e009800d000a007400d802187a2049a00dc5450e6a008400a85491192015c1cb40138026006c013853d0f09009e18480048037004c03380050026006c00a8549006a0c3c3258309024e006429e87df0f6617bc00a866b03ea24f4072841310e61a5200dc00d002614f400d402585de001200dc067002a152401a8005003a006c23985550c9617bc184870305de01743b7818d0886021a00dc00500360c24381401b800a006c18487de8037074c14f8015002f036c3d940138b8614f400680150a92001401a85c1083600e42a2872d0e6a19ec391873b002e07a4240830f05ee200c32586570caa0b5c25784bf0bde18c433385cb0c46004c4a38471038a137401e84eb008a184c19483ad02da111404a8090802f0074002841b0072151439d81c90e5a049401886e700b6125c17b81ed076e0b5a009c0150a9202aa006c6b7026e14f400283090d810016002800d0ee6004c013872880270014135400d800a010429e800d004e004c0028017054a0214122400d800a003400980150a92010401a8025088e11cc2aa864b048a18c433385450e6a03cc464801b071e0c44470845e804b00140098041048a00862a281de8037005410f873508622422009c005008214f400d8035002611cc2238005001a00542a480410aaa200c122822b138a193200dc0350026001400680150a92010425784bf0036005c187864b004e290c3188015006a0c644a384dd0089006e002800d006a12cc0098473002a0f7c2a4824d0036155432586310cce009c1538035097e12bc25480150a9200743bb810909be080c26e8574803700540028245001a00d4259824d0952004c1ef8549003a008400d81a9050620ac391864b0632199c03a84df0a42125c396401b800a09c2009c015000a00342a480350082004c24080170aaa192c333801b10060bf42a28723063210f200dc0050026005c0068041004e290c01a84bf095e12cc00a85490902155432b85cb0c96199c2f7864d063207ec03a803f131e18541d481010386090c14e801b00c1004e0028041048a004c012802700a5009601386ec8027004c010c0050b9e0102009c005008200740d480930e5900360018784800b00143c7853d000a1e3c1b580350f4215143948013001a1bbc0cb806c801b0014006802f0d5d004e002878f0f42003403486ae801b00542ab8035000a004c377800f08e600340c587f8801b00d400280150aae004c377800f08e6152425484b3049a00343af864b113d003600280130dde1e3c00e800d0d5e034c03e40138e8a00542a480350f1e0dc41b786850c9614e414b85450e51003e3c7813d0d5d00360b9817b05d20cbc04481a7004208da002c00d0026001452d82a5002a153c00e8179058e14fc1e8807b005e14f439984790fa604443b285630aaa084432b83110b9601441af40058026001403786b6800b004c00e8015039605e4163802f0582009406981f70a8a07241af8335108a0cdc0328185008e0aa40958005001e0f62012c01d002605e40e582c700520052009c01314b6003401a801308e600542a783530a7a1a343a7803b0e66155400c817f0065004e00a800d0a9e00d4223801d06a600dc00986710d8211cc01680250d461a9c13f855500f20bc432686bf0d560ad441c8043009205cc0bd8089065e069c170813506b1010e13f828f041608dc0328160805b004c00680370d82013c0a64013801a00dc00a854f003a00d40bc80d308e601ac0128013005a010c14b87030aaa0b44189864b06220514085402d81a605e400a86e70e6a018c1cb805f0059004e00e835300260052021c0150aae00d4239801d02f2034c2a7844706a60a5c2aa864b0bde14e400582f100f20934021802d01a6))) (q (ReplayFast.packedGroup 4 0x400783530f661d243798307061203dc0b781030462139c3b1814f0656022c0d94009801e1ecc1838309000209fc01482d102f20c4c004805500ca07e41de8232801b001c00c800f002e00340c487b0801b006400b8013001a004600783090f65003600787b10002004c0bc800f001a005403386f302de1d8a006c00101c6003c168800d051a0d9c04081470021006e007802f0d6500660038013001e008200bc00f0d65004e396800f800e004c0018005001e0c24399400f800a003c0194015802a0372007c00f0027000c3ea400f801e0c1c01a400f82f2000c399800f05822742007c0010046000c37c87330d1a0d4c007874f0fa608c408180f702de064c124814f0eca0cac045809c801f0004011817906a6143400781c90032116400980030d1a1ccc37c847b0462040c0e280f7139e05bc124814f09be195c32a87650a46172c311801f07d602342b9844504ea105433a80c50131005605180e302d60d740264001805a00cc00080030635004e00a802b002500060018041000a001c001874f00061f5400187a90002000c37c82db002e00d400d87d311f2192c2f783070612009c35b87cd02f200943f18351041209d40cf81a1056e022200dc30702760074071800f03921482000c0030f9a000c35b80010f51005e00380030082) (q (ReplayFast.packedGroup 1 0x64005801700260044000817902d211dc00787b30de60c1c47786570b9600c43d4400b803600260038001001a00640098017001223bc32585ef0016) (ReplayFast.packedGroup 0 0x40018040800300140038009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456845 : (runProg 6 (evenMask 217) (s2456845,get4 s2456845 0) p2456845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h48 h60 h64 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456845 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1046 u5 5),Z2214,Z3616⟩,⟨(R u71 Z321 71),Z1220,(R u60 Z2662 60),Z3906⟩,⟨Z577,(R u30 Z1515 30),Z2850,Z3995⟩,⟨(R u1 Z823 1),Z1753,Z3257,Z4074⟩⟩,⟨⟨(R u1 Z44 1),Z1105,Z2365,Z3756⟩,⟨(R u71 Z367 71),(R (R Z1312 u28 28) u58 58),(R u101 Z2729 101),(R Z3939 u12 12)⟩,⟨Z635,Z1566,Z2907,Z4016⟩,⟨Z892,Z1867,Z3322,Z4099⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),(R u48 (R u44 Z2446 44) 48),Z3828⟩,⟨(R (R Z462 u12 12) u42 42),Z1422,Z2771,(R Z3958 u12 12)⟩,⟨(R Z701 u94 94),Z1591,(R u122 (R u121 Z2980 121) 122),Z4034⟩,⟨Z919,(R u37 Z1906 37),Z3424,Z4124⟩⟩,⟨⟨Z284,Z1189,Z2619,Z3875⟩,⟨Z490,(R (R Z1497 u94 94) u125 125),Z2807,Z3978⟩,⟨(R u71 Z746 71),(R Z1654 u94 94),(R u57 Z3117 57),Z4052⟩,⟨Z964,(R u37 (R u7 Z1974 7) 37),Z3525,(R Z4146 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1054,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3633⟩,⟨(R u71 (R Z333 u69 69) 71),Z1224,Z2677,(R Z3916 u36 36)⟩,⟨(R Z594 u108 108),(R u30 Z1519 30),Z2857,Z4000⟩,⟨(R u65 Z849 65),Z1759,(R (R Z3263 u123 123) u125 125),(R Z4079 u36 36)⟩⟩,⟨⟨(R u65 Z65 65),Z1112,Z2375,Z3776⟩,⟨Z387,(R Z1363 u28 28),Z2753,(R Z3943 u12 12)⟩,⟨(R Z647 u69 69),Z1572,Z2911,Z4020⟩,⟨Z901,(R u37 Z1873 37),Z3339,(R (R Z4105 u36 36) u42 42)⟩⟩,⟨⟨Z153,(R u7 Z1149 7),(R u57 Z2493 57),Z3854⟩,⟨Z470,Z1428,Z2786,Z3962⟩,⟨Z705,Z1597,(R u60 (R u57 Z3000 57) 60),(R Z4038 u36 36)⟩,⟨Z938,(R u101 Z1933 101),Z3477,Z4130⟩⟩,⟨⟨Z289,Z1198,(R (R Z2642 u113 113) u123 123),Z3881⟩,⟨(R (R Z515 u12 12) u43 43),(R u30 Z1503 30),Z2815,Z3982⟩,⟨Z758,(R Z1658 u94 94),(R u30 Z3178 30),Z4059⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),Z3563,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1067,(R u101 Z2311 101),Z3649⟩,⟨(R u7 Z341 7),Z1228,Z2685,(R Z3923 u43 43)⟩,⟨(R Z598 u108 108),Z1553,(R Z2880 u64 64),(R Z4005 u36 36)⟩,⟨Z873,(R (R Z1787 u36 36) u43 43),Z3305,(R Z4086 u42 42)⟩⟩,⟨⟨(R u65 Z70 65),Z1121,Z2382,Z3784⟩,⟨Z410,Z1373,Z2760,(R Z3947 u12 12)⟩,⟨(R u30 Z671 30),Z1582,(R u57 Z2923 57),Z4024⟩,⟨Z906,(R u101 Z1890 101),Z3384,(R Z4110 u36 36)⟩⟩,⟨⟨Z181,(R u71 Z1167 71),(R Z2563 u58 58),Z3861⟩,⟨Z478,Z1437,Z2794,Z3967⟩,⟨(R u7 Z723 7),Z1605,(R u57 Z3012 57),(R Z4042 u43 43)⟩,⟨Z947,(R u101 Z1938 101),Z3505,(R Z4135 u42 42)⟩⟩,⟨⟨(R Z295 u69 69),Z1203,Z2648,(R Z3895 u12 12)⟩,⟨Z526,(R u30 Z1507 30),Z2832,Z3986⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),Z3211,Z4064⟩,⟨(R Z996 u28 28),Z2049,Z3574,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1076,(R u48 Z2343 48),Z3666⟩,⟨(R u71 Z362 71),(R u57 Z1248 57),(R Z2694 u124 124),Z3932⟩,⟨Z628,Z1560,Z2886,Z4011⟩,⟨Z880,Z1817,(R (R Z3316 u112 112) u124 124),Z4092⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1127 u94 94),Z2427,Z3824⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1391 u89 89) u123 123),Z2767,(R (R Z3952 u12 12) u43 43)⟩,⟨Z683,Z1586,(R (R u57 Z2929 57) u58 58),Z4029⟩,⟨Z913,(R u101 Z1899 101),Z3390,(R Z4115 u42 42)⟩⟩,⟨⟨Z186,(R u71 Z1174 71),Z2594,Z3866⟩,⟨Z482,Z1473,Z2800,(R Z3972 u43 43)⟩,⟨(R u71 Z739 71),Z1641,(R u57 Z3110 57),Z4048⟩,⟨Z954,Z1957,Z3512,(R Z4141 u43 43)⟩⟩,⟨⟨(R u7 Z315 7),Z1213,Z2654,Z3902⟩,⟨Z538,(R u30 Z1511 30),Z2839,(R Z3990 u42 42)⟩,⟨Z796,(R (R Z1734 u36 36) u42 42),(R Z3234 u64 64),Z4069⟩,⟨Z1017,(R Z2061 u112 112),Z3601,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1047 u5 5),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3619⟩,⟨(R u71 Z327 71),Z1221,(R u60 Z2665 60),Z3908⟩,⟨Z580,(R u30 Z1516 30),Z2853,Z3997⟩,⟨Z833,Z1754,(R (R Z3259 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R u65 Z62 65),Z1106,Z2372,Z3762⟩,⟨(R u71 Z368 71),(R (R Z1335 u89 89) u94 94),(R u101 Z2736 101),(R Z3940 u12 12)⟩,⟨Z637,Z1568,Z2908,Z4017⟩,⟨Z894,(R Z1868 u108 108),Z3324,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1145 7),(R u48 Z2450 48),Z3829⟩,⟨(R (R Z466 u12 12) u42 42),Z1423,Z2778,(R Z3959 u12 12)⟩,⟨(R Z702 u94 94),Z1592,(R u122 (R u121 Z2981 121) 122),Z4035⟩,⟨Z922,(R u37 Z1908 37),Z3427,Z4125⟩⟩,⟨⟨Z285,Z1194,Z2626,Z3876⟩,⟨Z491,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2808,Z3979⟩,⟨(R u71 Z748 71),(R Z1655 u94 94),(R u57 Z3118 57),(R Z4053 u36 36)⟩,⟨Z966,(R u101 (R u71 Z1988 71) 101),Z3534,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1058,(R (R Z2222 u105 105) u123 123),Z3635⟩,⟨Z334,Z1225,Z2679,Z3919⟩,⟨(R Z595 u108 108),(R u30 Z1520 30),Z2858,Z4001⟩,⟨(R (R Z859 u89 89) u113 113),Z1761,Z3292,(R Z4080 u36 36)⟩⟩,⟨⟨(R u65 Z67 65),Z1114,(R Z2376 u112 112),Z3778⟩,⟨(R u1 Z389 1),(R Z1364 u28 28),Z2754,(R Z3944 u12 12)⟩,⟨(R Z651 u69 69),Z1577,(R u57 Z2919 57),Z4021⟩,⟨Z902,(R u37 Z1879 37),Z3352,(R (R Z4106 u36 36) u43 43)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u71 Z1161 71),(R u57 Z2497 57),Z3858⟩,⟨Z472,Z1431,Z2788,Z3963⟩,⟨(R u7 Z710 7),Z1598,(R u60 (R u57 Z3001 57) 60),Z4039⟩,⟨Z940,(R u101 Z1934 101),Z3479,Z4131⟩⟩,⟨⟨Z290,Z1199,(R (R Z2644 u113 113) u123 123),Z3882⟩,⟨Z522,(R u30 Z1504 30),Z2824,Z3983⟩,⟨(R u48 Z768 48),(R u37 (R u1 Z1666 1) 37),(R (R Z3179 u58 58) u64 64),Z4060⟩,⟨(R Z992 u28 28),Z2011,Z3564,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1070 u69 69),(R u101 Z2317 101),Z3651⟩,⟨(R u7 Z342 7),Z1231,Z2686,(R Z3924 u43 43)⟩,⟨Z599,Z1554,(R Z2881 u64 64),Z4007⟩,⟨Z875,Z1799,(R (R Z3311 u112 112) u124 124),(R Z4087 u43 43)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1123 u94 94),(R u48 Z2385 48),Z3816⟩,⟨(R u65 Z415 65),(R Z1388 u89 89),Z2764,(R (R Z3948 u12 12) u36 36)⟩,⟨Z679,Z1583,(R u57 Z2925 57),(R Z4025 u42 42)⟩,⟨Z907,(R u101 Z1891 101),Z3385,(R Z4112 u36 36)⟩⟩,⟨⟨Z182,(R u71 Z1169 71),(R Z2565 u58 58),Z3862⟩,⟨Z479,(R Z1442 u124 124),Z2795,(R Z3968 u36 36)⟩,⟨(R u7 Z725 7),Z1606,(R u57 Z3014 57),Z4044⟩,⟨Z948,(R u101 Z1939 101),Z3506,(R Z4136 u42 42)⟩⟩,⟨⟨(R Z296 u69 69),Z1209,(R u60 Z2649 60),(R Z3896 u12 12)⟩,⟨Z529,(R u30 Z1508 30),Z2833,(R Z3987 u36 36)⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z3231,Z4065⟩,⟨Z1000,Z2056,Z3575,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 Z1091 30),(R u48 Z2345 48),Z3668⟩,⟨(R u71 Z363 71),(R u57 Z1250 57),(R Z2697 u124 124),Z3935⟩,⟨Z629,Z1562,Z2888,Z4012⟩,⟨Z882,Z1856,Z3317,Z4094⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1128 u94 94),(R Z2432 u112 112),Z3825⟩,⟨Z440,(R Z1392 u123 123),Z2768,(R Z3954 u12 12)⟩,⟨Z685,Z1588,(R u122 (R u121 Z2977 121) 122),Z4030⟩,⟨Z914,(R u101 Z1901 101),Z3401,(R Z4116 u43 43)⟩⟩,⟨⟨Z187,(R u71 Z1175 71),Z2615,Z3868⟩,⟨Z483,Z1487,Z2801,Z3974⟩,⟨(R u71 Z740 71),Z1642,(R u57 Z3111 57),Z4049⟩,⟨Z956,(R u37 (R u7 Z1962 7) 37),Z3515,(R Z4142 u43 43)⟩⟩,⟨⟨(R u7 Z316 7),Z1215,(R u60 Z2656 60),Z3903⟩,⟨Z540,(R u30 Z1512 30),Z2841,(R Z3991 u43 43)⟩,⟨Z798,Z1749,(R Z3235 u64 64),(R Z4070 u42 42)⟩,⟨Z1020,(R (R Z2086 u42 42) u43 43),Z3602,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1049 u5 5),(R (R Z2218 u105 105) u108 108),Z3620⟩,⟨(R u71 Z330 71),Z1222,Z2674,Z3909⟩,⟨Z586,(R u30 Z1517 30),Z2855,Z3998⟩,⟨(R u65 Z840 65),Z1756,(R (R Z3260 u123 123) u125 125),Z4077⟩⟩,⟨⟨(R u65 Z63 65),Z1108,Z2373,Z3763⟩,⟨(R u71 Z370 71),Z1341,(R u101 Z2742 101),(R Z3941 u12 12)⟩,⟨Z641,Z1569,Z2909,Z4018⟩,⟨Z895,(R Z1869 u108 108),Z3328,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1146 7),(R (R u48 Z2459 48) u64 64),Z3830⟩,⟨Z467,Z1425,Z2781,Z3960⟩,⟨(R Z703 u94 94),Z1594,(R u122 (R u121 Z2982 121) 122),Z4036⟩,⟨Z926,(R u37 Z1910 37),Z3443,Z4128⟩⟩,⟨⟨Z287,Z1195,Z2639,Z3877⟩,⟨Z493,(R u30 Z1501 30),Z2811,Z3980⟩,⟨(R u71 Z749 71),(R Z1656 u94 94),Z3158,(R Z4056 u42 42)⟩,⟨Z968,(R u101 (R u71 Z1997 71) 101),Z3545,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1060,(R u37 Z2278 37),Z3639⟩,⟨(R u7 Z339 7),Z1226,Z2680,(R Z3921 u42 42)⟩,⟨(R Z596 u108 108),(R u30 Z1521 30),Z2859,Z4002⟩,⟨Z864,Z1763,Z3294,Z4083⟩⟩,⟨⟨(R u65 Z68 65),Z1115,(R Z2377 u112 112),Z3780⟩,⟨(R u1 Z398 1),(R Z1365 u28 28),Z2757,(R Z3945 u12 12)⟩,⟨Z652,Z1580,(R u57 Z2920 57),(R Z4022 u36 36)⟩,⟨Z903,(R u37 Z1880 37),Z3353,(R Z4108 u36 36)⟩⟩,⟨⟨Z178,(R u71 Z1163 71),Z2541,Z3859⟩,⟨Z473,Z1432,Z2792,Z3964⟩,⟨(R u7 Z716 7),Z1603,(R u60 (R u57 Z3003 57) 60),Z4040⟩,⟨Z943,(R u101 Z1936 101),Z3500,(R (R Z4132 u42 42) u43 43)⟩⟩,⟨⟨Z291,Z1200,(R (R Z2646 u113 113) u123 123),Z3883⟩,⟨Z523,(R u30 Z1505 30),Z2829,Z3984⟩,⟨(R u48 Z773 48),(R u37 (R u1 Z1672 1) 37),(R u122 Z3201 122),Z4061⟩,⟨(R Z994 u28 28),(R u48 Z2025 48),Z3570,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1072 u69 69),Z2329,Z3663⟩,⟨(R u7 Z344 7),Z1233,Z2689,Z3928⟩,⟨(R Z621 u5 5),Z1557,(R Z2884 u64 64),(R Z4008 u42 42)⟩,⟨Z877,Z1813,(R (R Z3313 u112 112) u124 124),(R Z4088 u43 43)⟩⟩,⟨⟨Z87,(R Z1124 u94 94),(R u48 Z2392 48),Z3820⟩,⟨(R u65 Z418 65),(R (R Z1389 u89 89) u123 123),Z2765,(R Z3949 u12 12)⟩,⟨Z680,Z1584,(R u57 Z2926 57),(R Z4026 u43 43)⟩,⟨Z909,(R u101 Z1892 101),Z3386,(R Z4113 u36 36)⟩⟩,⟨⟨Z184,(R u71 Z1171 71),(R Z2567 u58 58),Z3863⟩,⟨Z480,(R Z1444 u124 124),Z2798,Z3970⟩,⟨(R u71 Z733 71),(R (R Z1631 u28 28) u64 64),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4045⟩,⟨Z950,(R u101 Z1940 101),Z3508,(R Z4138 u42 42)⟩⟩,⟨⟨(R Z298 u69 69),Z1210,Z2651,Z3898⟩,⟨Z531,(R u30 Z1509 30),Z2834,Z3988⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R Z3232 u64 64),Z4066⟩,⟨Z1008,(R Z2058 u112 112),Z3579,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1099,Z2361,Z3670⟩,⟨(R u71 Z365 71),(R u57 Z1251 57),Z2700,Z3936⟩,⟨Z631,Z1563,Z2895,Z4013⟩,⟨Z884,(R Z1865 u108 108),Z3319,Z4095⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1129,(R u48 (R u44 Z2436 44) 48),Z3826⟩,⟨Z446,(R (R Z1393 u89 89) u123 123),Z2769,(R Z3955 u12 12)⟩,⟨Z687,Z1589,(R u122 (R u121 Z2978 121) 122),Z4032⟩,⟨Z916,(R u101 (R Z1904 u69 69) 101),Z3412,(R Z4117 u43 43)⟩⟩,⟨⟨Z188,Z1177,Z2616,Z3873⟩,⟨Z484,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2805,Z3975⟩,⟨(R u71 Z742 71),Z1649,(R u57 Z3112 57),Z4050⟩,⟨Z958,(R u37 (R u7 Z1971 7) 37),Z3519,(R Z4143 u43 43)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1217,(R u60 Z2658 60),Z3904⟩,⟨Z545,(R u30 Z1513 30),Z2843,Z3993⟩,⟨Z801,Z1751,(R Z3236 u64 64),(R Z4071 u43 43)⟩,⟨Z1021,(R u122 Z2160 122),Z3610,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1051,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3632⟩,⟨(R u71 Z331 71),Z1223,Z2676,Z3910⟩,⟨Z593,(R u30 Z1518 30),Z2856,Z3999⟩,⟨(R u65 Z843 65),Z1758,(R Z3262 u123 123),Z4078⟩⟩,⟨⟨(R u65 Z64 65),Z1109,Z2374,Z3775⟩,⟨Z386,(R Z1362 u28 28),(R (R Z2748 u113 113) u125 125),(R Z3942 u12 12)⟩,⟨Z644,Z1571,Z2910,Z4019⟩,⟨Z897,(R Z1870 u108 108),Z3335,(R Z4103 u36 36)⟩⟩,⟨⟨Z141,(R u7 Z1148 7),(R u57 Z2490 57),Z3833⟩,⟨Z469,Z1426,Z2783,Z3961⟩,⟨(R Z704 u94 94),Z1595,(R (R u122 Z2998 122) u124 124),Z4037⟩,⟨Z935,(R u101 Z1932 101),Z3469,Z4129⟩⟩,⟨⟨Z288,Z1197,(R (R Z2641 u113 113) u123 123),Z3880⟩,⟨Z505,(R u30 Z1502 30),Z2813,Z3981⟩,⟨(R u71 Z751 71),Z1657,(R u30 Z3168 30),(R Z4057 u43 43)⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),Z3551,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1064,(R u101 Z2304 101),Z3645⟩,⟨(R u7 Z340 7),Z1227,Z2683,(R Z3922 u42 42)⟩,⟨(R Z597 u108 108),(R u30 Z1524 30),Z2863,Z4004⟩,⟨Z868,Z1765,Z3299,(R Z4085 u42 42)⟩⟩,⟨⟨(R u65 Z69 65),Z1118,(R Z2379 u112 112),Z3783⟩,⟨(R u1 Z402 1),(R Z1366 u28 28),Z2758,(R Z3946 u12 12)⟩,⟨(R u30 Z664 30),Z1581,(R u57 Z2922 57),Z4023⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),Z3382,(R Z4109 u36 36)⟩⟩,⟨⟨Z179,(R u71 Z1165 71),(R Z2562 u58 58),Z3860⟩,⟨Z477,Z1434,Z2793,Z3965⟩,⟨(R u7 Z722 7),Z1604,(R u57 Z3010 57),(R Z4041 u42 42)⟩,⟨Z945,(R u101 Z1937 101),Z3501,(R Z4134 u42 42)⟩⟩,⟨⟨Z293,Z1201,Z2647,Z3886⟩,⟨Z525,(R u30 Z1506 30),Z2830,Z3985⟩,⟨(R Z779 u12 12),(R u37 (R u1 Z1677 1) 37),(R (R Z3208 u94 94) u125 125),Z4063⟩,⟨(R Z995 u28 28),(R u48 Z2031 48),Z3572,Z4161⟩⟩⟩,⟨⟨⟨Z35,(R Z1075 u69 69),(R u48 Z2332 48),Z3665⟩,⟨(R u71 Z361 71),(R u57 Z1239 57),Z2692,Z3930⟩,⟨Z626,Z1558,(R Z2885 u64 64),(R Z4009 u43 43)⟩,⟨Z879,Z1814,(R (R Z3315 u112 112) u124 124),Z4091⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1126 u94 94),Z2420,Z3823⟩,⟨(R u65 Z424 65),(R (R Z1390 u89 89) u123 123),Z2766,(R (R Z3951 u12 12) u42 42)⟩,⟨Z682,Z1585,(R u57 Z2927 57),Z4028⟩,⟨Z912,(R u101 Z1898 101),Z3388,(R Z4114 u42 42)⟩⟩,⟨⟨Z185,(R u71 Z1172 71),(R Z2590 u113 113),Z3864⟩,⟨Z481,Z1447,Z2799,(R Z3971 u42 42)⟩,⟨(R u71 Z736 71),Z1637,(R u57 Z3106 57),Z4046⟩,⟨Z952,(R u101 Z1941 101),Z3509,(R Z4139 u42 42)⟩⟩,⟨⟨(R u7 Z306 7),Z1212,(R u60 Z2652 60),Z3900⟩,⟨Z535,(R u30 Z1510 30),Z2837,Z3989⟩,⟨Z795,Z1712,(R Z3233 u64 64),(R Z4067 u36 36)⟩,⟨Z1009,(R Z2059 u112 112),Z3589,Z1009⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1103,Z2362,Z3701⟩,⟨(R u71 Z366 71),Z1288,(R u37 Z2716 37),Z3938⟩,⟨Z632,Z1564,Z2906,Z4015⟩,⟨Z891,(R Z1866 u108 108),Z3321,Z4096⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),(R u48 Z2444 48),Z3827⟩,⟨Z457,Z1421,Z2770,(R Z3956 u12 12)⟩,⟨(R Z699 u94 94),Z1590,(R u122 (R u121 Z2979 121) 122),Z4033⟩,⟨Z917,Z1905,Z3415,Z4120⟩⟩,⟨⟨Z247,Z1182,Z2618,Z3874⟩,⟨Z485,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2806,Z3976⟩,⟨(R u71 Z745 71),(R Z1653 u94 94),(R u57 Z3116 57),Z4051⟩,⟨Z961,(R u37 (R u7 Z1973 7) 37),Z3524,(R Z4145 u43 43)⟩⟩,⟨⟨(R u71 Z320 71),Z1219,Z2660,Z3905⟩,⟨Z575,(R u30 Z1514 30),Z2845,Z3994⟩,⟨Z811,Z1752,Z3245,Z4073⟩,⟨Z1022,(R (R Z2165 u105 105) u108 108),Z3613,Z1022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456845 ok2456845)
