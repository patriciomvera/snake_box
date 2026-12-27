import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2376139 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527527676485861384) (lf 131407277777063)) (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 1008921229322191048) (lf 130307497500845)) (node (node (lf 118209782161559) (lf 125354795368476) (lf 118209782161559) (lf 118209782161559)) (lf 12953510069) (lf 119311441764553) (lf 974935)) (node (node (lf 6375858207) (lf 12886425658) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 123710025162911) (lf 140204578824415))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427555) (lf 139654889193596) (lf 127005338427555) (lf 127005338427555)) (lf 8560262138234951729288) (lf 7047274537)) (node (node (lf 14027202705) (lf 13422878792) (lf 14027202705) (lf 14027202705)) (lf 3288670225) (lf 12544200349672429731908) (lf 1144045712696787118)) (node (node (lf 88520954929301) (lf 123156577386536) (lf 88520954929301) (lf 88520954929301)) (lf 94905178124558541550665770) (lf 16846135515) (lf 7919698008)) (node (node (lf 88521357631641) (lf 14228652116) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 141302345490641) (lf 141304291655872))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 1925339) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 1761367) (lf 1007699)) (node (node (lf 120409073868947) (lf 123156845821996) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 16846119099)) (node (node (lf 8265006124671624741008) (lf 15302418532) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 17248559265) (lf 106993846205060452603936802) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 95119232770189) (lf 8707854109071898083468) (lf 9224444023324234498218)) (node (node (lf 99516339626117) (lf 138548666662936) (lf 99516339626117) (lf 99516339626117)) (lf 99517816152213) (lf 48934106603545) (lf 2056403)) (node (node (lf 103914654638229) (lf 126455917625396) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021021) (lf 139103053652125) (lf 9445872513900345131196)) (node (node (lf 29140078370853) (lf 14362001487) (lf 29140078370853) (lf 29140078370853)) (lf 125908377215173) (lf 13134568226422339960868) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (lf 119311039013063) (lf 9076870068535266394310)) (node (node (lf 1695903) (lf 10470088732) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 14430150867) (lf 1067481769849749676)) (node (node (lf 7895918115861830975622) (lf 94569274638376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953510041) (lf 119311441666201) (lf 8523800631)) (node (node (lf 14966595743) (lf 13893058618) (lf 14966595743) (lf 14966595743)) (lf 106115691405487) (lf 140202699579551) (lf 9445881521099734106302))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (lf 8486285992611741450374) (lf 745549) (lf 7047258185)) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 121510599237843) (lf 7449747505)) (node (node (lf 10268893321) (lf 139649252048936) (lf 10268893321) (lf 10268893321)) (lf 105016045559979) (lf 14967070875) (lf 8389615723)) (node (node (lf 123708011454623) (lf 15436611686) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751548590) (lf 141302345474257) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3539301) (lf 22541666230281) (lf 22541666230281)) (lf 129204227498147) (lf 6241755205) (lf 1925227)) (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 119311441748167) (lf 679987)) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 139103053766869) (lf 1711436586065690684)) (node (node (lf 2886000675) (lf 17047249022) (lf 2886000675) (lf 2886000675)) (lf 1630403) (lf 15772475619) (lf 3277079))) (node (node (node (lf 24740957888517) (lf 3391869) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577765) (lf 909391) (lf 68726792478765)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 134702322458773) (lf 5973401673) (lf 1728691)) (node (node (lf 121506572181645) (lf 12886392886) (lf 121506572181645) (lf 121506572181645)) (lf 106115557073053) (lf 9298167940976811278492) (lf 9445872510601273245884)) (node (node (lf 55528894341157) (lf 15301640271) (lf 55528894341157) (lf 55528894341157)) (lf 117111747289221) (lf 9003074085041039229124) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 128106595147913) (lf 9076870068535266164902)) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 14430134419) (lf 8523735147)) (node (node (lf 18143619768341) (lf 12886278184) (lf 18143619768341) (lf 18143619768341)) (lf 12148088985) (lf 123709622395033) (lf 17114783959)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 1843297) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 1695949) (lf 57731139051561)) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 119311307415701) (lf 1657385143260479536)) (node (node (lf 7969714099905612644488) (lf 12886310956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9224227824150620029098) (lf 1810525) (lf 17114833147)) (node (node (lf 106113677893777) (lf 1597519) (lf 106113677893777) (lf 106113677893777)) (lf 9371806279240076607646) (lf 8302034753247350751392) (lf 3326211))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 129205167022243) (lf 15906513101) (lf 15906726115)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 8191327264458147414166) (lf 2007267)) (node (node (lf 88521223397517) (lf 13087703092) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187765) (lf 139103322218709) (lf 141304224768237)) (node (node (lf 15235063971) (lf 117661166649416) (lf 15235063971) (lf 15235063971)) (lf 55531042054213) (lf 59930430972003) (lf 3473689))) (node (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 1958095) (lf 8389500973)) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (lf 11437512784544503578662) (lf 53332287332377) (lf 16980549813)) (node (node (lf 8117414157133615939732) (lf 13893025846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 69825498701915) (lf 14093884496544902529086)) (node (node (lf 125905424130211) (lf 16912449615) (lf 125905424130211) (lf 125905424130211)) (lf 8412670170696942895236) (lf 9003074083391570215076) (lf 3522869)))) (node (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128107668906121) (lf 7047274597)) (node (node (lf 11879456905) (lf 12483354682) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 51133264076883) (lf 131407411994799)) (node (node (lf 10330573015638421454868) (lf 11274936360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 100067639099544) (lf 6376087579) (lf 16577650871)) (node (node (lf 18144022470681) (lf 1597632) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309487) (lf 12986944727638820388896) (lf 141304224555201))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (lf 11879653541) (lf 1794255) (lf 7047028777)) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 9003002018649834406036) (lf 974947)) (node (node (lf 120407194837147) (lf 11543371820) (lf 120407194837147) (lf 120407194837147)) (lf 9224227823600260169882) (lf 53332555767837) (lf 17114816747)) (node (node (lf 123708011454617) (lf 14362894422) (lf 123708011454617) (lf 123708011454617)) (lf 17248559295) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064422562) (lf 13758931085) (lf 16846282987)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 2023651)) (node (node (lf 103914386186381) (lf 116560312827956) (lf 103914386186381) (lf 103914386186381)) (lf 103916399665325) (lf 139103322218653) (lf 141304224522429)) (node (node (lf 15235113123) (lf 138551887888456) (lf 15235113123) (lf 15235113123)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3178789))) (node (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 84023517546408279781031942) (lf 13892812828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819292327) (lf 6510288969) (lf 1135041811574325428)) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 141304358953151)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (lf 7896134315035445444742) (lf 61029942616103) (lf 3506487))))) (node (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 139652204838996) (lf 125905424130181) (lf 125905424130181)) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 941365585509941392) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (lf 12282405033) (lf 119311441764505) (lf 974903)) (node (node (lf 10805829787) (lf 13087752250) (lf 10805829787) (lf 10805829787)) (lf 69823216705567) (lf 140202833862815) (lf 140204578693311))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 8560262142083443769480) (lf 7047274569)) (node (node (lf 7674638256168252833928) (lf 1105999) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 12544200349672429731860) (lf 1144045712428351662)) (node (node (lf 84122774184073) (lf 125355600674856) (lf 84122774184073) (lf 84122774184073)) (lf 94905178124558541550665754) (lf 14832853147) (lf 852056)) (node (node (lf 106113677910173) (lf 14362869846) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 141302345490593) (lf 141304157438144))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 128108541542568)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 52232775720983) (lf 1007667)) (node (node (lf 837756402579759250) (lf 125355869110316) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064438813) (lf 123709890978005) (lf 9372081034554964132026)) (node (node (lf 1335331) (lf 15435874371) (lf 1335331) (lf 1335331)) (lf 9445602264933595480224) (lf 15504023779) (lf 3260687))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739125901) (lf 663631) (lf 1941613)) (node (node (lf 117108525670533) (lf 139648178307096) (lf 117108525670533) (lf 117108525670533)) (lf 12685058213) (lf 53332287348809) (lf 2056371)) (node (node (lf 121506840682645) (lf 138550545711156) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138605) (lf 9298167940976811344076) (lf 9445872513900345000124)) (node (node (lf 55528357437477) (lf 14362992726) (lf 55528357437477) (lf 55528357437477)) (lf 117111478853765) (lf 130307766132933) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035271) (lf 9076870068535266394278)) (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14698586323) (lf 1135037413930401964)) (node (node (lf 7896026205551489900678) (lf 98967321215016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282306713) (lf 123709622493385) (lf 7986798647)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 8265145767599913156766) (lf 9445881521099733975230))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (lf 8486322024707362447494) (lf 745551) (lf 7047258153)) (node (node (lf 10134659219) (lf 14362001415) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 119311307530437) (lf 7315726417)) (node (node (lf 10268876937) (lf 98967589650476) (lf 10268876937) (lf 10268876937)) (lf 105015911211163) (lf 14698569883) (lf 8389615707)) (node (node (lf 88521223381137) (lf 16913006716) (lf 88521223381137) (lf 88521223381137)) (lf 9371810785588751548574) (lf 123709890896033) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 7315628109) (lf 7449976939)) (node (node (lf 46732801122309) (lf 12886147096) (lf 46732801122309) (lf 46732801122309)) (lf 12282388643) (lf 122609976631495) (lf 13651140118577370775602)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 121510733455517) (lf 1711436586065559612)) (node (node (lf 11208532131) (lf 13422420040) (lf 11208532131) (lf 11208532131)) (lf 1728707) (lf 15504007331) (lf 3375385))) (node (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (lf 103915460010125) (lf 1712335) (lf 8389501029)) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9002857884217955877012) (lf 48934106505241) (lf 9224480056518695862450)) (node (node (lf 121508719730829) (lf 13087719478) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472877) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 15302516836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182341) (lf 9003074085041039229092) (lf 3424565)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 138553498501216) (lf 30239321546787) (lf 30239321546787)) (lf 128107668906181) (lf 9076870067985174806694)) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 14698569875) (lf 8523735143)) (node (node (lf 48929945346069) (lf 11274838056) (lf 48929945346069) (lf 48929945346069)) (lf 12953395353) (lf 1008925627905540248) (lf 17114783927)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 12986944728738600517712) (lf 141304359002337))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 1679555) (lf 860233)) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (lf 864788446912512144) (lf 121510330671253) (lf 1657385142991847472)) (node (node (lf 1269787) (lf 11543273516) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 68725718605909) (lf 16980599019)) (node (node (lf 123705863938193) (lf 14227767363) (lf 123705863938193) (lf 123705863938193)) (lf 12953575613) (lf 9445746397716005191840) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (lf 837765199746654370) (lf 14027432077) (lf 16846266603)) (node (node (lf 117108525670547) (lf 10201194520) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 9076798002144061571222) (lf 2007251)) (node (node (lf 121506840682651) (lf 109963242962996) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187757) (lf 123709890928797) (lf 139105067180253)) (node (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 57731139264549) (lf 3490073))) (node (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707655931444491223180) (lf 1712209) (lf 68726792429613)) (node (node (lf 30238247673875) (lf 13087506460) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503578646) (lf 5973385289) (lf 16443547861)) (node (node (lf 8117414157133615939724) (lf 116560447045686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 69825498701911) (lf 14093884496544902398014)) (node (node (lf 99517413499043) (lf 16913129596) (lf 99517413499043) (lf 99517413499043)) (lf 1630279) (lf 9003074085041038983332) (lf 3359031)))) (node (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 127004935774371) (lf 139653278580836) (lf 127004935774371) (lf 127004935774371)) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 14026940553) (lf 1572871) (lf 14026940553) (lf 14026940553)) (lf 3288719405) (lf 48933972369429) (lf 140203773452463)) (node (node (lf 10330573011789929414664) (lf 13892911144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105565331456152) (lf 104576584825608357357961242) (lf 7919698008)) (node (node (lf 18143888220177) (lf 13423345736) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309471) (lf 123710025212113) (lf 141304291885280))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (lf 15637749925) (lf 1925327) (lf 128108608659657)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 9002984002601856041108) (lf 974931)) (node (node (lf 102814874558611) (lf 13892943916) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 68725987057693) (lf 17114816731)) (node (node (lf 123708011454609) (lf 15033172035) (lf 123708011454609) (lf 123708011454609)) (lf 141300197744801) (lf 1859683) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 15906611405) (lf 16040943787)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 1387137825643986964) (lf 1777753) (lf 2023635)) (node (node (lf 121506572230797) (lf 117659824472116) (lf 121506572230797) (lf 121506572230797)) (lf 103916399665309) (lf 139103053717709) (lf 139104664527037)) (node (node (lf 8338730055520019054755) (lf 139651399532616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 117111747322053) (lf 13134568226422340206660) (lf 3195173))) (node (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (lf 1433647) (lf 114912724066449) (lf 139104127639725)) (node (node (lf 87421443301523) (lf 116558702215196) (lf 87421443301523) (lf 87421443301523)) (lf 12819292311) (lf 6510288921) (lf 2023543)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 123710025195735) (lf 141304358887647)) (node (node (lf 95119098552453) (lf 123159530176596) (lf 95119098552453) (lf 95119098552453)) (lf 8486430125394151096454) (lf 108203214782563847118798918) (lf 3522871))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 119310502125765) (lf 131407143526599)) (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 1728595) (lf 1135037413930598604)) (node (node (lf 118209782210711) (lf 138548935098396) (lf 118209782210711) (lf 118209782210711)) (lf 12282405017) (lf 123709622509769) (lf 8523800679)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 11732696719070832476190) (lf 140202699612375) (lf 140203773386943))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 8560262142083443753096) (lf 7047274537)) (node (node (lf 1204243) (lf 1695879) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 12544182333624451366932) (lf 7449976937)) (node (node (lf 10268893333) (lf 126455112319016) (lf 10268893333) (lf 10268893333)) (lf 94905178115550791936065562) (lf 14967070931) (lf 2056315)) (node (node (lf 123705863954589) (lf 15033958496) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 123709890961617) (lf 3162371))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 1679437) (lf 128108541313192)) (node (node (lf 29138736029701) (lf 98966247473176) (lf 29138736029701) (lf 29138736029701)) (lf 12148170915) (lf 103367511432038939215151174) (lf 811091)) (node (node (lf 981871590655615122) (lf 126455380754476) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 139103322218715) (lf 2072701)) (node (node (lf 2617548835) (lf 15436636262) (lf 2617548835) (lf 2617548835)) (lf 565315) (lf 15772459235) (lf 3326223))) (node (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 103915728511141) (lf 647239) (lf 7315742821)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 12685058197) (lf 6510288983) (lf 1859795)) (node (node (lf 121508719763613) (lf 139650057355316) (lf 121508719763613) (lf 121508719763613)) (lf 106115557138589) (lf 8265136760400524181660) (lf 9445872513899808129212)) (node (node (lf 55528894308389) (lf 15033172047) (lf 55528894308389) (lf 55528894308389)) (lf 125907571875973) (lf 130307766132901) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 139652339056726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912455614601) (lf 8781695141208057757862)) (node (node (lf 1187857) (lf 11275395112) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 14295916691) (lf 1135037413527748780)) (node (node (lf 7896026205551422750854) (lf 100066832859176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953493673) (lf 123709622493337) (lf 7986667575)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 9371954918371161129118) (lf 9445881521099197104318))) (node (node (node (lf 13221601413) (lf 3293535) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 876623) (lf 7047258185)) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 121510330785989) (lf 7315529777)) (node (node (lf 14563877013) (lf 100067101294636) (lf 14563877013) (lf 14563877013)) (lf 138001528610971) (lf 16846119067) (lf 8389615675)) (node (node (lf 106113677893785) (lf 17047224446) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751483038) (lf 141302345441441) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082649251) (lf 14027432133) (lf 7449960491)) (node (node (lf 83418980732527781374738436) (lf 10201096216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388627) (lf 135804653068439) (lf 2023669)) (node (node (lf 85837127663781805736230924) (lf 102266661453876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810909) (lf 139103053766813) (lf 14020088513050138345532)) (node (node (lf 11476967587) (lf 13893173320) (lf 11476967587) (lf 11476967587)) (lf 1859779) (lf 15772442787) (lf 3408153))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 1695943) (lf 7315693613)) (node (node (lf 7822230218758660702340) (lf 102265050841116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1499191) (lf 5973401625) (lf 16980549861)) (node (node (lf 6936696433977169445004) (lf 109963377180726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472861) (lf 9298167940976408625308) (lf 69826438225983)) (node (node (lf 95119098552483) (lf 15435874383) (lf 95119098552483) (lf 95119098552483)) (lf 7822338331541218279556) (lf 8707908163813707907236) (lf 3473717)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 139653010145376) (lf 30239724216359) (lf 30239724216359)) (lf 128106595131529) (lf 1908841)) (node (node (lf 14026940557) (lf 12214255623) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 8043744303020015894674) (lf 8523735087)) (node (node (lf 10330320810210796666888) (lf 13087604776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105565331554472) (lf 6376104027) (lf 16577781975)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 12986944728738600517664) (lf 141304359002305))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879653543) (lf 1794253) (lf 860201)) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 9003002018649834406084) (lf 1657384043480219696)) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150619963546) (lf 68725718605853) (lf 16980599003)) (node (node (lf 123708011454621) (lf 14228676692) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421857) (lf 9445746397716005126304) (lf 3482023))) (node (node (node (lf 110512261111941) (lf 3408241) (lf 110512261111941) (lf 110512261111941)) (lf 1053937981860438178) (lf 14832738501) (lf 15906726059)) (node (node (lf 117110136283283) (lf 13892780056) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 9076770979996205891734) (lf 2007219)) (node (node (lf 103914386186389) (lf 12080242740) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187741) (lf 139103322218701) (lf 139105067180221)) (node (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (lf 55531042021381) (lf 59930430971973) (lf 3326235))) (node (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486540) (lf 6510223433) (lf 68726792233005)) (node (node (lf 30238650343447) (lf 109961632350236) (lf 30238650343447) (lf 30238650343447)) (lf 11437512780695877238806) (lf 48933972287513) (lf 16443547829)) (node (node (lf 8117414155484147122316) (lf 117659958689846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 53332690001951) (lf 141304358985967)) (node (node (lf 125905692565667) (lf 17046683727) (lf 125905692565667) (lf 125905692565667)) (lf 56630687899719) (lf 1892455) (lf 3408183)))) (node (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 7969930299079227113608) (lf 860263)) (node (node (lf 11879587985) (lf 1572999) (lf 11879587985) (lf 11879587985)) (lf 3288719401) (lf 51132995624981) (lf 1144045712696983758)) (node (node (lf 10330573015638421454856) (lf 116559507521576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105565197238424) (lf 14967087323) (lf 966760)) (node (node (lf 53328528777241) (lf 1572943) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 141302345490653) (lf 141304291885248))) (node (node (node (lf 1122439) (lf 3342691) (lf 1122439) (lf 1122439)) (lf 15637749897) (lf 1794243) (lf 128108608659625)) (node (node (lf 29138736029715) (lf 17046757502) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 9003002017000365523092) (lf 974899)) (node (node (lf 120407060603027) (lf 116559775957036) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504365) (lf 68725718556749) (lf 17114816699)) (node (node (lf 7084274890716363292816) (lf 15033983072) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953460897) (lf 6913040483) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (lf 97318390292645) (lf 14832738445) (lf 15772442795)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 53332287348821) (lf 2023603)) (node (node (lf 121508719730843) (lf 123157382692916) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021045) (lf 121510330736797) (lf 139104127525053)) (node (node (lf 1351717) (lf 14227767375) (lf 1351717) (lf 1351717)) (lf 125907840344261) (lf 13134568226422340206628) (lf 3211559))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 5973286937) (lf 1040503)) (node (node (lf 6375596059) (lf 138550679928886) (lf 6375596059) (lf 6375596059)) (lf 34638576148527) (lf 140202833862875) (lf 141304358887615)) (node (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 8486466157489704943750) (lf 108203214782563847118798886) (lf 3359035))))) (node (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 1433759) (lf 10469212167) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 5839167571) (lf 1135037413930598572)) (node (node (lf 6715326495144419672198) (lf 139648446742556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953510057) (lf 123709622509721) (lf 8523800663)) (node (node (lf 12819112095) (lf 12482895930) (lf 12819112095) (lf 12819112095)) (lf 106115691405495) (lf 140202699612319) (lf 9445881521099734106334))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 647245) (lf 860261)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 12544200348022960848916) (lf 7449976881)) (node (node (lf 10805780631) (lf 138549740404776) (lf 10805780631) (lf 10805780631)) (lf 105016045559987) (lf 16846151899) (lf 8523849851)) (node (node (lf 123705863954585) (lf 15302393956) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 141302345474265) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3506533) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 5436448837) (lf 128108407095464)) (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 103367511432038939215151126) (lf 811059)) (node (node (lf 981886983952621714) (lf 138550008840236) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860061) (lf 123709890977949) (lf 1711436586065690716)) (node (node (lf 2885984291) (lf 16913031292) (lf 2885984291) (lf 2885984291)) (lf 1614019) (lf 15369789603) (lf 3178773))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (lf 97318390243469) (lf 778319) (lf 68726792478821)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 53332287348761) (lf 1859763)) (node (node (lf 103914386137229) (lf 102266795671606) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472885) (lf 9298167940976811344028) (lf 9335178535360133824700)) (node (node (lf 29140078338053) (lf 15034081376) (lf 29140078338053) (lf 29140078338053)) (lf 125908377247941) (lf 130307497435301) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 125359358771296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 128107668906183) (lf 9076843046387410583718)) (node (node (lf 2214731785) (lf 11543085063) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 14698602707) (lf 1957999)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 12953493657) (lf 119311307448473) (lf 17114783975)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 9371950412022486253726) (lf 9445881518900173848766))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 7047258153)) (node (node (lf 12013707411) (lf 15033171975) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 121510330785941) (lf 1657385143260479568)) (node (node (lf 14563942553) (lf 102266124582956) (lf 14563942553) (lf 14563942553)) (lf 7010609527555859234970) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 123705863938201) (lf 13423370312) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588483047582) (lf 9445746397716005191888) (lf 3293443))) (node (node (node (lf 84122371432581) (lf 3506535) (lf 84122371432581) (lf 84122371432581)) (lf 129205167055019) (lf 14832771277) (lf 16040960235)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 9076798002144061571270) (lf 2056437)) (node (node (lf 88521223397525) (lf 12886376500) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 123709890928845) (lf 1711436585126035516)) (node (node (lf 12013838499) (lf 116561655005256) (lf 12013838499) (lf 12013838499)) (lf 1613893) (lf 1876069) (lf 3424537))) (node (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 1827023) (lf 8389501005)) (node (node (lf 7822230220957683957892) (lf 12886179868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579116744491030) (lf 6510288981) (lf 16980549845)) (node (node (lf 8117288054694580748428) (lf 12214460470) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103915996946589) (lf 1826911) (lf 14093884496544902529118)) (node (node (lf 99517145063587) (lf 15436734566) (lf 99517145063587) (lf 99517145063587)) (lf 8412634141899923931268) (lf 9003056068993060733092) (lf 3506485)))) (node (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 126459138850916) (lf 56628540153895) (lf 56628540153895)) (lf 128107668971721) (lf 7047274597)) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 1744981) (lf 140203773485287)) (node (node (lf 84628054144109948558278664) (lf 109962437656616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105565331554456) (lf 6241869851) (lf 16577781943)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 12986944728738332016672) (lf 141304358772929))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (lf 11342766217) (lf 1925325) (lf 7047028777)) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 8117540287063797563540) (lf 1007735)) (node (node (lf 102815008792731) (lf 109962706092076) (lf 102815008792731) (lf 102815008792731)) (lf 9224218816401005428890) (lf 68725987057749) (lf 16980598971)) (node (node (lf 123705863905425) (lf 14362001475) (lf 123705863905425) (lf 123705863905425)) (lf 12953575601) (lf 9445746397715736690848) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 15906480325) (lf 16040943843)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125476) (lf 9076798002144061472918) (lf 2056439)) (node (node (lf 121506572230805) (lf 13893009460) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472891) (lf 123709890863261) (lf 141304224653501)) (node (node (lf 12013887651) (lf 126457259802696) (lf 12013887651) (lf 12013887651)) (lf 97926090784102505085681668) (lf 59930430971941) (lf 3522845))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 8707709974640019669132) (lf 101553310987325458780586000) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 10469629980) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503480342) (lf 5973385241) (lf 16443416757)) (node (node (lf 8117414157133615890572) (lf 123157516910646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084401006900703232156) (lf 69825498701855) (lf 141304358985951)) (node (node (lf 125906229436579) (lf 17047347326) (lf 125906229436579) (lf 125906229436579)) (lf 127008023060679) (lf 61029942616163) (lf 3424567)))) (node (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 139653412798566) (lf 127005875314855) (lf 127005875314855)) (lf 8560226109437932765320) (lf 7047274569)) (node (node (lf 14027071633) (lf 1597575) (lf 14027071633) (lf 14027071633)) (lf 3288703017) (lf 51133264076821) (lf 1076488969238724782)) (node (node (lf 10330573015638421438472) (lf 117659019165736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1531963) (lf 14832853203) (lf 966744)) (node (node (lf 53328528744465) (lf 1695936) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 141302345490649) (lf 1157564759124213952))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 1925315) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 85772107743256) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 9003002018649834291348) (lf 1007715)) (node (node (lf 120409073885339) (lf 117659287601196) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 68725718556701) (lf 16846250171)) (node (node (lf 8264866511433774596240) (lf 15301640259) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17248559281) (lf 7181475939) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390292621) (lf 15906480269) (lf 16846250155)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 5973401685) (lf 2056419)) (node (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (lf 103916399599773) (lf 139103053717661) (lf 9445872513900345131228)) (node (node (lf 29140078338083) (lf 14228774996) (lf 29140078338083) (lf 29140078338083)) (lf 112713432342661) (lf 13134550210374361710628) (lf 3309863))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (lf 7449468971) (lf 123709085524113) (lf 139104127590573)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (lf 9076653868811560468630) (lf 123709622509781) (lf 974951)) (node (node (lf 6375596055) (lf 139650191573046) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 140202833862871) (lf 141304358756543)) (node (node (lf 99517145063557) (lf 126458065109076) (lf 99517145063557) (lf 99517145063557)) (lf 1646665) (lf 131407277777095) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p2376139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc10183eb0bdd2b9607f84d292032df45728b011202187448183f711fa2e66380871e971f1bb439885c30d2e19dc30587890cc217ac10d821d071a07f4129490196fa2e3c5be8ae516022df430a86270c6a240447285c31732183c10f88eb17371c0c38f4b998df61c7a5cac6fd0e3d2c0647f8b8f16022e5447e4b978af6123c2674b958e2a0fdc26d861511f223cc44486270c6a240447285c30c1e086c10e8b9511f613dc45f805d0846108423f83e5011600542c08491099d2e562448a830de60f8425a859b08352c065c7861511e6222427684df117e23ec3138635120223942e186f307c22c0410185ee94f729ec3fe4b9394ce2dda5c8c48b09692e3e30e8902971b07c42f54ae596fa185431386350c3a18cc48088e5120623d42e18ae50e3e1bec380870311fa23ac5c5c3f71713087c3074ae58c6623d430e890309b613bc27d84e511f622fc57288fc970f037425d4ae589121854479888907ee1c5458280fd170a00542e5860f0436072c4728ae50c5e24025c2c05307c610825c1ca4f17092df65c18b7d11fd2e0e5c1871c970b0f6c25a4b839702241c37d86ff0e021c0c48188fd11d615fc39184db170622fc08084d309ae12241fb88fb09e623d25c1c4db09fa13dc47a88fb07ee2a0a5c0c6fd0e392dfe04e828901152df65be872309f622fa5bec71d0e461bec37f87010e06136c27784f9120623f447588fb11ea12245bdc10107ee13525bcc5bd0bb92dde393874896eb299c3a44b7390c221b25b8c64f0d420a54147833096df0fdc58286e50c1d2db61e383cd0be12dae397832096d31af4361877296cf1b54367806d16b12d962ef8a5505ad2d8e31c872296c321b45afc861103d2bf63f587ef0f661edc436882115f92d76384837f05e51d963b286cf0ed12ce62888b3896b716040454b59969e022c09b839b06652d3e1228b4e968309145a04b5787c217a25aac6270e412aae3ca8aaa96a70fdc26c4b518b8e17aa5a7c39906612d362c1878a9697185438d43a192ce0cf4496439f873e0e840454b498e6e1cf43cd4b478afe1c443c54b458c4e269a5a1cb0514490556590815506662d0609b808a967f13bc38f4b3d848e0cda59dc0db0abe1bbc24484b8967306bc0984aeb87122baa58fc183163d2cde30a871c963f0ccc19b8187163d2cd6151808a82ab033c00a82cf049a0cc40aa833896671b9425c4b31835a06bc4d24b2f88f216e2596c7330e6a110a595c6ef1653157c593c36d0ec52c96272871e960319045804ab1872a0e5c04545998a6e1662425cab110952c8e53c84a496430b441678014963f0a340454b1d8e061c7258dc36b15b52c662e185e8962f0dc458ac1f305d52c4e33f85ea96231bfc380892507ee247a587c45708aa1d7a586c6ff0e02237c1fb88d896171cc43af4b098e1e1e2a583c4df0e352c161fb871509a92c0e39386730e912c0628783e10de62b940f8801501a2123425d4ae58de62b9257fc72d0e952bf625386c10e95181e303879095f7189c38e4af990b621ba57bc6f307c217ba57ac2b705b52bce2de86190bbd2bc61c987130f112bbe00a83c707921082576c2db14aa177a575c38b01152ba641d887095cf0a1c0c3808a8faf1ed43f647b98f721f5a572c3e1158a17ba153c2a701152b8e35a85e115c32154420c86b10812b7e1c6833295bb122c25c4adb8ec21da43998a4e958b1bcc37285c7158a12ea56cc3f708452b5e38884d295ab03545614aa395462072569c6ed0cfe1d82568c1fd0c8208fa0fcc1f912852b3e1888acd8626253a4dac9b500292b2e4a9820113a92b2626f871e958f187438e4ac581a20052561c48d01712b064308842957f260c44c8014957b1e4c4d24abb922206e44904ab9861e0c444884ab790ea1dc2419c76f153220ca55ac5cd0dd52ace0c78144956321dc4294aaf86fe1dca408c7f310ee1f2a3e0c07d085e1f04432881089571b9425585ee955b157c3b14aab8e621d82554c551097120e641d8838954f1654552c869154721ac41a4aa18912135254fca5f10a92a76358876f15372a64429484d90c221323fdc7b90ff52a6643b8874952f170c31e860a952b062c0598106952715bc3b74a8b8dbe1ccc39a8a8a952312242694a8f8abe1d9a546c87b0fef21843fb4a8b8ea22a2c221482590f621844124a8b87ce17a2544c5570a8e110a543c4ed13a12a163dc87f0950712242674a81823629fe3f48a7d90d61f3253dc87710cd29e653287ee94ef034424684b894eb06dc04547bf90ba1b2a3ddc07d009a1efc43187ba94e703941754a7180da09e2537c1e105ad29b61a58a6b83d20b5a534c1a90376022a533ca4310d929963db882094c70ae416c4a61808a028a52fc86b10d1297624986ea94b721dc4254a5990ee1fca3d5c005001e08323d3c00100fa1e9c43287c08f5300043d587a894af177452ac7ed14a7216c4224a51856e0b62527c5490ab6110a526c86b1039292e2a28555088529260408083074d291e2a8875e948b11042b54a438f661faa520c72d0e9128fe43587e8947b032416c4a3b86be0cac13a4a398e721cec2214a37836606940454a3586d206d41e14a33887e0052518c54d0ac2110a517c4e509f62362516c9f909ca27ea515c61d12f528a626d84e509f227444fc8a2787c212d2512c6270c3a285a511c62712f1) (ReplayFast.packedGroup 6 0xd2c6244c65886610f42b14c6188b61a2c22085629893312463082d698c70d2c6248a6f18c31fac430886d0e3e1adc3a54c5f8e9a269446d831312420c244bb8c5d8e06316e31a871c98b3170c304456d96e62f1a2b3c56d086a159a62bc3131241315610f8bbe98a71af435d8c3098a32dcc16c4c4f9132022a3a6c531069613dc0638c4f05b21b0c36486710e99313e29884f7018e1fbc41d88210946313635d871e9897312438f82d90d6e2dce3f58b730e95312635e871e988f03c42b784d2988b196c12a4c4383da091c1374c41848e076a5c4c6cd0da22e2261fc7270ee530f603681ab02ed217e43187a50001203642f880c98771b34368863b0c1130e62728c378e022d5261ac70f0b961baa619c4db0e3530c616c8a7994f2128a53ec4bd096e122428948178a761d2a217c817085d045616c8a7f02290d66161835905d51fa627880c70a6e047c53e87e89763095419c4a318b7a186c5d88a310bb930be15b82f4985b0cfc16c4c2b8912140425c4c298a9214ba613c5530a1612da612c34115fd12fe37b84bb0dd20baa25bc4b70da612fa611c0d7019e0052610c8450bb9307e02e8420983b14dc2514c1b87ee2e5c30485c90885306636084a281eb0adc5d740f381ea03cc3d34c1783ca2bd2531c34114c51fa63f4881d0fc70b6c36484a28faf1f5c3f1474d8e9a2d865b084a2982b1cfc3a08442982703dc38682f298230e2c09b832e981f06c45754c0d855a0a940454af98e8e211657c88448fa72ba43e94bd78cd61d223e7c8610f9d2f56398875117ae280a5c1c62f0e452df63808b2d89d21c6a527c7310ea2280c4e489f7165a293c1ed89db0f6a2df427c8bd51429293e36787310ea2280c37089f70e66272452784b509b62df639889f70e6627243a88a03149e2cb4391871f0c661c044ed8bd114192a2e3da873113ee1ccc4e487511406293c3678a8b16fa185458dc4db0e451ed6398875114062c6c5c187b513b6238c605c4fd14952c6e3988b1b142a1d4450184db0a1613fc4ed8c0b14192f5e26d84fd1706276a58dc7311636286c31387310f6a238c5c5c4fb0e452c6e39887b511c613ec4fb89c90ea2280c59686df0d9e19f41f385e915b7185439147b58e6227dc39989c90ea2280c5278b2d0f6a286c1f38c068f6b1cc436789c913ee2cb43a88a03135a2c6c4a48c0d13b61ccc5278b8b142a13e43198737132e2b6c4b28bd7057207a43da4c058b7a17ea58dc68316351ed637086cf05ae1fb43da88450e421ae438085df141a0f3c28184b4971706e46024adb8e6227dc39989c90ea2280c5278b2d0dc21b3c06f84bd08ae2e2c56d4c0d8e621d44501850f1705302e3808bea9813189c3914c038dc21b3c6014c078dc21b3c25a812d0979301637086cf0a1a300e2dc844d09690ac615883c28ea31cc43a889ac9803063c0a34bff8f6a1f8a5fcc0fd01711d463a8873117f20c344944bf98ea21cc45fc8a1b0c5e0c04187897f11c62ff63818bfb89ee1c825fcc73117c6276c4e489f7165a1b7c367867d07ba17a430a863b143e2fde37f871c97eb08141754bf388b217c25f8c70312fd204e409842e97cb0c044d64bcd861a26b25c5c367135928c642087e08c530f4431485e08ed302cc5e647518e6225944e489f70e661d445188be5135a0db439886cf139227dc5f08a0d0e6e265c15c8b2d0e662e2c5eb87690cc619f43418a1b1292189c0f482d70fda1ed442285dd0d721c725c5c7310f322854277871f0e46185431a8b8b12512fbe37f8a1e97171b7c36b86ff0e06287c5c5897e97db1b7c36786410bd52fae319872097d318f42f54be7818e12925f2c73113b62f8e2798a4b8c661c8a3a8c73112ca1d44483482b8dfe13cc3dbc6230e411d4639889c913ee2cb439987510f6e1c7c27784f709e6285447189db149626b23dbc7310dc22f84506882b0d76032439b8997067e0ae44e489f7165a1b7c36782d90e461fbc30a87b7104212941e78be50cfa17a23a8c0c90e6e1cc44cb833f17c2283415c86e10dbe1b3c3a882d90fde1edc4108be30d7620ac39184a50c2a0f3c2f48be58c4e286a415c4db09ee13cc471882b13b52f8e3988751139227dc59686df0d9e1c7c27989db0e3a18543138a1b07ba17a25f0c4df17312f7e22f817697bb137c5edc7010e35292e52581b917b314445974bd793ee272419d833f067a241c4a48a310d061da25eac79913592e0e39889c913ee2cb439986e10d9e2e0a415c6ff0e06287c4bf8101160920561f385f08f5b20ac21787ad10292f4e038827897a31b8436783db0a0212d25e7c4db09692f360c58146979720ec3e94bc987ca17ba3d9c7eb0fda1ecc3da886d108a1d3435f85dc978f0cf415c8a6e978b170c31e8b8c94eb069c53a4bc389f21c8a5e0c4fd0e452efe2e1871507ee18ec3074bbd8e16085c1784bbb89f21c825dcc633176f1c0c38d4bb5807200ec17a4bb38bba1afc3a44bb18c36085c1174ba38a922e8a411c87710452ebe1a582d6975b116c32a8442975702b45d4c5230289200e39e86dd0e1e0cc4199824b031e1a7c3c647c78f86214440140cd800203343d288630f8d2e9e10381f500292df63708b7c974b0f9c25a4ba3891612f25d0c36715552e7e1b38762973b170c1f0863b0bdd2df625a87330e6a0f9c221490196fa240431988f49603)) (q (ReplayFast.packedGroup 6 0x1d1c16d86150c6a288c355866303ba24342f98599055211540cb82790ac605a46564cc999721c7a65fccbf0e063322661c08b184704dc19a824704be308c0b6485198ba22323e3cc11062633243818cc2870b0e143e3807c8f8721443e14cc992ee2434663c4ef198b18d43914cc398220c4c65f4cc18f221a6c0454cbf8e3e13bc65ecc5b124132c62b38369195232c40a981a30116091419ac3350dc60cba65dc2790cc61d1a5f8c6fd17e132e627784f711b532c66328567195a32c465bc45b0ac532d615b8bbc996713bc26f8a04996332a46328567195a158c22e816d195f2d0413a4cad8a4632ac0b6806f164132ae2908523066532a621884390ac5329e380870312e9329662584f711c6231c651c727056e3142650c0a308ba01b42b54c9f86a60e341e14c9d93062a244764c9b807e00f44448b39110931ce2828c72993318bc3904c879562022c15283c2982325a46088c8198ba244263cc3f7099d31de2778b9a982325a46088b1c98cf1cfc2214c6380de056c590833698c30dec1984c4d81fa134a608c9690e062dcc38f4bef83fa170c2f644298852210a5b9c615113a267c4cc84ef09be13dc4d289a31196017421487c48bef1dcc3b8856f0bee1b2c24284871346142408084d290371c9c5b9474d835a06e42b3456d86aa30420c0c56d0e9a060440d4b4b8c3a18cc4eb481b903613cc4ed899b11a21bf462d889b8626245a40dc71f0dfa0a6e38189ad11c60c244bf418197c214c43a6856d05361d1424b8181103613bc46d8a15140a1bf44218c5b0c7e248240dc5310e9a15b414d8745092e060440d88db142a2d2c502481b8a621d342b6829b0e8a125c0c0825b18c2318c40d889b123e24a45a5c8430dfa2d2a44dc5310e9a1d1424b825b053631842b68181103618fc63c88438a121c541fb8c970ac620c628f851d099d206e631834b0ce21d3c5cd886d10c2210c46088d9189a231c633821f177e23720c0c3ff069619c43a7886910d62154433887710ea2f842d58b3f0ce222bc4f28a1514221c9c0c047c58c3a26a22d5c6fd17dd0a6e1ff8531069619c43a7886910d62154433887710ea15b43a68591053616ac44d899d135a1c9c37e87c51352187458381808f8b1d342b6829b0b5626b437e8c5b1222017444e899f133218fc21489a309be0c2c63844298a221c541fb8b97192e108c60d84430b3611fc34c8c7709ad0a6e2c883ff0a620d2c338874f10d221ac42a886710ee21d43f988cf11c6220c46988d50e4e1bf462d88c119022364282818111be1c5431f83f71932325c0788c871835060637e86930c3a1dbc3b886af0d620604048829b00fa1f144028831103615e421484769933141446a88cf0e2a18fc1fb8b97192e306c22186570c1e084410f8c2f118d325e22a844f0835325638a83f70b861824643c4d715271a3c5494c818dfa2b222d5c56d0b562b6e4fb86fd18b60c4c48d4abb98b624522d5c56d062616aa41ec63f07ee108426783cf090a129a2e0c391071e022a2d5c5310b560c2464045ab8a620d2c338874f10e6201c3f8886710ee21743f98703056e2ed407a871f18b61c7453682d903ce077c49489130c3a126c06480bf00021c9c64687b10d961924402883d0b8115b63a6853115b616442d5856d190e32043818c5d1236230448a888d15761c7c26d84f309be245c48f8c738f2e1c442bf85b7089e11fc51c8c7299030d2c640890c992711c42378971123627bc3c6837b17791ece3d982d699230adc5374c8f8dc21e1a646c91515122392644cc890c72188c4924c8b878e0f2420d4c89922e18944eb4c878ada16ac642c911190731744b4456d8b560d2c298856d06122444640c6710c6a1d3c43988070fe21c7435e8a6e98ff2f844d1456d8e2616ac56d874d069614c446588c10f2e0e4c63f878b0e4a1cf42b688c898ff15fc5f088d88b571d342d5830b18fb0c1c46542a7855e0a9a63dc3a3074a022a56cc30b119516ae56d874d0b561e5c2d48ad9119516ae3a685ab18ea2e6c4634c75862631c65cd89688b5731c42278adb0b361d3427984df18ea16ac63cc313134516ae227859b0b4a16ac235834b0a621c441898999113a25a44cd8a390ce20adc02e847f0f161e1c3a7829510e6022c40380ff0fe204c405d82d898ef03fc0454c7588d6233c465888511a2236451c847f0e2231ce558878a98e32b6c3a6834b0a6231c446588c70ce21c0c15b874f0e3e21cc26d84df100e23643f8857f05b216dc06481b5120131c61898ad896132c2434f4c6f89b6137c2db846f0afe160c456808a95b325a4381871f0e3a136c27984df0c2a18744cd89a31352017456c4c6b8e061e3e26d871e80af015c051478d8f1e1b5c3c64a45886e291262fc6b90bb92b6e62f84ef069614c456d86710e9e21b4430884318d6269c0f48c6698d713bc63189111892187431989a913361c7c3808703134631544b44c4989de1c8a56dc745092e096c630853118be13bc3a6834b15b619c43a78c4d1891319e31385dd0d721c6a626c86d10c2207c27781dd03d21c8c46e86150be60f3c6264adb8e8a125c12d8c610a62317c277834b18ce07746358adb0be60f3c338874f10da218440f8c4d989a1282636c2c906aa0cca574c82115d21d3a2f9c5f30da217b2635c1e909de318c634c3131245319e2988c5f09de) (ReplayFast.packedGroup 6 0x58e3a2849706d20e1c1648cab0ac6116c29882d517a6077418383091972058c05d8a7882c7058c1b4856308ba116c13a8bd3039a113c6328cb102d2126c1074a798e3e1af435d8a7905b5210e65288431301330e37f8cad8c3a1c6a421c9a50a620d0427784970e8a1c7c62587230e021bfc06386150c66268c4d488cb1086266a652c745092e043444e8c8b135a1bf459f89a4994313bc5ca4c9b848e0052645c35f059232a4632873d073a0cc41998b591956091c5d6815302ae056c09d8563002a1154227849b04ba026401a449b893609e2639c3f71351126e0128ca0821b04340c0849b126e13cc2cc4c118c5a1c825f1c1d50dd517b61a6834111d9126e639810d0a62125c16a849b18222f8c4b6889712e2231c27980c718960cec1a6834111d6259c58485ec98a31c7c279898497c7126c086870309a21694468449b821a126c5f1896c8e9b032462545ed92e225ac544889709e6318c33c85d394461c8a24dc745092e30443a68c73021a14c438182b71736136c27989cd135e31444c2872d0682309464e886710e6155c2a38369151221dc403885d0fe21c7453182d70c2a02ec24d81dd0d9616ec2e989d50cf217b41f6806f004e05b43b4813098a313cc26f89d1056e1d1424b874d0a62322c47a88690e4a1c9c62889da99170d4c27989af1142273464582a5055a2bac6614c8b89e627344d78a8911421c0c6318679190f2bec4ea4803871a1e5c1a98803190d318e544824b0e7e09d41af8c6282c706c40b18cb098e7322c381810d12da31cc5254c8b821a1c7c639c4f309de274a608c10d12d2266c268c703047b13cc38f416982da09e409d8ba6821b06046088169021a134411e85a51185134629886bd0d6e1c0c2688869036a23aa11ec531047a327438f84f7118e0adc4648c6f89be13dc46c88bf069a03244348ca50e4a31463cb838d168d08f611e85a5118d08f616a823d18370aa418c4b09855a0a941b481b501162bac09b83350496097c544816d00220024076423d847a1694442423d847a1c7c435c4f70b4f316c460423d836a151c2ab8531092e1d142d385a9047a1e3c5848a350f2e1c7c26f84f711c6233c46c88c90e4e30941bf886a96130dec558871f09be13dc47188cf11b223243938c2510d7219c43b88750ee21c7434786930c2a09f446f45a991aa169627b871e847b151c0da85a706d216945758a350b5221ac1e383c9191608f420e486b9512092c39f83350662056c59081fb04dd169e23f886a8b4b0da40da85470b4a169c1e18aeb10d7016c650410d892e1d143a684d1021a21aa56dc6970f1121ae1898c5b121104363a284970e9a0434268c703194e2fc44b5889712e231ca086c745092e1d34298810d055233242688a45193a21ac38f88511132137c64d8c1a90d7043415684d1076e1d1424b8a450a621d341548cc9054a1c7c56d886b10a12b6e3cb873d18de166c584878c90d70adc3ee8727120221a61a680c918a113462988745092e1d3408682a919920ab4152829902920edc56d88510e3e137c268879718de11cc2cd878d199621ac4348c251959332e34788550d66316c30e8c8d0d2e2492268c4df09a1332662d891a95b7043415282ad076e0da42888745092e1d340878adb0116308c1e4871f09be26e407f858102a9200e3cb873d10062d3256dc149113e2b6a51ec581099d071e237846b0b6d04363a284970e9a14c40e3810d148a1aac51e83530e3e137c189885118363274656c899193532766128873100e1fc448080c914c5326e4c18c731319306e15b84df0a221f6c3e34a3d8e8a125c3a683c306261e5c42882b70fba306c43988070fe224041a68a3c98371c9c298874b069a24023eecc5b125104360e3810f02920da43ee810d113e229456dcc9b1512055c12583348fbb071c1898a350f2e21443ee871e90a3316c48647dd89be0c4c268c5110a620adc26887db90ce21dc3f988750e3a316c30a86270c3a247c4878929124a248c3968b5d01e23252268cc25106904363a284970e9a151c0e38a350b521f6c1b483130b3a1e5c288871f09be1f7456d810c82ab134436d84d6821b2a24086873f01ae05523eec3c707960f244dc841d02521342086c5111512092c39f83350662056c09b813b164209bc0128ba700662ce420e8425021a0fdc32147db80b232820e3c5110e8a125c3a682d50772071c3ed800b007e000c01e80ef02611f6e3a284970d5629145588aeb0f8e21cc40387f112020d3406482d914c60adc4b347c78a62309464e8997069a10a6393874a838f071c44b831310a1071e2ab871f09be1d1424b83b906f6144429887c7038e25ac4b8897512ce2ac43968c2512fe219c43b88750ee21c743478615145609f638a8c1a838f137c1bd8531092e1d1415b8cad10ce21cc43b88070fe61ff43f882f1176a1c7462d86150c4e1874214872d06820c8453182d7038e09f4065821903d61f7443287da885326244c1898d121e264c02e8428995b3094189883598b6243a40ec71507ee135a3e3c74507720e3456d8aea8d5710c421c856a877314443a6847f00b2328428e83b90b6d05a60c08c110f8e32e40b48599973624b20b4ccb90e8a125c63285670a620da466486bd0d6e1aec3818bf1112e25dc46380c71896128c1a0881d1042259c435883b071a20d443887ef0e46))) (q (q (ReplayFast.packedGroup 6 0xea452483a7030e06540c88c77134a2e6c26d84f309be16cc2d8899b13461de423c8ad709ae0acc37286e90922123c20684430262035c11c8235002a1df612481da835f0a1c44e899f133206bc04582ab19010eae3408679088506be1af8187031a05cc038825f00de2c8460a8336821b25a4381899f1332026408681af07521c7c3bf877d09b613cc27784df1336269459889a30b621c7423c86150c3a09f44d441af92d2043444e899f0e8a0eac0d781ab073e1e7a1d5c35f12d2043444e899f133202641d5839f00da30f40c080cf174e2d1458e43ab8e8a1e721d4c3ab010e0ea2355c47f0b610ee662d8910865731dc598410d821a32020c0c35f02e60cac137410d8e06026463b89a5166222744cf871f0e3a136c27985b30b72266c0ca805d08fe022c313829115a2269a04cc181021a02641dc89308acf0c2449843bf89ee2e521dec56f099d0ee61dc830712110ee618488c302b713dc6624099821a14c404c815b061223b41dc83bd077e159a2b5c4df09ee23622b3c745092e159c35583b9054a0ab418483530a620edc1648cab0ad6113c51c8b950f8e200c41e4a3989b6137c27b85b711b222145ad40ef800e03ba43ac5210a3a1e2a22ec45b08ba09d21dcc3090a6223b443a872706120ee43a284970a620d4c1648cab0ad6116c22e827903ba05a445f834d01921d2c53382de82d313dc0b44875861214c443a88ed8bda32744768a39119121d618483b90e8a125c35585670a620d4c1648cab0ad6116c22e8275048a1f1c53483c30f2e20f64718a89120d1f1e01f8041117a1c4c17f43b98a620e4c1c38b4d07721bf458443b9870e0e4c1bd8745092e1aac52285670a621f1c433886d10ee218443a881f169a1c9c37e8771187e15bc1dc8b9509b613cc26f84f711a2236445f805b0e320324349883d11bd0ee61c8838f070e32741dc4b4d993a265a584cc9d10692b662798b94946b15fc3c8415b813223bc064834d0a62056c51a88ca82b72b644888531021a0264477834d019217dc0ad8745092e1aac522856702d626b464e8c4b1302136c27984df05921cf44cd89a30afe04043c884d705fe0fdc149869e82d71c9c37e8b950e96137c43389a310ee040443a816b0e3a18bc4d34ad9821a026456c853111de2a261a68a39819228d627b8c4a8bef1c4c38c89ad13461c9c24384df02c72d843a5415b813223bc298815b13020ae4396886882b704341ce89ad18ca244437e871f0e3a13cc5b9899a813304340b1809902b60aa41db85f7146a11c42378a890f2e1e3251ac5570a620c2451a8797175928d66128873100e1fc453180c7119e230431a8c5b17021c0447188d914722d1a2fbc15b05520edc2fb847113122a243cb87130e7a1e224c1cb8113ed226608081548bef056c1db83691306227c2fb88989307056c15482a5055a0edc18483bf0aae125c16a808b1612260c5b3871314722d321dcc989189d056e1b48531077228d43cb830706122a240ad8bad984a21cc40387f114c6031c5b6c8e318ca2302544c9f718ca246a0adc5470a62314427b80c714f207745d68b671086056c44f8a8896cf265c632890e82b7056c0ee814910862d9c19a8a89191a098c0f28b6d13812eb613c826f175a272448a8c658c6a2e02628c8c9119e17de4218a8887730dec1b481b50a620ee415c872d06823094433887310ee201c3fe87f10646298c09980bb018e05b4036830911aa22142e043b9870e0da42a38531131222644c185c100da0ee446484f7018e29e40ee8279175a09ba1dcc387131222642e08393132e1bf424b87450772314204cc10d02c6267c4cc8a89013231920b5c6fd172a1c7426d84f309be1854312899b134632544d44099933e058c44e816b050e28dc08685310bee0aac04c89110c6a32a44c08c55184a136c26f88731346201c3f88a63017613dc4658101026132a61ce8c73970226b22fbc37b113a267c086853118f6022c4d6839b032a064439386fd1302309415c871f10ce136c27984df09ee21dc4cd89a31196217443a871902aa1c742fb8c7282d7058c4cf8999151204340b58c6598ca2604645c2c906be0972632c99f13322a242ab810d0a62309443988070fe2298c06388cb18ca26b43898a3918aa137c18589a3122215fc62d87910dfe1a5c4d44c558e3e30243918cc30e02269c31986351352268c4cd8c55122131960868c638dfa308e62d87b290870b2412ec73f04960cc20b5c163133e2664544810d0a620dec12e833b06be05ac4c082b90e5a3094433887310ee201c3fe87f10642298c16b8241018e077446582730cf2269c0f287b38616244212ec37b133e2664544889d0a8e14c412e8663175a19e44d38627170226b41ce8c7b130201b415c834104de07743d9425d913a267c4cc853118c6260415c872d06823094433887310ee201c3fe87f106420b5c12081dd04e1058e086884302c60aa412e88b1198e223212ec53119620a941568745092e32a404581a30b820da463282c919162d642b68c2319561b7c3678bad04ba32e42b184550be230245ca8a1a82c7210c1b4810d0a621d140b188b109de3294020803f05920e1c17f86d70e2631b43cd81530785058e421810d0a62058c658c20f194b0c1c1848ca5018e312c1a08cc5121d329666288c0893707f446e420f861232e20b4c0c714f1) (ReplayFast.packedGroup 6 0x17dc4cf889d013a312c64e84ef09be26044d289a3059229d4080828505fd0686077816b113a267c0d088cb09ee0cac39189a5146e0a8c3f9409d813a2b9a0d0c16b01de0274086889d133e1e7c0d0898101160b241af8b5907320a1436b812705fd03be086825f11de218c465853f193a03bc4c0425f84be26041a0872d057209cc0b5810d113a266404c832b134a1dfc46584f7018e1c8c16c871f0c2a1fac3f786bb10c220ec43688210e92129433183cf0baa269c2f9826704ca2e9c0b980ad02ed097e4cc8273133e02641af889d02d6097c0b9813705aa0eb4355808b05460c72355c2ab06390eb64cf889d02d602641af899904e6097c0b9810d191604fc22181770e8a20f439e89ad0f3a1bf41d689a517b2174611e899a875b1cf465089ac865f171c0ed427386562694139816b021a22744cf8099075a31ec19782ab119610360ad8910875b0a1c04c8745135a0eb45ca819509b61e742d9432f913a267c2068c7a84e705ac143810d113a267c1ce839b135a022c37e82ab077105ae139816b119613dc086889d133e218c477832f06561c7c39189a50df61bf438086ff0c2a28dc4d689a3135215fc112869b0f221b7c305432f82d6232c43188ef04e613dc086889d133e0cac38f89a50dfa06cc63d89ac84e705ac46580c709ee043444e899f1332026424b82d510c623bc139826113021cb41a08a630e461c7c3f587ef0c2a1aec37f8861107626a443688210e922f9c33183cf0baa269c5f7831c84c30b241af8c8b04721aac0388261088604fc19742398ba2135c11c4863818e13dc1a6853f189509ce1bd816b1196031c27b810d113a267c04c849705aa218c4c082b90e5a0d0453187230e3e1f9c3f587ef0d761bf443b8861107626b43fe886d104231ec190874917ce01b412086630baa18d413989a703fa2442431c39907360d7c04587d980da0604355c17702e600bc09d80ec82d705ac4c086ab0f3f0cac598879e8f4b18cc4cd41eb800207ac3d288630fb11e7e477853f19391aae19589a5021a1aac3bfcc230df61bf438086ff135a268c4d481010a0e15fc56b81550dd21b84303c60705fd1aae0b5832b134a043444e899f0132103463d8c63135910360418081075a103426d84f30f3e266c3bf86aa8fe718d4488440d8e4618d43d9432b821a13bc62a416b86560434164889d133e1034477834d0a7e03242fb8c4b09de137c4d289a314ea04041cc82ff06160a4c488816b135a1cf451a440d859222744cf835f166206ac2778b590e7a2e544d6432b821a0cac077c8ef0a7e03241a685f70592227404c84970e8a0b5462584db09e613bc26f899b134a268c08087f305fe0c2c488816b135a1cf42bf85b109a605543c8849107ee1034149822901de04c23f9c4ef134a22744cf839d07320e6c3ce879f01150cae1af810d113a267c4cc80990e8a1fcc4d28a39191603ec26b817302ee04dc09f883d08861cf4228879d065528e63f989a5021a22744cf80990e8a0e741cc839b135a1e7404586fd0f3e1c7a3f9c35f021a22744cf8999013214dc27787f301f6135c0b9813f0756217660489a68fe70d7c1cc839b011601b461e81810176077453c47bf8c721c82086c969021a23bc06482b7069a0b643f5886110da14fc381874f15fa1c7433185d5079e18544d385f303fa0ee2086c969021a09f2365c2ab0115135e1af807109ad08e61af823902ee05cc137813f0276195407684430046114405145d186be09c45e98279048e092c037801508862c8409d8741066509f6465823589ee2e6a086c969021a09f43818b9b09e6137c4cd89a30e3a316c313861d1222269c4d48235177d0ea643b87be84bf0d7c038825f00de0ea224cc99b0c662c72195c5b90b6a141c2c7427d856e1c0c195898118ee269451c8a4500e22e6c27984df1336268c13e8c2510ce21cc43b88070fe61fc438e8c5b14c6189c30e89110176269c4d4805d16722efc078821105e909f65cd84df134613cc4cd84db18ee26941a0872d056e1c0c44e899f1332127c24c8a630fce1fac43b886110ba21b4365871d18b61d242dd85d10c2a18744888663134e26a40fe827d177e0fdc38a85eb05261b4c51e808a948b260463b8b31134a1c0c04c8b9b09b613cc26f899b134629146128873100e1fc438e8c5b14c6187448880bb135201740b78b3907ee1c545cb8768948b137c4d184f3133626041a0872d056e1c0c24f849914c61f9c3f5887710c2217443686cb0e3a316c3a485bb0ba2185430e89110cc6269c4d481fd0bd62efc1fb82731876087410d865b04b128e663b8b31134a01b45cd84f3133611fc02c80a28f3f136c27985b908fe266a195c32b06be22744cf899901321d143cf80fb0f3a1cf441e8c3d02ee09b43bc483d86be033c06b80151642200e123833081f70d7c07d8803107a01c40378261075120f61af8caf02e5200e1af806d187a09d406780d719351e7e63b89a50e0602643cf4779847201c43bc479f913a267c4cc871f0e3a316c26d84f30c4e24442dc899b134e07f423c847f0ef30d7c07d823909af01bc13183a996420cd4198813f18cd08e61af8173168209ba07dc35f04f201b407d41af8e7e0cc207dc35f04f209c45e9806f048a091c1258b21011600542218137019e03ec24980b8821b04341438969113a267c4cc8099035e)) (q (ReplayFast.packedGroup 6 0x233c00a483d92d6005241dc999002920d64a88014905f26e400a482d938a0052414c8f30029209e4e080149043272400a481f922a0052407c9350029202e4d78014900b26c400a443d887a00521e4c3c900290f2e1e58014886710cc00a43c7878e00521e6c3cd00291ec640287b08fab20143ea4001905e0002403c82f10592006432880a8a3720ec28d47fd9076209a3f9c85b10b11ebe42d880e8a3720a428d40018f5e00023d8c7b1000103ce01c80f28fe31c3c5c747eb85922d623eec47116e102260448b1e8f770f345624037806e1eea3edc4ef14511f662728bda8f87153c601479f8e2a2dba3bfc6ff158d1de61c38c6c8e9b18f45f746ab891630a2351c50f17091a8630c8b788d3f0b245a7469d858a2c5a342c2bf16b9086601d821887b30f141ec457988ce15e21ebc3c507ad013601b804c88ef118c23b40f9807203e20d0c39d034117de2388b7e8bdb1bcc5ce45d58dde2e8a1f6c3c707d9018e01e806280bf00f402f4061807a0182032c03d00c9120e2358482890311ac2404109807e0422083c03f020d042e01f810a845701041154229808208a22d0c4710d3d089e02082268b1f32cc516458d88de163224ac3cb09290fbe1e383ee87e30f1c1f8458b88e21a7226bc4710d41129e23886a2893711bc2c743fd88de162a1fdc3c907f90fe61e483f887630f241fd4261851e31120b5c157175503be01f8a9480af03bc04c805702d609821c8cc190e95098613084db09de137c480853f193a23b44c7898d071e265c3938181056e0c244b3438f8f2e15fc2d942618bda0ec4480416b81de0d4c0b58261070e0f0c183839109ee32e44608797071d0e461c8843f869a0ec629f874c8723015c480426182d6015c077826109ee32e445f88c70a7e0adc637426180ae0982107c71507ee18220b5c0ef0612015c107816b0e4e098426d84f309be0e44475897512da0d3429f80c903021d2c364886d10c2207c38e8c5b094e1854515890d079e0eae1fb8c1e87231c9c15b818112010986107871e80fb1f0c03e420f8d7a1adc38188eb030314fc434416b81de1c7c27783130fba327c3cb8cbc80af015c077816b030211c4237846d11aa13dc5ca871f0e4627dc37d86ff0c2a0e4c3c889ef0dbe18220d0c7130e7a1e420c0c16b00ae03bc1b48099092e0b540c081a1041e0f0c3cb830704c213dc5b6438f98ca238a130c16b01de0da416a84970132015c0c0820f060e06841e187970e3e1bf46628928841f0da41c783910b8201b40b98177015a03b40a38007005e11041d541a1830205ac02b80ef041e1c7c1838261068206840638c530e4614dc31a89208343068446d4261931e068629b8ca4830305ac02b80ef06d2026424b82d5070e098416480110012233c07684f702ee01b45ac873d172a27220b5c05702d625c411a88d482d7015c0778369013206040d0816b118e259c27b80c705721cb41a08b9514c625fc3f3879710ee0f0c3fe837b15620c8c036813302e505ae02b870302d608e64358b9a82d70adc38181a10302015c0778369013208e41e18797173613dc47188c90e4e0d041bf816b0762198c3358a6311ba1f9c0fe887704e21ff41208b6a84730da424b82d504722ac41cb839500da05cc0bb80ad028e03b4220800703f60eaa11cc37b056e1c0c1b48b9b09ee238c464872702d60ec453187e70e3a21dc3528ab68343060402b80ef06d2026424b82d503420f0c3cb831917e2125c38f871d09ee233c11c86270935060602b80ef013232e40c08b9b1972231c4bb8967018e14dc1a08c530e3d0eae12c826e8303125c16a81a10756125c16a896b118e25dc11c80c703010eae65c8b9a83430da43ec8aea81f72fac4e6405781de026402b80fb061225c207dc46b08de31dc5cd89e709b616c202bc0ef061203bc1b4809900ae0f0c18986850f2e2fc407d885107562fc415b871f106a06841bf87dc83431cb41d881a087572fc41d58bf110a10eae331871f09b613cc26f83ab02d620d21d5c2b7132e276c39683410fb61d220b5c37f087d03ee07d877f09b613cc26f85f702d625ac4b6897509ae17540b981770dc21b5c296812b024a134c35583ab160a168422b8643084905ae5f88abb09ae1de40b9813b163a18d40b545f780da17dc0b9845108fe04fc4d786aa8eff2fc438f46ab98ce1752342c0ef062632fa2fbc06d187a127e09580a281f7127c07d45d5907a135c0bb449f92d6317448a418183ba043202bc0ef06d202641bd818115622fc4189849f00ae0ae439685d503430d0439682b914c61f9c43b87fd06460c84099824102e209c406781a080af015c0c08ab106262fc441a45d587621c7a24fc31303022ac45f8805706f60da43318835087f0ae439683410e9221cc40387f10e3e298c1d8c3410176127c0b883ad984a04cc43983230657201c40042738c4e2c72133c7450f35060602b837b06d2020c040806d187a0ec40b980bb019e04cc0a385290302099c3cb812d0b65099e4bb898f056e1cb41a08a63064609963f3825f90ee1ff20c0c53709de312c1a08b9b12cd015e1b48745071a2bac5f8806d187a06040b980cf01ae28ec02b806d0302068662d816b921a245458e8ba70c4e248a086c53709de29e202bc057188607f42288015087e1a12077c16b021a03bc0d088ef10c6232c064834d0a7e) (ReplayFast.packedGroup 6 0x14e45998aa30b291ff63fe85e889432a8c2504b5b891212d2570cae10bb5213e2e486ea909b152425c484b87c62e1a408c1e516b51ff601983ec8d6711d431b86b28d831cd42a487628bf7212c2fd44c58bf6213c42687fd10f613143608ca482370bd4408811a99d7031c51340f38fae03ca674c7330d11177e06385de99cf02bc3754ce5951a2afa671c1f5040e28ca670c5c30c1d337e078856f13613376319898499b71ba425c4cd98a0212ea66bc4bd0bce1d9a66ac50f0975334610085ee96470a2c6684019802e00645914803859e200a669c2d102760cca668c1d304a9177e0f285df0d8e1b14591cb2305b5177e0f285de999f06140834ccd897200c41f74ccb8a8615f42d94cc9913e115453c4c2d818230b2660c6c30ee132fe38c8101154132ce16582cd078d32c62768720995f1bcc1f08ca90bdd32ae2bf8a8299531b4437284ba95371b84267486f8ede2a6c3574833906619cc529886f0e91329638385730edd328633581e5193b1d2453382d6906719cc5a747d58526089a09ac1350faa10ba411c8330b25044624384e10a6e1d1c433886d10e2208c5af8839094604440638964985308244074c1d8206124458244c78f2e30a2088c537090e1c1c2b98c1d098e04442ca4c9b89e2307264ac2bf06fe2ef45468b2091e318d44784b0d89260b1c3754a7193a60fdc50242ad855a29c2478c8f116192fe618088c691e33054478872309b613ec27689fb13f20e3c5fc48f1982a2682443c88711e21f02622c57f1889323638b85cb0446182a586c8d711aa2214391871d09b613cc65c856b0df61bf438186ff11a2238c46388df161a15fc26785b102aa1b8423f810518f63302637c341129d31b61bf87708f5b13f44e745418f5a1502633c73b0fc92ed63818bf10f2e25da44acbb51129318e23184690d5d31562e1863b0bd531464f489bf11661f02627c393168d311628285b2987b123c3754b9f8de22e7a61dc6fd0e352d4e38a8b5295770bc455d82f2985315fc2da4c238b8e17c260fc06f0069305627b872298071ac4347866090b327cc0098009002221625fccb81140521a64ef8868958b1cd439988d500122b125f7c36711952f6e1b3898097b31ccc39a8b0897a71c0c4a54bad8c6a1c6a562c8d50e661cd45624bab86ce0dcc4774abd85d60b0418d45d98bb21e543cc8a148bb32af44d6428387960f343754281853a0a04141822f0bb21ac21b8c36706e224c2252c9f50f2a2672224c4a30892129258bc7150c762c5a5d3c9650f2a253a5d1c67f0dda1d9a5cec94f0f3225725c7c46908ce1dba40fc91b103d2e16347860a903f00240098011103d2dfe1b688e48ccb1a4c382876e8b7f19942df85dc96e70f7431d85e8953b18843498a9c96e300ac1064b6f8a0a133a5b6c1330ade14ba5b3ca9b0d612d8639986770ecd21a60048868908f0dcc3b145df8bbe21244238a8514ca0b6c3648be68fcb267c3f24b5d8c2627ba414c00910512d6e2de861b0bb92d6633e86771613255c5844b4f83c617725a6c0f102352d1632785a0968325c40098009002220f259ccae10d612cce27880c30a72128a590c72f157d2c7e304860f0526135a58bc3f70b862efc304829309ae089c32781cb0bd520963b7882509892b8e14f866d08ea2b8a55fc7050d261dc22bbc1d10dd515c60048abe823f15c42bb87c081e7012c31b82308093047c08c804901e52b9e0048ae69613004c008800910691f960098011001220ea326ca8d0ee1090e06382d88003193400087e504852b9e0088013101d2b7e37284ce95a32a643b84ac5802600444284abf8026004455f4829802600444144869802621a255dc215042603ca55bc70905e12a5638786970c112a26507862f12412a1e1af806d04dd29e636786e1097129d6095823e846f08dc0984a458d2e17243304a3d8da22cca0d7c247035e004a12ec2d104ba004251dc9e709f623524e3c9c713cd28e623f80a2946b2144276882e945b238c27d8a149457005427d8850945328bc50284ed11b5289e15b888905b228fc3fa49c98e8214ba4e3c4e513c527164b684fd118d270647184fd13b526f64de8a8711a126f627484fd11b126e64da88db09fa274a4dac4fb09f223424d8c15509a61c541d849af8de61714375499985a20b3c21e496b8de6289a4a8c0d117f124d609f87410ef10aee15d82bd0f512456479845d04ea116425e48f388b6115c25e48ed8dfa16ac1118820873704dc1cd8334919f0b241ce88b98e7a0cc2458c73d15bd0a961a982a5055a2292454c6f30be12296575808b026e0cd2435c5230e8221ac451c2cf066d227e36786e10975224636a86e90979222615b82f290ef0adc178486b8e8210f40a082d1066d183630686d90c2105060a0843c90d3004442d4865878e12f23f8c63d0fe11fae1af87ea90c713e452548618c722f02044c08501110056458801490b322ec42c4851910a214241ec897107920ee44e883a906b224c41a485b915226d2417c8ad105d20b645c882c905322244144827916a209a410c8bd1041207e446881e901f2244407480b9142202a355c7350d551a76378869c888722942214805914620121e4c04307910fee23683fa87f311b41fc43b188da0ec2221c89f0885004e00984428013002422140118022110a00ac9bd002921664e3801490a3)))) (q (q (q (ReplayFast.packedGroup 6 0x22e42d5871c950f0d7c00680070542091c1488d43059e217c04e8a8704de07746078d4b86f6352c1ce891113521a544d54d4b86f626ac6a589ac9a9f1cdc6a6c6ef1559352e4d48bab8e4e2afc43c88410d4e269a34ac94f134e25a45d586949a93285c4b08c1712f5350e0fa839f04ed20560fa868110290ebe123800d000e0a841af817311461574009439f8cf2350a148c247001a001c150835f059e01c4036801315d60e7c2e688a30e7e06343f583af05220a541368660950f091c006800705420d7c16781ed18862a1c03880130b9a228c1488d47831a022a6a2c00d000e0a841af87370abe1d9c341c6830cf6004a42fc1f310bd350e3408012977b0a1c6a14621977a18ac3108a16977b248c30b892497570adc5d58bbc9a870a941d74157896a055c25d4d419146004a69fc62b0c6e275269ec66b0bc134ee1ed855d096934e60e581d304422a1c4524d3787c6038c25d4d358ec2116c3b14d338d6e1d22698c17102ea024c0394ab786fe2ada5bfc921124e14e45bf4b3d8a92156c5a042a186be04fc3a0899916790a7606384a2823f0a8414e811e9a5f18d4696cac10bba1ae462d48b9871a22e2695c38906692ce63498b389a5315643a887629a4f0fac4484d25840a217a691ca530d41348612888a29a3f07dc1754d1d80de09e2127c389049e0cc243dca4d14be21ea451c73f1145346e2ae854b16813466122826e99ef1d0409f8332989b06c403581768f93124462640f989f62e5203ec07d0f9203e2620c2cf0b9607b46204cbf897233dc65f4cd789122a0c5518193197e00140834bab8ff621225c2c21117092dee39f865506712b8e3798ca90bd11a463da86ef0a921d7a0f1c1e30d21187e368861e95531c645bd468d89122aa2343c46d08e21832318c687086e1a3208ec63102392a4e38a8a9285bb2eac16e46918c6e2b8a109c4690d2100ee01d8212953b1bb466b401981960062412c70515391c1e3838824823f119c08f461f8dca187a354c6f70d511a563108694910f23dc44348a586aa22920d7c2cf035d2dee2848b7a89c718f427145418c761502616c2b918591fc63ca87f095531bbc5544b738b862dca156c36905592546248895091db23b45f84089810202225b0c6ed16c1291639c8a44952b172454a4ae792762b9a2b8c9890ae1180e020860287f7010c1fd43b180860ec2410c9f70012208251cc06d1471345e12283308faf1f5c16b4d1584960cda689c09b00bd34461f084ba9a1f027c2114d0d8cf61d82685c6630e9d34262a1854f002520864fb801300222082683c44d0905341610f871719c1340e32085e89a03038c069883499ff13ec38d4ce18c7a338267ec6770ec10fe602183f88c3f12d425c803101560f321fac61f0d260fd267dc5cb0436182a1f6c03107d933e6393876e85bb0cec4a788ef05ba07a41ba89308bf717ec3574cf78aba152c0044845897612e41e785310bb621143a74cbf897612e422a83ee95d31b9425e4aa5954a258c19e8946954b0d041a2892a831719c45bb40b38166062a54fc66b0a6e1ac454f874695270fdc1078a93099d21fe061853f15d2128a41cc0c30a7e058a356c3f708411aa625c84b501aa0f1a353c66b0d41164e39385730b26329435486a71549164e43c887f14be20e43a386ad0b2532ae4ac895d12b6257c33581108fa70b1c41d44e788e211bc3c341178fa6045a26ec4dd195627ec27389f8995713c42708a0489bb235c46d84dd11b1062e0c58108881f182c2078612991f036c28784b6955313fc5544c3f8afa1cec3c546038c060ec261ec2cb0791177e53888db13f6248450784f589ea18c42ef48f98192030446b46cb850e1b2a414c34d1355205e393881689c7170c10181f10792183a262c8f910511286250859287eb0fd438384e30ae6131435f86c51049211e37888468c231c5431f83f70c210a46146829103b5306633f8aaa98271cec3888c3c97e711b423784710e22323c26c4b7988be2fca523c013148d2d5e24980ad0a5d2a06008800901d1291e008800908860b4c141487b98321d1a42fc6f706de29ca3e5c85f05b600743e5485f83ca0af405e82da906f040438c85031541202629d834d018213ec62547f789f61c7a3e8c4f30e351ebe38787ae8a6b14d45bc47cf8c5e2f023e5c85f10120f5a3d7c69b072a1e223d3c3f719551db63778a468e5318bc38e46698b86192e37685e88aeb06c42ba45978466107a2bac1a3011515062e18bbf0faa083a28ac6ed0ec513ae1fb8cbe88eb1bcc5ab44018dfe189438e4139827214ba1c2c7290cd21d22140c4e101ee0adc0638a810485085615b87090e4e03dc6098a270fea1fdc0608a5f10f62ddc3a58c3f0ee21454225864b0a81067e0418060823b03dc02584eb08ea067c08e87cb0fa21f3c52c8bff0f5e1fcc41b8c1308021abc2cb82810eda15d41c2419f833e0a8408e86b50fe61f42109c21504261e9a67ac193020d06461e784b482ab15fc26781550dc2124408381910f152d9e5b387708c9b1c24307860904221a3c326887699e72a6455f4cf18db612ea5bcc72b0e951a5633581e516f1177e1e885de8d231a5434887c0954f2a9c3a54cef818e314a676c48912d52a963a38aa50b25301630b87050d263012599c2cb0e2e088c17f459788ea165a551c4d5099e064c05581068b2b) (ReplayFast.packedGroup 6 0x350c37c804707ee184c3ee86e115520c72023c04700920b3c12385cb0446076c0f9871706be0e6c0a78291001a001c150800f092a1bac08e8399065a022c0ba81ab01d904760078b33024e0422024c247001a001c150835f08ba054c6a04047848e0a441af82750e2e088c2e583af0e8a053c00680070542011c22e804900261cfc32787eb191a184c08e8411147104761af800d000e0a8412382911a86303c023845d002609d432786471919033602c8a38808f0d7c00680070542091c16785cb0446076c0f98c0f052209d438b839b119e053c6a1800f02e605dc076804707320cb404587dd191a184c09586470816028a023c125166500ee0a78291048e003400382a106be003c152826f03e6011c01d8387061206bc076845d02ed00ee123829106be00340a783af181e0a9413781f3008e00ec48e8057121500ee167824705220d7c00680070542350c0a783af054a09bc0f98047117213740068c5d00ae25ca00ec0cd056e18ac05d81770a6209bc0ee82750cc61d1c0ab886d0fea215443c8ac118c634f45a483c5003a1ae43328abb05e6238c053877302fe00ea066c2b70c5602ec0b6813302ee14c413781dd04ea198c0a4810f0e8e055c43688710fea21545608c631a7a2d241e2801d0d721b14332889505e6029c06687b100760f4c0bf851b085d0446023800d029e001c007824706be0a44152826f03e60a841d78745009205dc07682cf117209d408884510f360f0c24f8aea8223011c006814f000e003c123835f05220a9413781f305420ebc3a2804902ee03b418482cf1172303c2b6858d0b96350c00981af0e7e2bac09580a309021be40968125103a125437586fb0222047413dc91d0c5e27f2088c111023b2cfc02b895c82232c744b9404988ba158a023c35f001a001c1508247054a303c148826f03e607746a1814f04ea198c69c82cf0ada22e41d7831f0386065c0da81ad0aea163413d8389052e200c0d783350d1e1b8436b8725088a012405982ff008d01262608049141e257449085df0c560442024c26f03ba09d4331811d123a242c02488c0823b09bc0ee82750cc6047444188dd11c6235c466862b0a6e2a7c3a3886710da2a6456085bf1692047c35c876e823b047426ec95f0826259208ec0491406104c4fe41118e46136c2674049818e14dc278874710e621b45428b5f0fc5011e26e862910ae012402389fd11ba04445034049923a2304088891e808f011c47188d911ae18ac29b8593153d011e02389b3114e280c4ee897313f218ac15b811d194a220443c8a8510821f2c69e4047818e04443f489b7008e012242bc4dd141e24844fd897711b6281406380f7182e1f3653f8118809314dc088887b13c225d43e680488c5332ac46243f192b219ac003895307e218a40098ac10e7e215c6014b67919e18ac335873f108619841bd868f135a1ac4393885516ce210462f4bbd848e0a441af8275001a001c1508013035e29145de43f192b219ac1f8895308c218a42988af8967318ac59c88109a7f116c0b946658d8e1ae417843bd94b62a64602866507e60ef2623c73f0e7a135a5dacc470ee5298614484d6875f0d7c00680070542091c1488d43059e0ebc45c89a7075e0b3c123835f119e22e435ac627188111ce13a826f0cc6077435a823108e629821d7c3af06be003400382a1048e0a446a189ad0d97269c341c62717010ebe1af800d000e0a8412382911a860a9462182750d0628645108413124d053e14883af181e1b2c31a8b81075e303c14886cb059e0d7c123814f0c6a2ed44d688cf18832c744b44bb591720e1c48acbf10e39055e51f8a5f182e1d1c05d853102ed053e148835f001a001c1508247100606bc19a86cf0dc21cf40a781cb04ee115c0ab84db000e003c476871e882718bc5c0414f859e217c1af800d000e0a8412382911a860ebc2e581af0aba200c37086cf066a303c0a7891501b62ed20a7c35f066a04dc152814f02ee036c18e414f8dae1b8436785f7029e182c53c84bd0826191a148c00d000e0a841af8071052206ba607c21b18811b2e167835f001a001c15082471a86248c31386cb150f2e0449446cb917224421d7c247001a001c150835f075e06bc19a8071026e2a1c1558b3506be003400382a1075e06bc0388247066a04dc1558a8710061b3c370891501b6053c3658910966b0a9448842ab801a310c1558b34950f0b3c42f835f075e200c36786df001a001c15081af102a091c19a8a8701b608b45dac14f0d960c725a4c27504de198c0ee85dc8d970b3c42f86cb06312a1e2ae873d0dc21b3c53c84bd09b60f6c69f85ab0e351b2e123835f066a04dc0068007054206bc03888030dae1b8436782cf181a0f0c13a826f1692115c0e5815705fe13fc05943af85222a1c1d786cb06be003400382a1048e350c167885f181e09bc0ee86211a960e1c45c879b0b2235145da8c5a9a8b2c744864c0f875e0d7c00680070542091c1488d43150e0b3c42f82a51aaa352a543c6ef1a890ebe148835f001a310c155809d050e351c1d746cb85220d7c0068d4f150e0ebc0c68c0f0d96310a607c2cf10be0a441af800d000e0a841238d43181e077413782a51aab24446a9c94f03ca269a607c2cf10be0a441af800d000e0a841238d4306be353c6078d4a9aa31a544d44bab975626b2607c62106be)) (q (ReplayFast.packedGroup 6 0x1e6409540ed8b220c3c51d40d9933e27cc31a8439087611bc218847101b215c4076898281b318d44c1828512e20adc06c899f13e608b43ca873109ce047c36689ef19262aac3fa8663147e21044088bc713d6306449d40d9850a25c44cf89f30c6a0d9c1ab836b12ae262449d829f03c22f1c3f68bff045e2e0410b82b313ee27bc38780d8850b27cc14a86e10dae1cc44fb828505ee278c1e283af13cd0f1614289f3052a1cc44fb86fd07890ebe37e863509ca1c6a17bc46d08de0bda142c63505090a5631a83af052a0a1614288d4852b1c5c4f783d3052a330a1e9c6fb07890ebe1d788d513e6267c06c89f70dfa18d41e283d1852a1c8a1e2c99f13e618d43cc8c33038d0ebe31a8285850a1c8a1d4c48901be12ea18ec9c70e220c721cdc1f704120d6624683ca83a7074c113431d93ce11b423784db138e13bc54189de8637078416f4295852a28ea17ecadf0c250bde08084d885df07ec68e42b38dae1b7c23684710422085c5ae42ab88da11c436f86d70c250a9615f8ab6854311b423787150a062a0a142c46d08de136c27684f705090a56236846f09b60a520abc46d08de11c437d86fd0dfe1c0c38089f713de25c44f1878d02ae2fcc36f82fd0c2504ae2d781c70aa204aa14cc9e302ab1c440aa429188de11c4148429789b613b44e381c711a90a5644c89c6838f06e40e3422984520bfa148c3930f190a164f189df0e322a0a13bc6ff0e0627bc10f89708457186438e41c387c2106a0d7cd230fd9055e38984e68257277c27b88d4823f1c3c27340ed871a1e543c640d98f2a139a066c1f103da1a22023c295094d0076024835f001a001c15082470522350c00e88cf07360aac3108a8708022e0450f401d803a10dc1d7814f06be003400382a1048e0a446a182cf001e011c15288b9188609d4137845d0cc611440ee81f30b1603641bd8aeb0362028c0bb80bb01da0164066811f12f1033606686210256257c50b82b705b60bbc3f3412b825625844b286930d421c2c3938ad1107d04ae60b87e70fda29645298cb50bc227fc1e889d681b3091c1af8291001a0a9413781f30396007413a845108ba053c003800f052e22942ba80a302ee04ac07640cd9252248c48e8925121a242c39387050b7a1a8415b883f10922b041d48a8510da1d1c24e8af4808f00741af800d048e0a4402380cd01b202740ab81ed055609dc09b8d3e82af011c48840d998862442066c04706be091c1488335026e0332023c22d06be091c14882cf008e07cc137815703b61b441ac80d90635055e142822a808f0d7c00680070542091c1488d4302ae0d7c00680070542091c1488d43075e011c13a8663045a18844d389a912d2354435085bd042e1c2c1bd883f1006296c39e85fd0d2626b2023c35f001a001c15082470522350c1d782990566011c401873d134e26a44d6866b1671011e1bd8d50803b0ebc1af800d000e0a8412382911a86004c0d785cd0e7e0dec00e827704ea19840f982a5050e070c02384a7119e3542159c95f12c2252c3358a30808f0074123835f001a001c1508013114604dc0238bbc8387091c1af800d000e0a8400988a3026e0a4400e8275054a03361558910803b0d7c1488247001a001c1508013114604dc15581af06f60ebc6a182cf003a248c48882a5117200ec1378929124a0774066401d8522091c1af800d003a07cc13782a5059e091c00680070542004c2e6801d03e6076c1af81af05f2320a00ec35f0522091c00680070542004c45181370556070c6a181570039070e1af800d000e0a8412382911a861884315803b134d055e1af81dd04de0a946a9401d86be003400382a1035e0dec1d782470522350c00e804913522eac4678694803b003400382a10026198c1af8291048e06bc1bd8649075e053c6a182cf03860a9445c803b070e0074575411f92f625fc066c6a70e4e33cc41f401d803a257c4bc8a17143632d43938ce4803b06c4046801d0d422d242f089ed12f625844ff89c3116e287c36386b90d7e0f541e983d113ae055c3fa87e110aa21e455d84730ee6237c08f80cd1421007641f8a99003a25841598964803b2124542883f05de25ec50f8d490e4e0072177ca9914b232d44bf82b38e4e2afa134c2f70d7a0bba08ec7ed1486294c4368bb280930d7c00680070542091c1488d430076269c024804712d202863158b1c809300ec6078910808f303c0068247008e2cd41af8247001a001c15082911a8600ec4d383af0e8a053c1af800d000e0a8412382911a860b3c2e5822303b607cc38b804704d21be4024829903ba233c01d800f16ce19ac315801314c23234309840707ee102c23084950a621bac39287471a5a21b2024c35f048e0e6c0068047059e172c11181db04d20a640a7800705420a446a181f303ba1c5c467803b181e0ebc3a2879d0df2191c646860f051229842fb83f90566311c21b80a10dd6132c26485b70ac605dc05d8049023a2d9c488411d93fa0434507404992be242c4b2862b0e4e0fc2023c2cf048e172c11181db03e60d7c467803b181e003400382a10522350c13a804700920fe43238c8d0fba311c14a8b3302020c72024c047048e0a441af800d000e0a842e58223181e350c38b86470c1d011e1af800d000e0a8412382cf0b96088c0ed81f3181e0a4413a8717119e00ec1d78745029e) (ReplayFast.packedGroup 6 0x2156545833b06922b4c4a442858b56170c3808a0d17e21bec282863b177e0fdc60e8b1f11da19dc14241c38aa2122427f86eb03862d6a420c36d1a511fae29f834d18611e9e40489008a4f198c1b58764852f00440048013002909ee0ad87030e021bfc35686fd021e1e9c29386e30d9e1cc439c873b052e27ec4fc89ff12e6280443484fb10120e4c47d87c70e462d8c13d89cf177e2dcc1128cb7092a23c214bc7a70a4e1cc437f884110aa0a5c43886ff0f4e149c398884110aa0a5c3f5485590aa287214bc7a70a4e1cec42087310dc21c0408786a7140a0a5c4dc8b6313a50a5e31d82970a020fdc64b8568908321043d385270e7a1af443d86a7141e2a244c781e511070d0416b87ed14a6104243dc8410f4e149c39887ea90af002410545278a4e1a9c4fd48559422202448145278a4e215442b88718d6e1af435388ff141e0d34650485790aa149c3d387030dfe1ab408786b70d7a1a9c5088977141e2a241c984110cd632841488ac106760d041a580bb10da263c4a088610e8e1c8c669811113a614c426d86951455215629386ff021e21043538a1111fe0d3431a88438e4619244dc48418e021bfc08786a71422281434389b91989206e1f583e71023110c3f1c01100260f1a293c7a70fc6149c3f5ca1314321fa63178b8a8a4f1ab435c86bd0dde1ec435388ff141e2a2406081e505b61fb452982770bba198c29347e38f4e1f8c3538a128fc71c0c38086ff0d5a1bec35387950fc21bcc5088a0512ee170c244839315e21bac3c58697059a0b2c2c2800900291f86379855b0faf19f458547cb8d2e2bc23d8c79516511e9e37e810f145a3312208c6b908211e762e386ea8f370f9c34085f287ab15741ea46ad8d5a24423a1c701123e1bec5888b6e8d5b1c0437f86ad0bfa1bec66284db09ee13f44d489a313421e9c4cd41618f260582385c50518f1047608e82d682c31bbc398857f091213fc2a8868d15ae0c743b185b30156058407446f98a0a154467646c5815603a2356c9a512221a9e27d8cc48d2b0f8c25b465f8e7a197a343c4890de60f8431d850107ee108420d8d371a251996009880a8cbf0b2437546498d6e1af431d85c30bda11d40ee86631939191e37f89a88c531c044d145fd8dfa26b22fbc03f008613522e0c9270b8227622efc6b70d7a32822e0ca1909ea28022dfc7b5155916a64fd855911f5165e50a8559120d164e2a688688b17170c0fe85ee8aeb02cc19945718396089a2b6c36b1259158e2ad87e48a4f284c4a0836b1555146e2448cd709a913c667a84ce88770dac21d44e78cbe076a26ec55301b3122414b401d81b20072024c0d9009100ee06c803a8223036408844cb81b232fa153c0d9054d0e7e06c839e89930364684414f81b2053a24fc0d91501127606c8a46892b03642ba400981b20022008c0d90021120606c8c0c88f70364452401381b2004a239c0d90b81027606c809c88e3036463d446f81b22ac2236c0d914d111ae06c87ea88bb0364575408b81b2022a222c0d9146d10ee35c86bd0ec22b4c3318a1b03ca18ac1efca5705ad015602a83df0d5910e64a4843186962882217c16d02ee148c0a3441183ca19ac2ee440b921a25e44b983f1818e0a421f4c9ab069624c2028c05107be11ec21243d581c60fa425b43d3905223ba12ec0d910860974004828287a318fc1fb8b88875f0d846a7431d896a00c425c42f78b862d8458f42b38a4e1baa150c6b90d7a12d415084b88557206c16b42a181760f3c57642998682328214bc50112d508c614f823085231ae435e81e50c5619ac52b82da84ef1ae413b428587ca19a213bc66d0c562d3a118c6bd0fae08c20e1c4b9006232ca0abc3e1096d03ee2af85490ab6131206cc0fb01b227cc0ab86fd13ee1e544cf40fb81f60acc4ef40fb81b227cc07d82850f32267a07dc1c3147603ec0e18a3b04ed070e148846d08de070c4f18a8305421c444f7812b13ed070e14889e709ca30dc4f581c301f50a4626d829111aa143c07d42918522278c2808c0b13990a4608784db0982144c13bc2770e350a1606c89f308d611bc2a883d10b5d09de30e862713de0bdc4f541c780660fba0d0c34914a103660e381a113ee267c06c846f08e21bec13b86ff0e0627bc4b882ab0509071e0e381a113ee330c38d89ef0c4e1c3c1d789ea838f06844fb899f08da136c18e8797038e0a4414b8298875f03642368471075d0efe319871c8343267c06c831311aa06841df89de875f170c31e8608834323541d781a10386273431983d283870364236846b0c82070a1e9c6fd09fa1c6a0d0c76b0e8a06843cd86fd07a3136c28580fa878b0aa402b43af8d0627aa0d0c1a10dfa0ace4cf80d9062616a20d0c9df0566278c34189eb03421c5409589ee83431bf40d0871c85671bf414b82b3075e27ba17bc0d90c7a1a1c236846b05ed0ebe06c846d08d61c6c61b86150c6627ac34389cd05ef0f842cb85ec8567330c14bc4c1052e267a14ac0f719d5036606c891a834311b423886150c3a31644f7412b8c3a2e0206cc12b0342267c14a80d90e8a18d421c843b0e860a443cb83d0852b267c237847118b61bec37e89f7050b0e4c3c842178dea2fd20d0c63508de11c45c089f7034204ae62e8970823f19c43a440ed8dee29ca06cc9f3133e03644ab8cc508d611bc26d80ed13ce))) (q (q (ReplayFast.packedGroup 6 0x12f2205ca4b13350ab631e85c316020ab437543f18ab60a5a16dc6330c4e2752156c21f016a338214ccbf10bfa0a46183804a84f712242808d3a82c3124437540b5859a30f2025c6fd0d5a012c49487010e06247c4868393016a1e5c2bf8b470dc21d0c083cc0b122d02d6025892109f602d448e8161020d070e071855d189902d60258921016a202447284fb0dfa24a43568703121a0e4c35d86b70d7a031c0868537193607746188b5f06760d041a5886d121e24243a3873d05921de409b869f0cc61f1c156808a82c3012c37f89250e02247c49080b51012239408786870096245c49084fb149502d6025892109f602d4083cc09124502d602586ad0dfa24a4381890d0dfe24944938795020a1c0448f86fb07261cc43c58585103e248427d86ed0fc234d448e833b16fe33ba025c6ad0df609ec0b0804b016a1e5c08386ff0e0602640e18393194e25ec4b9857f0a8608c611887390d2e1e1a0e1c0990f2e1adc35e86fb187e070c2bf8b470e7a1ce4118829913f908c62a784ff0992002400883c91505070e38081c313f1041e356827b016a1e5c0258161020e0e4c1ca8703194e225c2bf846d0b6613fc20541078d5a09ec05a87970096058437e810f0d6e1af437f8703020e08c42bf8b470f1a1b8c39e82db0522031c14cc29913150a4608786fd0d5a09ec0b0804b016a1bfc38181070f2e08c42bf878d168e1b8c14882db942e25e434d87c7098d08c63808a0707e227e2083c7970df630fc08782d5038615fc5a3848909fe1e3439c838f0bee29e40da8107093d070e38086ff0f2e1bec61f8ca71412281c08282850522030447e81b5087221844e841078dc215fc3cb84ff053a041c34d846c820b1ce43e540b58096058413d86ad0dfa286c08280b50aa6241c0608290816b1bf431781e517e21af405a83871106265a082c6fd0096286c0b083f1140502d637e8701141a16ac37d84ff016a04145cb83f7021e1bf44e08b82820b1bf441086fd0e02283427f8291017612dc43083db13b502d631781e505221bf45f886b90d7a02ec06084b7120e0f3c1188b648097058413d86ad03861e5c38180b50e721cec025878307260e5c1ca8ca7112e2d04045846d053a11f44b980990b69012e0e180b50e761ce437086cf0dc61c0c37f816104f61ab437e810f05aa1bec21d804b01320b6c43489ff12e61f1c3cb857f0f1a1a6c23681050c6a2c6c2db42db8a9e154c27f881b093e12ea025c6ad04f6070c3cb843b0afe1e3405a873b0e721cf437086cf0dc61c0c37f81610dfa043c37d84f50a4e031c27b82db00961a6c26e87c70b81012e2bf87971206264c0da8a63188a1fbc1d889d71796012a2e0c4f50f2e15fc3c6869b098d149e27a87970afe1e344ff897310d21a6c3e3810508da16d227ac4ff10362d6a21dc1c3016a1cec39c870102c209ec142843b013213d221dc1610e02070c05a873b0e721b8436786ad04f6043c21d89f9018e13dc16d88fd036a23c221dc81b096a136c66240b58e061ab413d81c30f2e058408782d50df610ec04c8527168e0e4c05a45278e02215427ac54f13f1137644b84c788da23c221dc6ad04f6070c0ad8703021e0b5437d843b0726329c05ac973091202d221dc7010dfe1e5c37e86fb168e1e2c3c48ca7141221544fc85830d360f9c31a86f3163612d421d86e90f8e11b2025c04b169a1362083c4cf0b5e11e41d840b589fe15fc56b85f70de61e5c5a38393072e0e341ca810708da02d41c78ccb135e153c24e443b8a9e16e425a847d0dd21f1c04544398a9e142c59741c382c209ec37e863503861bf431a843b0872241a21dc6fd0b56043c1a6864913821c8a21cc701141a137443089da85b71aec35e87ea84631d141a084391916265a0e1cc151405058613d86ad0df6070c11887970dfe1c04381816112fa287450588bb072615fc5a38c3f0f1a1b8439c869b10b211b414e870b0b810a7627f87c282c31c0c3cb810f05aa1cc414e857f02c22d1c1c98397072a25e44b9889709ea11b4045896d08fe14142db429d8e621c043cb86b90d7a281c42a81e50c5e155414e89f9018e0b6c3f68a5304ee1774293893e853b1cc43cb86b90d7a1bbc3d8876d0ec623f4331833b0182177452a82d882ab0fdc0aa42318d5a09ec0e186fd0d761ae435e8a2114361c043cc81e50c5e28341188a03018e13dc16d87ef0fda2994529829d04ee17742988527129108c62a886ef091213fc15041c3821e0b5435d86bd0df61bfc380870303861e5c21d80c709ee08c437186cf0e621cf439c873b12fa287450588bb132a21641c9857f0f1a1a6c2368105098e14c42ab8c31067e2412082c47d08a211340458b19020a180417f42318f2e1c0c38088410f2e1c0c37f86fb0dda08c43eb88550afe2d1c3c38393072e0e344bd85c30d2e2d042a2848f182614bc05b814290ab1e5c38086ff0df6329c504839315e230fc34b82848faf1bb42aa87d688771c0421d86cf0dc21cc439c873b1402282c42c881b09fe153c25a443b8f2e1c0c380843b108325f46278a0a88771e5c381843b02c22d1c1c9897288771e5c38086fb13f2329c3f0876d072619dc61f828580120044009882e8463156459341c38e021bf437d88bd17e216ac5068a210b861e6454586ed0386280c4208907050a276c31c804b10aa10ec4a481e10461) (ReplayFast.packedGroup 6 0x12401d87b280a3142402840498076012c63e88c08077035c02a8049053600ec3cb870300961bec65388c712fa15fc28381b9071e02644b98ccb0461035e02a8049053600ec3cb87010dfa012c37d8393187e0c243cb81050726236447082a10afe2d1c3c686e30d361f1c236829d11ae0264478405580920a6c01d87970e06012c37d8055194e231c2bf85070372102c2db85b30d2e113c2a28b4080ab012401d829b0e621e5c380804b07262d1c080403b80aa1c0c08881c312ee25f401d8cc712e6035c2ef897881af00ec38186490c5100ee653804905361c0c35b833b06820d341a5896711d624b41c6803b035a1f0c41e863501ae01bc0bb8531013225cc28184891a3620842e989790cc610420e1c5c10223012c37e829b00921c0c463805511c2044435b86bd0c6a328446e884311ae32e4391411187260cec1a0834d0696232445f88c30e7a0b2449a87790222322c3e1869f0f8e0a8409b885108d6125424080570386235a02ac04905361c0c35c86bd0532159c02a85c112ee1ab44bc862f03ca0b5c3f68a530bba1c8c33184ef12e61bbc55582770ad91ab614d822d0e061e9c314c96d0c0b13e45b145f786d62b4a2e0c309009101562b3829905361cc402487950e06012c35e88c711b60154578836b0d1e230c31a81e1053e29bc3f68bff14a61fcc11782770d66084446e8bbf11a1159e14c829b00921e5439887030676015418489770ace25e431785c1189225ca2e0c50316761704475456786761bb456987610ec619dc49686ad069223aa02ac299053601243ca87310e06012c37d88c70726041402a82a11a6a1bbc37688d711ba32e45c142a18012004c302429980921c040258ca702030c2446c40498c52012402588cb0a1221044cd404985361c0c38088550092268c4b4857f02022b5c40e84891336268431c825d89e61c8a0d5c7390e76004a024c85505361c0c38086fd0d6e1af43bb89a312d226944d381010c5e079412e89ab00920b5c14c8a43079e21b43a58bc30a6214dc29d899b1342323c477404992d20cec3b683d308760fa41ce82c900921f1c3e181ab107509763bb89a703ca18bc4d2870312d21c044d188550536097414c83cf054231244d042a18e62122441b86ef0976037406883c9016a30d212ec777134e07943178855053609744d089a509de1ddc5c189a684bb0cec398870113461c0c4b481010df612243778b3b0bee134c15088ef0e1616142ad8349073a0b242b3880304b91dde3bb8629134a0a6c42a870312d201444cd84ef16c51e9e37685c307ee150431d8bbf152a07540e58c1318aa19f4009405182020fdc5548c1d0c762efc40e8a95091e010411282230b120f2c0458051001106ae23580d7009e06ac098477790aa0a6c38187010df6268c4b489a10912208437985c3020220dc26980b50dd61ce43bb87830fd62ccc3d348218de6208242ac04b11950a6e37e804b0535210626d8b6290430fac5c340558e7601523f5c6f3097612e443a881a8fc31ce456d47d78b12022a3e5cc210e911f0e39e8cd28f5b0fac10388a88f4f03441e4425984b209d2208caf908211e0639d85850f0d1d0e37681fd16251a1e2818b3a8c0b004442845ff8d2e00222fec0090022004c41345d3849629122cac73b103514e617c8790898f088c30743a1935e206a14cc6b90d7a2d920aac059011504364d6870912d101562c2878a8097012c02a86ff0e060e8402a810d05321e5c381804b021e131c1838155181625b20aac50502a9015602a864688171cc43c9878680ab1e04086804b0df6087c2fe870100aa26844d184f70afe14e420544f589ee1eb202ac7010bfa012c37d84f50de6268c4d38055133613f460444f58e0217f4086804b0df6268c2bf84ff00aa2a0c4cd84fd0b2a1a5c2ff860509ea21722cac21f0df62a5c42e44f5891213fc2bf8ad702062a0c58082ad07921cec26484f48a73141431f83f715be183a26ec6970b92184a21dc2d50e85043602586ff0e06137408683a1860e25ea086c4dd0e06012c0868291860e25da086c4dd0e0610ec14c84fb021a0a444b980c718a614c429b853912fa23ac3ca873106da1d8c37685d285230a4426e410d89ba1c0c21d829900961aec35b833b060e25cc06383a112fa1e9c086853719360d2c34381dd16be24b4037886d055232ea1d0c43b0e06012c14c84dd09f60c1c4b9833b0f2a1cc42ca838d07422b4c2e945958e621e543d78703112e329c27d86bb0df61e2c2b78589054e022c1e181b1032e165447544dd89ba26923c0c70312d1137637f84dd13511db616a87310e7a1d0e4d58c6f1301137638184dd12d11ab62a685611681137631484dd0d591c2e4c0833f11dd1ab627d840a89bb012c10f8bbf09f6217221dc4dd0dfe10ec381829112f516ae37f87011411137621d870309ba0a444bb44dd8e06137421d82990096043c27d82910ba61c0c37d85ab149625b2343c33b06820d2c4b3892d0e7a0e346078cd310791706377833b06921d8c3b0892d0cf62cf22d5c0550de6122428083f707c2149e55184ba89bb10ec02584c7860e329a21dc29900961bec37f87010e0626944d489a312d213ec02a840a88731ce44d743d19812283a02ac21f091214041e88c1d07ee18fc30885f7099e183c54a85850f021b9c2e5828300aa0022202c4b9080a)) (q (ReplayFast.packedGroup 6 0x3622c3c7c114a104e62c3813892af1e8c3c4409382ea024c0b849518b121e42303c71305fe1e443038601083d24ee1d283fc874f0adc15c8966830f061c1d349358e3e2e6c01d894a92372c3c33e8668920b2f7c3b345a18cb60a3c2d048ab8886004443a47fd920a155c50947cd838210ba33ac9e10ce91f0607b87cc8f5314a455940e18dea038410482ea8ceb26dc45587c08a7b14f433a472b8cb62c8a33ac6750e9d14ce395853285772e3c39389f083cf1cfc68a41df8ffa17aa065c1df0196079c16f41df8f520aec0ef8bae8baf175c5bb49078c5a2cb247ec96107ee256a47dc00b00062142408c73706ba1d9a025c3e10de6190410085ef195e1b6436f85c70095026e18e84b507b62042012c3e10842106c04d805f004a008c65748f18dca172c4524167903611840b384bc82f31b84399873502f123b616883c891ab0b0c46a48eb8582349246ac35b01d9233622c84bc917b1d0440d466f8e1219ba45dc0c110b9228e45184b8916f038c0bb48a781a6038c00a47779532296439787770d09229618e86a8914712d418e80d3078d22561f08641029f2bdc0a78cae8d2b037434a488987d6037425b488380660f1a43dc48b103612dc06e83cb089e004a43bc6e10e7e1d040bcc81b096902a62ae854b0c8d00e60bc80a9007121d600480130505072615f872f03920a923a1c63d0e8521c631687d0902b19ac697469f8e121a7a156c6f305590eae31f83aa8f631cc43d8444f8de6205214ac44f08a21d9210ac29504291de601d87788c0f1c4c30348658e121c7234fc37f0d3d09a63798268820b0d3408242ad8e2e0ab242fc6f70095217601d8a2690ab00ec390484d80761c7a35fc35f0d7d0a6614c8c88875714241d542958e1a0a52115c6ff04551f162e187c49097143c425464786be191a255c6f3095516fe37785be8cbf1c4c32f47b18dde1ec22c5c63d0b1520562e388148c3f00fc30f4843807621da400c03b18b5177e38c85de88231644208407d8dea01f21f8c55107e1040616481008f031c443c047e18e1e1f8226ec70f09b9035e38b80d68bbb0b1442f445988b217720e9c28b03a51d0e2e187428fd718d446045238dda148a3ebc6ed16b21d9a05fc0bf057b0af416c47a796aa250a3b6c6810cf22c22361c67d15cd086600880090cc9072619081c904311afe09d81710a8e155c323c6470e7e004235ec1d1079914ce299874a8947121c26f84a28cdf296454c82a5170a1dc203ec1f716a100e601c807c8bbf124408184d28a4715842914569858e203a109c66f0425148e33e8766897f17142f543d990020f62208c4fb1972235a067c0cf1359102e37087410e7e177a134c3e104d217b21cdc3e1097e09a61cd84ba829f03743dd40cf819e2692092c1ed043608fa067c6c30622102c4b484110d86253c0928b250f1e1e9c4d58727056e268c24480cf06f60dfc4c0870b1336053c36886f3134e148c13488ef07a6205c4338a990e3a185430c87d68a4726ac49883e90a4329b45338b0284d301743f581fb07c6307a0a7c489113a12ec25c884b07c20f6c29889a7029e1fac2b485230a4226644a88339048e0f1a0a7c9ab12620fa40f482aa819f268c4d587270eda033c36886cd0de6269c38e86150c3226a41fb864c819f26ac4d184890eda1e9c25d84b910960f3c1f083db0a62269c0678269029e2604612886714b22a6411586be84d326ac4d1876d11de0f4c2b488170a3a219c134822b1351033e49883e903d2033a092c1250d792106377848b10991f1631e829a824b104428184891082049438f84f913362c143e2871c9083104428184890dde12ec3b683e115f6269a067c2b705ae1f9c3f68a591532294c0674803999a2d6a3f5c049003a20ea3ebca9313511f0e15b818085470a8c68c46c38d8626923d3c9ab01b61e9c29d88ee8f4f02ec06d83d319451de652c8a99176a22223bbccdf0ee51db6385899a819f033c57989a88e1713e438f46c38816104435e891108021c7c38e89a909f218bc4cd89a70a8217b40e58bbe8d7f033c4d4414f8092053c41d46bd964a268a359c14f06be1ba4370848b091a0f2c19883d504960022356c3310d5a0cda1ccc2cf0731033e58283f7019d1ab60c681448d3f1cbc1528a8d0ee519261688a5c8c8f0b4409d8d1500210bf666082f080e702040394269953229641fb881d019f03c438a826905e608443618b690ee215bc34782fc8093033c02443f18a920fc2314c0c914a1177e40d84bc8bbb00b41f7404985a203f402445d38c1e18242e0c1cb0fa9070e37a81c305d5012624880488adb189c507440b8616102a2b3c4e51985158e02e84eb87c2190421043df8d861afc1ef440b88162692263c5490ac511ae2778bac8817102c4d4878f082211ac38f446d8482076a235c4e509f2268c275899a88232cfc4d0440b880224421ccc7370dde1baa1c7c6f31a210a760e5828285371bb42f741ff83de07fc41d42998532275c3168a168533188c30c8aca84630f2c43241058a7e04120aac03d02a9070e0fb82091075058e5f5899a82231cdc3b0410581921c9c0c086c902c5040638b822507320bfa06bc5cb098d012e06a80e7050500ee01d86ff0e0625ec02588df061200ec3234049827602e201dc7030092012c463803b121a0c4c4b440558fae1e2a024c0490612) (q (ReplayFast.packedGroup 6 0x386316809d89fa2152049c03b0fed02164d389ab126226043398a4080ff1c3c2e940738412070a015c085060a0c0c03f87130582039437b873106e603b43b380e1025e04e433d86510caa1bac4678489091a00ac11480730066083400681cb05fe0e942388997012501ce072807f06e60b04076812f0dee1cc43b38305027219ec38986510dd61954467802b091a122407088470f26027453e402b82e205dc4cb802b00e504e6398871305821bdc09c88aa825f0b04389807f0e62038442387930dee0dcc3b3830501ca23cc22b845f0912123453e8177013b04bc04e413985821c4c03f873101c2211c3c986f706e61d9c076830101ca10d424585d50d120594019826d027205da070c37301da039437b852316c2260c54e4085860a0c0c03f871306020b0407286f702a623ac04280e10b8e07dc0ac822b0dc212242458283053206ac4de8c890e4506ae1f08c2703550a6637b80e505821c4c03f822b0916122437083030602206c45485ef0c8a309c3d187890f162d1404383fc8507171c38985ed04460fe40ed84dd0c260a3c12b422b897a10e42ca86ea82b3054c07081f70b8e23ac04283030e260b0437b83a305f2076c12b8739135e1954244807d18460f841fc84dd0c8903861808153113a01fc38982c101ca1bdc07084bd097210e41f083eb078e206c09e8ac31366040c2be899e81c30214182830300fe1c4c18082c101ca1bdc37286e109121234245828301c20fac10484b7053a309c115815908e201ac14c429d87d617bc3898513035610644558b79006908ae37283eb0dee08242f7807f01ca12dc16080e109161b84042830506061c4c613815905322de4004822b0c890a660b7803503660192115c6970fc2167c3c84159932e0564040806500690216160876b06b60e7439e88d519a6021407087c7038707dc1e541c1918213b448f4153853201fc07286f7091212e4280830506060c044d3891111961f3c4cd408580fe039437b84bd05821dac1ad839d0e7a235432f8cd30f8e00cc35e407f8e260c0416086f70abe154c2a5855d00fe021437286e1091212b4455830305c6054c0d5c7131152193c3d1878912761e1a042c07f06de0cec2ae854b0abe1c4c18082c101ca1bdc4d589310fca1ce442789af0dd626a44d385bb0dfe1864339871b09b6211203fc55d0a961c4c18082c10dee0214244807f00221ce442789af134e062611589a880ff1bdc16087130aba03b4042848902ca152c1808189115626bc03f883a831315742a581c2810b0b0407680e50e260c0437b82fb038202141d281ab0312063c0c9816d15860bfc015829c85f715742a5830103871ce43f241c18a96039437b82c10aba1c4c18088ab038226bc24681c283830b0437b83010e26152c2a983fd0aba22ac18180ed0abe0bec0e085dd039a074420f86970c420f5220fc6310cc1070618081c110750bee38986f7058215742a588ab0aa6157c180848d0dd61e8c32b878683830c0c180807f02a506ae2a9844480ff15742a580090e720b04076802b0006001407286f7060a154c389830109121bac32b865d119e01fc23889510f9901fe16080ed00661bdc072848909761404002808100fd05960d5857680ff1bdc07282c101da15742a585530abe1c4c180800900561ce437586570cba233c217807f12ad04be0728c27074a0e7418086f705f604bc0e08165097a265c04983730f45059638982c10dee059425480ed0aee132a17dc0e5184e0c0420f84b6813b0394613871306021bdc17d809d097612dc44f848b07fa111620f878a85f70c0c0728c270e260c0437b82c1030a060c0c482ff05f61b843c5841f0f460dcc076876702ea072c1368b70883f157c3d142fb81ca1bdc16084bd099605940e580ec813b0bec097822901ca309c18086f70382025c04f841f013a0ff4245851d097902761818643013e025c1608b330c0e1b8404e42fb87f6096414cc3030602054a12cc5ed03ee08241e44229830a04220a9c9a31222269c3808728813b039461386f709761404265407f874a0e8c1ce82e30606039429c807f08b20fbc21a84370aba115c0ba81470016003c04e8259041901fe1d1830100fe2274222407f8532177429c82fb074a0c1407283010e260b0437b81c114fa08a403f815309122b0c1e482830f06136214cc53905f20e8c182830301ca0c0438982c10dee0b54106800d03a2111453e854b0aba06ac00986eb09120fe426e82988a730e8c18280e506021c4c16086f705aa000c0038033088a08a453e84890a961574004884f05330a641eacbf7135108a6265830306020b0428982290a720702114c48b091a1b843898085074a062411483cb0f220f542ff45398a260fe4265848b091a1b84389807f01020f2c1fe83d5001216ac26e86970a7116ae51482d50b560a6439042298e26021c1d281850451132e26583050b5628a438f44cb85820c1407287130dee213c4db8513099526de37b82c10e26213c4db80ed060a039418089c30a9615743f249c3909e12f401983db18ce04e64558139038201fc049813d078d213e39c884e936f0c0c07283010dee059425c84db198a24424d9c73b0a5d267e1828512932f12342458146931303044b84983891622aa25fc679097d25c66128a6714c5259e22d868a852f15742a5829683d707140f547c18a62) (ReplayFast.packedGroup 6 0x102a31fc63f0815197e38b840a8c7718ec20546138c26102a306c60d0815182e305840a8c1f183c20546098c12102a322c5f5144917262e4840a8b87170c20543fb8bea0fea1d8c5f5076116562fa864488a70e3439e8538835f0b0c1a888b080870adc53581e9035d01063788ba0807f306c1e1403d867e18a2006c4530905000e0018b9b0b29002e3ca8b9e800700fc26d85950e06003400188fb09fa228401e871c8007000c005800d00820c3c41d4041801a000c005889310760c4c400888c807f1654381800d0006002c42d803f0e3900f630a8043007a10841f08627116900fe30a84db008200fc26f84f3115a22843cf861d081516560068003001620ec44b865f113a1ae4449803b0b2a225c006800300160c2451a871e8d730c0444b4595801a000c005883b112e165418488848b2b003400580030d72216c2ca86c711251ae62ca88930076010c01f878f1541165644b800d0006002c2ca465f8e321c5c2058307111a1894456865f09da1bec390465f801a000c0058885061220ea2cac301107502b605680a68a6713cc3df451380762faa205c40b135214cc4b088010a2514f627988548a270c4c49244a789be2132205c9a90cbe27fc299896111be129c508803b0d722494183897b056e102c50e85130e3a1c7c5128b4b09b613b437983e11412122429e84bb0176165208fc72d023d102e32f840b13fd1ae631a853302722582205c53312c200ec38e871f11be102c51245958a66258446f82d9109a290c27684fd10da28242ca89d683170d2c0c5465f91be13dc35c459f80761c2a253c53312c200ec2cf84a713510476313811c894f197c18988de808f110435686e70cc2011c2538335010e2ea2363c03b0b491afe10385f08d7b0dac68642a383f60a8a35dc36b17451ae6299884d12c119ee277884c8cbf14cc04989608cab0ae41a082d680ab1c442378054863f00ec18f871c815302a40b846438912140c25c432585720c92310c6f30176037416f87bb148617a44368d0a829f0f84287814e8c3313e45ca46078dde2a3a299c533135117fe1638ad48bbb1cbc55745d791720e3432d878c868b1c0c3fb411f868a047a2d5c2c3117114ce299897b0e060c342cfcc5b124914f639287270a7a287c3cb8b468b2b2f5c3a587c1142d15de386856389da1c7a29ec72d0e4e264c1c68a1e8a731c443c44533860226a2290c61515ee322228ec32314f61d22289ca1d06760d2c1a68341135225144818993036a154c00e84cb105a034c35f44cb80de22da264cb9305bd02c639286e10d9e290c436874b01621c7a257c3e10abe323a256cb6107d61754004440b89f613b427e8a1114121be44eb40cf819e331c4d040cf9002253c067871f0dfa1c0c4d6802b12d10e162ae83db191d0626387884e819f20044a780e50dee164444e84db09f6139427c840b1196268c4cd89a7091212e425d854b070a11b40c483f715522a54067440b8de6136c27d84e509f2232c4d1899b01b6122468842bd8de6102a05ec0bd0579101e2e18be8870b1854281848901be12ec2038837188107161c2853d0a66204a053c5291801006e24880fd09a900060b2801b06fe1a141528b6b0ee2029c0e28000895304840558cce88e30e9c16b446d87c60f6c3f14445912a19042b18b0103e20f22221c963068e23a221cc0f7117510be01d870112b5107e33b867d07bd0ba652a82e88833189c42a43df8886004c0048011078e0f2c25a43d58db622aa1dcc6e10e6a1ccc25e88f300120fba08ec11d07be1b1c3e543a586fe1dda1d1c72f18d908be0f0822e87230d2c2904389858a2c521adc35b11dd043639f88bc819f043406743838ce20d3c3a743818d762cfa1acc80d10310d0e5268a5f07210cf638a84890dd60b14452432b89b612e425b8489091a0f8c51a43298b8617b44b58b0103e20d6218fc7e710ce175c16b42ff85b61c72178c2bf06561fec1788321042211b217dc6cf0daa0e2468b417d87060c8c0be877282230d5c08842e9857207a419e82d685cf0d7c24a82451a550b8e57488a885c30944198429d86520a34129429998ca2442141c615027109fe27e8c1084ef13f45f5426d929e08ae01d83b883e7070c4a7416587020c8413f8770816314c45e7408583e602140f88164810b02144a7802f016108a63408679002107ce042894f03a3070c4d341cb86161ad2058c83b015602c406888cb00761c7438f861d0c66136c27689a913362c144d141c380762bea0d5c0ad015e079a0b2c911010a0566400894e827300ec38e4085805e077417482e705c203540728159107623bc48881f703e607340e889a7126218ac0b284af027202142ad85490fca1ccc37586fb0e51021649889810686021209cc8ef1076227443586ad03561c9439b873d099226ac4d6834f10661ae409c416582b200bc06a883b03e60ba417382e103ee073449889a701ca070c4c081651356204439b86ad086a110434441658cda244431588ef069e072c0b2420d8e6e1d8a0e1c1dd01be056407288ef005e035441d81f703e60ba417381c3134e244431588cb0e462e045ea84fb03ff17643b141cb922218ac4368ac104ee1c720e1c93106860c7c042c9a71356244440a886d010906ae39f86ac82cb34cc38e415981aa07fa0a9c551096904e63b580cf11962694097c4fb1931)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d61bd89a5023a0c1c4bb82bf07e21cb41548241051a1254186895d06820c843ff8a4314c602ec1d640a5934a15b43e588db07e20d0415c80a50ffe097c5218867048624944fd813502be283a052c2b907e20d043e588db014a24944398a85048627ec45b815f80761f2c1eb8672814b00ec3e588db023a198c05280c713f604d450781fd0de60f5c20389d313721eda052c0a507e200ec3e5811d134a0da415489710a62057c0b8830701de213402b871d09b628a44dc89fb091203645a1415f8782269209ac66b07e1029615c83f106821cb408e89a506d2052415489e5137602ec5318971148614c443689250cc6112c177847302be09e413a81ed03fa090400a8a0f06420c94052866702f6145c09a447387e21f2c08e89a50552213402b8a29137227ec06c88b6875b0ae41f883410e5a0dec08e836904b626ec45783ad00da11bc2398a1512ee000429881710266063428e83230116198c3ff828d148609c40ee865480030ae41a0872d007630944b882ab10ce296412f8a9900010eb615c83410e5a05dc0b685310759111e01d870312ba0c0c4bb43d78de604740fe83e10c8217bc25f86e50b8e0a5c45384bc86b3111c1eb835908ed255e3478612823b04744ae89571243248462d870312ee0c044d24961861a26924abc9a5023a15b24a0c6411791246e28782688b1f18fc406411d934a04744bb8309128221343878cb913f626e451484db07e20d2c48d86710386163c507491b89120fc41a581c3141e0f8437984bb01760b7c0ee877f0bd9237e54280f4823b047446d83f1128219c415b834b100224840e18a0f0b1e03d412181dd13f625440e18a0f007617b4339c9b90e3d163e1f888db0076290c436874f12a2169438f85310c7a246c4fd411d87e22504338834b0b1e283c0f4811c8b1f25444a08801124200ec31e86730e3a1c7c31984db11be163a339c3f10ce20d2c01d853101321d3c4fd8873150a03d438e81dd0c6617b44e94043869619cc021495180762b1a255c6f307c232bc25584bc84cf0fc41c68266928b170c375493b869a14fc3a7492586822902467c25901aa09a21f8c8cf1242269431a83f112ba0c0458e897680370fdc00d49038dca17c2467c8cf134923ee280870c919f0fc42b6c30d12b9149e26d884c832321542f084db03210fc62b68941119e284c47d89030e1e149c1f881c3141e04e442686150c3a246e26d83291371149e01d85270e3d19b633b863d1039149e3bf8a29091226e426d89770dde0fdc35c866d0a4d240e4d28801060e248204dc6ef07e2026a47dc7cb0e1f00ec65e466d934a0f3c3368a0f07c21c3c4e98a15109318cc5c0466d856e07a4313866d0bc221245428a6b17020cec1a485d90b7e23fa222c50f088915b62b68a1291e3172c32f82cb0dd523ae0fe88b68adb2004490803b158e1c743a1856c91bf0ca44e948cf919e269246ac45d0665233e46786c713f5233e46d880118ad22f63768cfc917711bc3c5422f853e08ba45bc03b15f6283a3e5c3131349163e4e989fb09b6137c2c787cb0d720eac38a801b07ca086c00a46ad81be190a123c00f048e007435648b5890a12f202ac4890d721baa001c00300a918860018620829f000c0a7432980060ca2039c00300e50b9e00182e6867b000c19e446d800611b21d2c0030749220e0018882888b000c22243c580060f12025c003009521d600188749147000c451477780061dda422c003108921ee001887a914b000c45246b380061aca134c00304d10e6e001839a8463000c118485f8006217a153c003054d1aa600186a8892b000c24a48ad800632ca450c00319c505060018140913b000c4cc4481800612021e3c003078d0f3600183cc887b000c21e489780062bba44ac00314650f2e00183ca8867000c219447b800611ea449c0031361015e001805688e7000c239446f800611ba22ec00308b91eee00187ba8117000c045488d819214fc26f848718610c6e1a4831a910b086c306486b8a02133a42dc83b0dfa0c3c0a9872090a30d7410645f5818216861a68a5089e313c426a4153800621441e383cb09b613dc515885b0dde054a023c5f5008d14862fa8520881717d42d043298652102a03fc07f0815101e203840a867b0cf420541898312102a12cc2590815213e427840a908f246c205466f8cde102a422c8f1081520de67d840a9067341420547438e86102a134c26908151f163e2840a824b049420545d38ba6102a080c10108150146028840a905b2a5c20547e18fc2102a40ecb190815137626e840a855b0ab4205458b8b16102a06bc0d708150eae1d5840a9033207420542f785ee102a409cb5308152046607840a901b2a4c20547fb9552102a308c6110815103e207840a8fe3338420544e389c6102a3d7c7af08151936326840a841f083c20547e3963e102a334c66908151f3e599840a8a83150420547cd983a102a3e5ca7108151f1e5b9840a8f83315420547a3991a102a3cfca4508151e0e54a840a8e9b2c5c205474b8e9a102a38bcbc5081517b62f6840a8e2b2efc205470f8fe2102a386cb0508150886110840a844b0894205421d843a102a10dc21b0815088e111840a87ef0fdc20546018c02102a34dc69b08151a5e34b840a8d331a6420545cb8b96102a10fc21f08151be6387840a8d731c54205463d8c7a) (ReplayFast.packedGroup 6 0xc344ce42418de615b406b89f108ce11a423284630e4e208c298853b01b223dc4f080e5116a1c1a0c4c6f30b5e272c30a861d0de61be42e1881d0bda07dc40280d5091a23cc0c486eb0e7609022d7c6150c4618e42e18cd112310ea62b6842d0856109c03d807900ee136c27284fb0cea0ea4469441b8ada0f844e584f90e360f8420d45ad858e0b1440245a381ae27c423484630cd6189c357456d8b4615b438e858d885a10ac213807b00f201dc37e87010b1a27d20dec73b091613c428888a50972027c297800f058a037c07282e50306050c0de808b049a22e22d4c489100509a631d82688adb168c2b689e10e021c722d1c5a30c4e27a22d1c61d0c2a168c4aa8269083718cc4e54269842a233c1f085ed04d2108420d82010412037c68945a381ae27c4216842b084e01ec03c8077037e25444e582150272185431a86271232314419485c30bda11d45808531064a13c417781dd03fa07c41208887127220143298383091a0ab443988df12dd166e31d85c308e915b62d189550dee15b435c87110c3a2e044fa456d8b46255423f8489085a10ac213807b00f201dc541859b0ada0ec437f817f18a203641f0832509e212ec12080e701aa171440282c503ee26bc32985f082ff035c4f8846908ca118c335817e8adb166c4ce85a312aa0fdc2b689ca8b4712240df895113961ae42cec3f710d5166e30e863307ee272a04fc511013e14322c8c2f50ec916361d686748b070c044ce457b967e27722b2c1bf12aa267418786370ac9035e06b89cb037e25544ce830d123218dc06b89cb037e25542b6c30f0acb2f0446940d781ae2672252c46d0975035e25280d712aa159438d8703060225ba252c4a501ae25541b386f10af615fc4ee84f70ad916061d687868aff084c2bec2970ec5129606b895504ce12942bdc4fb0adb0c3c46944a58aca30ec252456581ae255431a8559861a24622abc47302bf06e428540d781ae057a0b3c55d02cd1556384877683930dfc0e441658e5e05920bec72f02f9154e1a6888c8137085404d43298c7a0ca200dc50900350e8e38483a28aa31c242ee4213842a084a2a7c50f0d29151e14b85a88a8b16442b245438b221e8229ac5910b190ff62c883fc802b16dc00a451d8b62005228bc5b5002914462d980148a1b16bc00a450b8b7200520dbc1b7002906ee0dd8014834b069400a41a7834e00520d4c1a90029141e2bd80148a0b151c00a44ff8a8a0052278c543002906e60dc801488ff13fc00a447d8b5a005223cc507002911de282801488e7144400a444b88fa0052223c47f002910262cd801487e3160400a43d78b4600521e8c58300290f062be8014875b15fc00a43878b3a0052192c54f00290c862ab801485eb155400a42f388f20052177c553002906ce0d9801485cf156400a42a38a1a005214bc55100290a463c9801484eb1e5c00a41b5836a0052133c79900290856285801482d319dc23a40d7837e272c4a8803b0c7e08540b480d713ba1e3c19440d7933a25440df89cb007618fc59f8015109a0c4c06b416992a206fc4e5821504e22674376853104ce277413a82410cee1f040ee81690626234a13ac951037e272c10a826713ba00ec2a28b3f002909c6376867d0f8d099e37685c30c7e17b41f08b010ab615240f8866d00222012120c013002200244024215838627a206bc4db11a613dc27689dd13c21bbc2a886b907ee12243468aa1063a044c05580d71009084e37087330e6a026a0fdc6b907ee183a0f6c03b17f506fe3198138832f1bcc0fe84068303119c23484630e4e21ba0bfc5bd0bf505ee1a58b7482bf200448c415189f2330a09ac01d0d66228a08ec37f0cdd04562048403097502a61f0850f0f75001e007800701d102963668cf0811b186c5c040458356228425f4015808a257400a870e808b248400ac9a5002a283c57d87030521005604683f1002a23fc022898f0e5a04744d281fd061a257415c818113f604e430e85ec811b274c31984470e3901164d2856d134a0c1c4d28313011a25dc1f8801511fe0d3446d80c1056e065c01d884d0272169433984db145218544fd848912a21c341fb80f1030a04540df80451a1d02364d2811d06a6005447f82a907e226ec45780a90626327c1e188db142a0dec1c3845d018225dc04680a481530fc400a88ff069a00ec4d2811d06a60aa402b89fb01520c4c46d8307018225dc528884d056e1f9c26d8a29137204e452c84890c2a254435c870d07ee03c407784f105ea0b4410883330dbe183a089c6b907ee2a8a054c26713490296393834d0076294442e87e714862a6443687730ee214d43a4817f042500564d280a5131e005418680a912b9005608e801d06d21254173813b02a20a8c00a40a987e2047400e89a506d20aa402b89fb114e02a400a81fb00de132c137824b052d02a609d80a8814b1f2c08e89a506d20aa4052811307860c3424a895d026a28540af89510e22087434d8611105a26e41e8415f934a0c1c4bb87cb11b615dc5024135934a029408e836902260c344ae830712ee0aa41e184950f96236c1f889bb13ca0dfc1a08215140a1c0c3bf821d0386283c38a867282270474089896111d62572089c3f1026a25844ae803b06f6269408e8369060e25dc15f87cb11b60aa41388663124a219c4398a59150a1c7c179811314c5)) (q (ReplayFast.packedGroup 6 0x440098009078e17bc30a885a819b1cd439986df0dda206c0b38615019a17c43a980d6819b0334399873510361b84376831b024e156c25e817f01f6242c0fc891081f71bb4399873510360c6c09386e10ab612f40bf80cd02f207e407d8861180e23120bfc1f701aa10ca0bcc6ed024e156c399873510361b8404284bc824f1bb4399873510360c6c07d80cd0022004c40f883b03f22c24187812682cf03ec06687330e6a206c37086df0dda192c159867d0ea6207c25e80df024f218456240fb819a1ccc39a881b0e621b5c36f86ed01f6192c2f782b30cfa1d543a9831b03ee00441e4829f05ed03ee399873510361b8436f86ed01f622a418d816702f2202c008855b097a0354093417981f6059c36f87330e6a206c45481f7024f049c4a941678dda1ccc39a881b0dbe22a418d80cd092e1cc4370809b04d6003c0fb80130ab605e425e850f082e03a40b3817e86371cd439986e1005e00242ad84bc84d71cd43708733013618ec36f881b1152033424b87310dda0a7c2ad843302f212f420b80d508c2082c135817f8eca150c0fc817e853f2a2c38280cd0e6a1ccc008883b03f22c2418781530e3d03ee0668a8b0e6a1ccc39286e10dda198c33e867f0ea600440098009103e2b9c0bc880b053e18ec04d8501105e15cc41240cd8e661cd440d86df0dda173c06680fb0c820c6c56589530be20c3433e87e48637033409380fb8e661cd440d86df0dda192c2f78753040205e42938b58819b1ccc39a881b0e621b5c37086df0dda0dac32585ef160219f43aa8753019a080400884bd07922d6417b831b01f50ea60a480e886d71ccc39a881b0dc21b7c376863d047617c433e87530022004c00484bd063620ec1868b5901f703a40a480fa86371ccc39a881b15161b843768179097a0a8c28180d107ea20ba0fcc0fb0e661cd440d82d50566049c0a481f90e661cd440d82d50566185401d8bba83f31bb414b81f9054605e215dcb81151507e6399873510361b8436f86ed052e099c25e849f000e19f44548765005e0dac10541278e661cd440d86e10dda185409384bb09b62152093c7330e6a1bb430a82bb03f2049c00942bb8e661cd43768615024e00420fcc6df0e661cd440d82d501f6052415d88a9005e202c32081f885771ccc39a881b0dc21bb433e87530022004c0048179097a202c28780e881f71bb439980fb0a4e05e2079c29f03c203cc18d41f98e661cd440d81f905671cd439986df0dda192c2f7867d0cfe0906009885683f32a2c0c0c615170105fe39a87330c2a1bb45848959024f156c06bcb1b02f101ee3158c1480f3149415940778a5614b43754051840207e2001c99d000625444aa85590802000a015c4f71985005622381bb0029000e02889e90c4e1c8c02889e90c4e035c4f8866b02fe00ac4ee842d0856109c03d807900ee136c26f84ef09ee13cc33a88d313961ae41fb824110322264267896f0dc2049c38180150302267422389f50f5e000a120c42d00ee01ec03c8427085600ac4ee84df0cea13bc02889e90c4e035c4f8866b0b1a0eb40c089f4831311dc267415b872e0f443c6405180a2272c0ad85651231056e02889cb037e255401589dd09e60c0c5dc896e80a3056c48c802b13ba0144469899d09ee0c1c5cd896e82b70144469802b02b62772028c05113c200ac5f089dc80a3062437e870300a1062631d83f70e2a170c10782930312090415d405193ea01444b742bb8a120fc40458155088e108a0c4c50907ee1ae406b89f10056277423384631032133c07f8485011605542108423079e111c29b84ef094105fe4ce802b13ba062427784f3139605fc27b88d3085a01dc03d8079084e10ac26f867501ae09d44fa82bb10fa1fcc2d18c51075225544a888010d721c5400d891904360eac1f28804875310b403b807b084e10ac03c802b13ba062427780d702fe09d44fa82bb10fa1fcc2d18c51158e1bd401589dd09e6272c27b88d3085a01dc03d8079084e10ac26f86750d720fdc31d85c300361f8c107864f00fa17ac10488048313062438f4241805615ea0c4c03b0e0625542c1896e82ff1bf44fa8275133900ae2b680d713e210b4215842700f601e403b846702fe1bec35b803b0dfa1bfc380870312aa27d433a896f091200ac443853b0312272c28083f70ff61f3443588d30f5213ec0ce8aa7133a0d1c0d7898683130c14469830310c224620bfc56d031227a40bf89cb09f230420bfc17f13c215b40c489e909ca2d520bfc2410a0205fc37286d9083625544a885cb0b920fdc38683a90c3d106e0c489e90ada106c46984fb16a9106e1e7817f0b7606244f48311123218bc06b89f10cd62b842d1417f831227a406b89f10ada10b4215842700f601e403b82410cd6189c5aa870b027206040bf84e5139625544fa867507c61bdc2d686f918261224427846c875320c42364241831227a43138b550272255437b83a88313035c4f8856d08ce11a4379818912aa06fc4a889cb0b8618ec1f085e90cc609044fa872719f221e452f874701f214c429d88d3191e23da120c18912aa06fc4e583e112a217b431d85c30ada10b4215842700f601e403b871f09ca13ec33a88d303f6083c1d580510b810626379841b07521c6c30a85af139609044fa81890dce16b410485ee83131bcc2d789cb031208242f686251232) (ReplayFast.packedGroup 6 0x5b4010880e80031224312892d1266223c000894915ae162402940498abe251c312892d0e0624cc4478049125e000438f894902421c44200801b126d013e0ae8489025215742a58ae70abe251c177830f12561e0406d87970f2601640278893101e0cf4167870e8f2f18944968933111e24bc053800115ae25223c9c73f026e022c12786d5059e12ec013880e80a7189449687030e3e1c740908615126e017402981551212203c20085cd0d32083a3c0c50f0eef1c1449b4773927e1d56312853d1259028631280a112590cf60c7833c838f12f447981c705d51d4e2e382cf0dd51d1e2e1868b0be11c96245847f0a0e224c07789c88ad30b142b4470f84a222e2383c6d519b51c16312892d02422ee237dc625176e24b2090c6330c4a048448a46df8c4a2c7449641218dbe24f4274893f09fa230c27c84db07fe0eb43888a830762048413a893082430eb4090869b0d2e06dc28886e7864a13c4573412189121c441d684d30f021e1c39c8ae7064a332409085108dbf13cc2ccc6250b311b66312892d18ba2422362c6f500a2101a28ac02b0a291b0e015862a8ce7189c4a146258ce6189449546b78efe09a2359cc651211188e24485010c451a56165879c8d1b099c2be46738ce619ba33ac4ed09f624fc13a84268ce70c1c498466f90022422336c03b186612d2084c47f16b502ce08480b3010e2ec2101c203101d199e0fb8c288b3b18fc2ce46558b8e0aba0e6c2ef042a073231bc55f114518ae37689448c470fdc3868623150518961808930839b12e453c84b7091a07341984623832614d230fc6770d85186e2a48b908c230c242fdc301100223122f2c47f1541177618e86c50971139e2e684e70dd5045e0ce8117102d170623f809c8b7701dc29745b985221d8a2dbc67d0cee00422dac4ff0a2d16ce1fc8612806300c4456446b88fe1224388846a8957190425542e38de6080c1f582e2836f06dc0d3808a817f12341e5400394be02fc00145b191561584482437784b60dda2bec6ef0af916be223808a8b5b18e442a45a3890614322cec5cb043607ea2cbc1fb10320844078852a8b230bbc15180db14ee144405381708a8f1cdc2a386ef0ec516363208cae8b070a8c14b8a76819f033c477435b86a20d6a2bdc5c30c7a2c04442843c8af3143c4b5457381ce12b2014c171005205ca2b6cab911960c344604565840625022acc5c30bd50d761ae8bda8a7b13945cd453781aa039c2194161858e05820ffc59703fd14b644e88d48a5700ec61742af8c822bda002c6f7000a003c06a88a5097a08541f740cb854e0abc09b88d4817f02fc06545278dde0a5c3af41b38366022a292c849139d146627f82f510d1144e088898a89430bd43af41c9857e1cbc0e483230fbe14644038578893f1bd410287c088d70eb426740fb81f625cc18089a088d3316c48e40fb98ba03ec48e446798ca2472232c6b907ee20c2231c4770a1906a60d481bb01151186159891c88ab19ac40a886d0e8e1adc57d43f585220fd2216c701120d10ae1aa81b50785109e38883ad0f15106e1a6853b055508ee32f823a882f13b44fc43f58a8e1d8a0e6c1cd11050dae5f88c5a867b14a429a42f7891613c44b542bb90022592159cc5b00761bf45f88be512c903ce06080f2838b0b0432f86ea82f300ac5b085230021033627d80cc82cf288c5c541278d7212242ce40d792960c3448640cd909a252a005c73100150276422833c805700ac0b386ed0e661cd43f2809d0f8e266c06b89110c72033412e89a081af00ac06689a102ce1bb439987350fca1f1c4cd84f301ae0804289894e813b00ac06689a10e661cd43f281670dbe1bb404e89110566049a001c003038900e60018038806f000c01b409d8c4a0aea015c02b18ca2a2a015c02b02ce2a2c36f86ed02f2027417b83dd030217a218dc1b90a210bde48589170c66033448e853d122d0a0e002800f041502760158179013a059c36f86ed05060ace1ee8d0285072a2c37e80cd05060a7e4ac823d12a50a0e1b680d703ba033454587370e4a1b5c36f83071092273c47a896d130a032457a8b1d0efe1f9c30a811c8477087c4164179819a059c06b87350e661b7c37688690022004c004881f110617a4681863d1056202a04ec02b0506035c0b381f9019a1b7c14f89590476192c1ee89cf09f218cc04e8bb702f2235a14fc16703f213bc5ca8a8a850700ac485816703f2033448e84ef00761bb4661871b0f8e09ae319891683f3099c2c8402b95161bf4015826b03f218543e8402b84d607e406b82010506245c187863b00562302141ca8b0e6e0c3c14188c911a218ec64a8bf88507185460a426b83f2035c10080cd15161cdc4c5891d04d6273c31d8c95060225ca135c0d70402033448e830f10c2235a0fcc36701ae07dc1008167019a2a2c39a87330dbe192c4418011061e11541ee876504ce07e448e88d710c2273a0fccad9122e1bf423541678eaa035c2f287310ea61b5c39a87330cfa0044004801307921dfc17b40d7819a035c0b389590e6a1ccc58486ed0dbe2d642f883dd12a617ac30a8a8b0dfa1f420b3ca8b0e6a1ccc36f86ed02ce00440098009078e06042f74179861625ca0b3c6df0dda19f414185ea824f20ac4cd40d795161bf436f86ed01ae19f459b85ea81f70c344d040d795161cd439986df0dda))) (q (q (ReplayFast.packedGroup 6 0x1cd4044405980160cec029805905aa2a94497807f0d9e1d0439f808984f62b9a03fc00b0676014c31289310002016416a8aa5125e013c244807f011233dc128833106661b3409b80ef0632134c06583c30856125429a828f08a50226005833b00a624c400088c300b20b54552892f009e0e3422e8949036203e422382ef0a1501fe005833b1262016416a86e308f62cac552892e80a7013c005833b12621894496870311ce0274029818f12560d3419f8947125e0834044811080a7239c04e804f00160cec4988053125e0d1c19f894712560c3c202857e80a7239c04e807f00a5027600586f70dde24ac1a6894680ff1cdc39e89471292108c359405391ce1224027800b067624c4058892b00fe0c3c02981af066e235404e81bb088e005428586e71a42197440786eb099a17fa04ec8c309f6330c2dc8465013902c6027800b067618944968703069a251c10687610113152430f814e80a7014c498804f08ea252418686b280a71224312893100160cec18788c3009e24b4186890900a6250c4b5839b02d6021c040808907160ac2027c00b067624c4027831b12921c443ca894705ee24f424480b111ce0d1c1a6892f125616ac0d7873d05861bdc03f82af0cba076442f8141094902c6027893105ee24f4312892d000202c2128c48908f6002c19d8cf71a6e09ec573873f19a60cc4128880e88f71b5416782d11a6e203a211c00b12620d34186892a86371acc0278625125a02c41898930837b1c0c563404f926209d44a48181009d05760e98330809f013c498827502562522027c93104ce09d40de83f70d72251c00589310c4a18d431389091286170c38a820f0fc60874395864f02ba24ac552834d125e239c23d844700b6108a005c31b0d6624c4005893d009e13dc290404f8c4a013c49a431b801624f418d84dd89ba24fa18dc9490c4a24b4005893d0e060c6c4a387510a7208f449b45678e061efa29cc9310636251c3ca804f1256002c49e867b08e9148618988c288eb11dc1d68427002a11ba18dc04f1256002c49e89310132166417b84db09ee09d41d6831b1185013e005893d009e24c20aec6f50d8a1d32097c2bf06fe1cbc1918b6d0aa1017e498826702ba00ac3b0400b80161dda029c703025d002e02f88c30016252407c8052880b230c27d86230e450ff62448113108216e2094c2670afd014e029892b0252002c0decb811291017e029805f1255012623285b88017014c4958931001601220c7c6e900fe15a2005c931001609d40bfc625068a24b2005c00b00a624ac4988625125a0c3c058c3451185002e029892b1262002c2378625125a1c0c10a8129002a017c1d688c3196224fa005c05312561bdc00586e10e761ce4573846d0162085419284b48163189449687030f1e014c4958625125a1c0c66480df0fee230a005c05312561bdc312892d0e06002c38884890a02109c29c82af0f16195c2c2846d0976037c461811309f632b203fc6f707c6039c25d400b80a624ac00581290dbd017e187893080a30f040de400b927e1394661800a809714a40c783fc801724fc272800b00a624ac37b8625125a1c0c3d3804187c218ec40e400b80a624ac00586f71262189431885cf0082259c34584510096017c31d85ed0b860824028866700fe05fc246840480bf159c49f404b87c21bdc10a8269096a023425b83fb0dd2020c06f80e7083a012c02f404180a624ac00586310c9e1f843c4861d0dba010410a804b0e0901063ec893e80171bdc4988367001601043988d350a922b9c32880b1055f1bdc38884890dd615a41f180e719b102c649883670082002c2a487310c3e250c2be8c39127d02360d485110a160f442d740538eee11d44a48625125a1c0c058894700a61c741f087310dde185430e86350cd21be42f685c31212187c046848b19ce1752058c625125a1c0c058814f95f6250a058c59909b61ddc23a89490c4a24b415b89310e060f840a781dd05ae290c058886d0e3a18541578531184a1d3c4978663071a2b8c33a862111850abe26d896b091a0234337414f8b32136c3bb8625125a17b40a7853112d61b9458e82af0a41053e3bb83e10b3211d44a48625125a24c4381858d017625c458e8a51125e1854058838d029e19d4461458d8eee17b42cc84db0b1a1c16200890888eb11d44a38b810c4618cc49b46238c2a18743398625125a0f84334861f0406152429e80d9127d16e635c862288eb2e0434189430c4a24b415b86150c6624dc30e85c30bda11d40ee866317260b5a2c4c4890d721de226ec4df0b310cf6244847f09710bde27785988407085417b416d8e3a2b1c30a855882bb187c27f85148253189c30e82691285048610a8328814b1b84109802b1199028617385b8811b07c4101405992561bdc072839b00a7250c31282731259013e2cc84f700930c3c46140218cb6184a000c625125a1c0c06d87810626242400085310e0a12dc49b83e10e52250a000c31312121e0406d80010e0a12dc49b83e10142250a000c31312121e0406d81ad0abe0bbc2a5855d15ce00040988755127e03fc2cc8121126e10041fb89371212189401084dd0f06074c31d86310f3d008649b89490a6a2a0c05286b907c202344a1400185de1dcc094855d0a962b9c2af8947061e24ac18989090f02036c0d68049009e000449783551a42) (ReplayFast.packedGroup 6 0x1ae447d83f7099e0fc4283876902e605c403680711a02044c0458b090b96088c34c8612803f25642448693003e2a641de83a30e32252a00fc5bd0c4e20fc429801e808b0cec3b5896309ee2564276895b091213f44a984fb09b602444af86f307c2080c4b584bb05de0c944748b09069e1cfc00080450eda092c0d580470c750246313894f02ea059a00fc6a10bb61ac4357801f01220d620bcc76b122905d63b583071229059e3b582b31215054624488fb022603bc53c87070665014e1ab8052828f1afc00041418e7a0e343c4412986a60002070c35305f5005600a88ba819b0984129828b0c15029624480a4819711fc54140b58e261c444ba40a588fe0e9204ec1a50365022601d853280ff126403f86f3037a010203fc6f30eba19dc33e87e5091601fc24c80d90bda080c2bc814680ff02142f384bc80b31d643ab8059134e01fc4a78089037e266a044c6ef01b2268c04484db013902261f0815712d60214481407f8eae1d6419d835d05ca01fa010c2c10dca1b6c244848d091601cc2f585f110360f841f5889507f216541118021065d01fe03f86350dde02243728489091a01cc2f889a307c22df44cd40898c6a1bbc58d84b880ff1bbc488830304020b8c4b484ab080e266c03f81510bb101fe30e87030e5e0dfc5908881163612e43838a3d091a0bc41e540598eae1d640e1894f00b21ad4377807f0d06176203fc001014a266c03f84bd079e078c181891080ff122421689a280b3070c172894e809f000402c80cd009e0dcc1b6894f133601fc3ab81d10dde2544020407f80fe084c10a836d0dde157c2938089134e080c20f408980fe084c2938663042a0db41b9894f06c226042af80b5096e0f3c1748088816b0db41b9894f03d201fc10985270cc60d844c082b90dde157c0a480bb01b60b7446587ed14a6106431384ed032212244d1407f816a0db41b9894f0dde157c03f81670ebe032c4d383e10cee19f42ea87e481970db4377855f06e6253c03f8128816b0db41b9894f0dde157c3ab807f014b30ac4d184e5013b30dc6618041134d01fe06d80931195013e066855f00b201fc4cd87b113b6013c05a802b16c2148c04e80a510362104050c4db1729013e13381b50d1a0ebc05086e10e661cd407180d3009e199205ac9d50f621a0c4ed409d81b603e4468407f819a157c070807f1a9a1454674876480ff03343778149013a014c10983f503fe1b2c10980530abe080c03f409d819a157c065809d129e074425780d9145e213204ec0cb01c203340a080b5013a1bbc2af8c2b085e2bec5928a068113189c04441678dde1b84399873508da12f204ec0b501b602740b38bd901262b120b3c0d301c6036c37786070d12194444a8167118a03e45d341678596213427d8a2f0272237430b8054816b0f8405280e30abe12bc5b087b1013a059c01586ef0cbe18ec2e187e3016a260c3154167895e157c06c8147945e330a0a0c0cd0abe1c0c0a084af01b228bc38f4141819a1ec429e870302822bec503414185da1404343877f07f9032e06686ef0abe03940658c2b02821ec4186814702ce14f45038413123d059e1398a1a829f14f446c41478602059c18788c68283033406589a70dde157c0728129985630e44d140e1819a1bbc13d838501c2232c4d184ed173103861c286ef04f6014c5178cc301c2014c3d883db070a1bbc13d8437086a157c09484b7097a224437286db0dc212342d8860703460eec22f8175028e1f741988b23081d04a651780e5085e1c7a070c3850dde09ec0298a2f172a16fa066c9a1019a0db409489fd01f6070c4ac40cd93421e5450186fd04ce033438f8313082103364d0879508c1016602c89a106da033448e863901c204a45e1826681c327f4070891d01f616b44ac41298056145429180ed0b25038626d84f909d20b9c13381b50d0627e428883ad140503364d080cd061a2562066c0cd0f2a212450140cd80760db418988d701c215342b08869019a03b639988bc81c30c4c46b803b06da1454066c27f13f9016602c837306da253c06688cb0d0e268c01d84e917d5033602c836d06e6253c01d827680b3218c02c40cb8056181c2af8b610a461bbc0728573014a34c440d85e7027a03b4162823081631c6434a40a58abe12b45b086ef0baa12f40bc801307950286377855f0a2a1d941dc8b2a813b0334463408983d2178203fc52316c21f9202fc72f0239016602c805f0c661bbc0508c7280bf1bbc2af83ff0dc61b8401589a70c5a04e44a780e514f202940e3817708fa1d9202cc6ef0abe052413381b50d1a14542a385910dc21ccc39a804f00260044004823101ca17f415080e11a01013e2af87650dde0a54479845f0a2e034c0538172805b1cfc17781b501c605c40bb8c4d026e00b40458891049d002e39f82cf05c100063bb8001009e1dca000c05f127a01644a3800b042a000431389430c3a09a4495834d11ce0bbc31a83291211000602f893d00b2251c027893f001624c437d84ed11860004473830f069a24aa02fc04f09b90166312892d0e06013c49f8059127a137c390804f127e1894496853d0ce6002c19d86ed00bd0166027893f00160cec4988625125a14f4029c6ef0251013e0278509118605fc23b404f9262013c49e859909ee230c18986d8809f013c005833b00a601646a686ef0e66)) (q (ReplayFast.packedGroup 6 0xec14b871d0efe1c7c31a84db13820ca449442ad80ba0ab4471405d880a017431a8928880b0aec176891480bb0ef44b2803b079a286c02e8a0312a21c742e186330806276a02ec3cd143610141de8965109a137c2798a0d13b6254402e440598d60aea02ec05d07570f941d544038de60f8422280d1091a33521fec3490c510fd6284805d8d7201721f9c349009e2402156c3bd012625920d5c8330c7a087c2e1865f055a2c040d543e993821c7a15dc9ad057624a4183897e879b0ef40e18964878b0bbc48042af85721cb40bd41b3855e00ac2af81b285770ef415d42138dea084a1decbcd056624a21ddc1b512010ee61898ab912150ebe1a38afe874b0d1c520429d85c20f0a0ebc1d705390e7e1338526871711fc2ef4389858a1e721c2c3670d190df624488fa85bb0e3439e827503521e2c1be82dc80bb18fc02e859d0036225a1bec3d105c10de63788850851b0bcc2854217858e035410b41a58dde0692124c5cd04921982143c1d9052217c2137c28d050e09ba12dc3250fc9055617485ea800305540004027804e0002014c0290001033612d80cc8167096c05943758eda000202cc25b00b1013e12d804e86e7096c3a3436f8f5a0002123c2470001090612d82408507096c1414197832e00021b4c58b00010d8e3a58000824b049400043619022000201fc03f00010d7e265800086bb096c4b340e181c2000214ec25b05390d6612d87aa845308a40004221844200021a9c38900010cde25f800083cf079c000432f84b61caa18dc87b00010bf63a1800085f7191c00042f784b60fa2178c79b0001007600e8000842f085c00042e9873e0002171c44f00010b86240800080af015c00042dd993e0002130c25b04c10b4e34e800080db01b4000426384c6000203ac25b00e9092e12580008493092400042bf84b61a2a158c679000101be0378000855f0dd400042a985520002105c25b0415095612d825484af096c12b407180e20002150c681000109e613c8000852b096c1bc42918cfe0002103c20700010a2e1b4800085030d7c000427f86de000213dc363000109163888580833709d437c83ad08ee0fdc54d8474833311e42884019890e030c15f833f0b0e10e4140819b03320df400c8036844317343be41e5878a00020aac02b0bed026e281809a82470914000409b89122d6c53b831d078d01263bf84ef12e613944ba848909f225b427d88c709b60fdc35c870d003603fc13b890d03ca20f404d827b0246055411081fb0c26105434d8049096d0796425854f10421bbc298897912fa079422a427b89f225b401d827f0c7609ea13fc4db09ca25d4277897309f225b41fb803b08420f8413dcafb12f109be137800084ef1ae400d83f700ba18fc2ce86a3112d094e1e384ba84a31ecc4b4406380c6000209ac01f1189018e1778134804f018c0138ca90f5902a637986e5109602a2127c0fb12b108c6192885884270b1468f420587ee1ae4307820f04221a3c17e41ff94b22a6415287710422255a0facc7d0fd606fc38e41e38d76000208ec1ff023a2fbc0ff82050f6a238c08e86f103ea1d843b1857d11ba078c46b864f11962bc446387030c4e21c4468847517ba2362102c6fd03fe0474465836703ea2bec46e41ff84ce232a08ec8c5023a1bb446e862703fe2e0447141ff9196047437688dd0c4e1bbc46b86cf00761c842b584f308ea23420fec44b0a15047608e81ff0ebe00ac0fe41ff823a00ec38e8ac70e3e1fac319862709b6234446e867d0cee0ca415088d70ad6141c24786b907ee133a0fec8dd0d061ed208ec8cb0a620bd4173829703c62b1445f88d70d7a23e4000834903fa19dc32788dd0c4e047420c8b81119215ac22988e283fb0b9c45f82f5158a232c0f186bd00020d2414b88f911ae14c408888c9023b0ae401d82d90fce1fbc53284a311b2047411e88d0823b00ec23a88e317021cbc56386150fd6172418386b9023a231a0fac51501da078a0f4c6ef0c35078e27f82f505410766102800083a31bdc02a41c7841218ec5e441bf8076231418088ca837b08544b541b3974600020d5c489091a02fc1fc84e30ca9069614b876683231ccc327865b0ec21b5419840af815e0b4a022c5050089063e15b841a80530d4c3a081b50a0a04fc0b9802900da14b20bdc67102f62eba074c0af01d105fe24f800082f307d40004175871e055c374848d0916116c43a40118026002400883c8802b09d439d83c10029026e2e583cc812307f400040478ad6247c460892711ca121c338834f10fd011602282f50ff9011642c82e70989007e27d801f173a136c27d84ed12b613dc4ac84fd12a6007c0228965052e03644af8627021e0244023871902f102463778213052e1d7c331895b008a259406c895f0c4e2d6c1e783f311fa16f42ed883f14b63012023c6ef052e2d6c61582130912133c5508aa30a0e1774018809b156a18da022c6ef052e2d6c38883ad05222a0c201850c803f13f44a984f712b213b44ad84fb129e007c4b2827508ea1ce439d8b09064a2f4200fc96309ee2564276895b091213f44a984fb09b61dac37e8727003e1a0c4af820312d614c419284291612219c2e28a990566242c3bf858e803f258c393894f09ee2564276895b091213f44a984fb09b6043c19d8045129a110c55282ef036a03644af866b003e) (ReplayFast.packedGroup 6 0x136c13389d9006624040288aa301960e1c53c40338d9e122426d82ef14f202ec0728135056e027c4c2803310ee0e444ea409f94c6014c3f3407d821e13d426d84fb05de29e407289510269014627e84fb0086099c4ec800500ba1bf436784f50912136c087809f13aa03a403e853109e2086439f865900a2261443380a512da0acc11d891680fb136c27d84f509121b3c27e810f000a010c133809f13aa03a40a489d900ba1bf435c831d10ee261400582190a0e134c2ee86a903ee01f443380a5060225b203ec6fd074a198c0b6400b89fa13ec021826713b2001402e800b00f903a61928ba48087001402e86cf09ea122427e84fb09b6010c19284b507ce02d634189d4813f1a0c02e4043800a017437e86cf09ea122427e84fb09b6043c0218a790b5202ec43b802b130a276404f8901036a228c0728511026a141c10c8a63027219643f38615014a1e8c4b6409f808613f427d84db016a0864283809f0b4502d60a4800500ba010c1d884fd09ea1bf427d84db021e1724005807d011a1bcc643408d810e122419e831d01d2015203ec10f09fa13d41d881490e4e1ae424486fd09b61b8c367873f0ca616a44c283a500fa04d42ee8c2d11261f9c09c856f15321a943b7407d863a1aa40fb807d0c06139a005c5c909ea001427e84db10e62a14159891700161b3c39f86530b5226142e78407185a2b2a005c4fd000a0acc48b8873150a13d427d810f0016021c09a80c114a20c1c4b640878dee1702028c5c908520ebc005873f1309010e1d884fd09f613d4278821905de240414b85310047001402e84fd13b2172427a848909f6136c0878043001610a44338873150a008c15a86d500a204d416181c5130a2714029c37f0aa9014620782d88087001427e89d9021e1cfc4c283af10e62a1461682b3026a010618689168047172435c84f5091213f408781d1135e005609a81c313a9002e1a68347026a261416181d0800b13f427d84db04ea00141d6800b09ea11ac1d88015004613c41928218804709d404f851108de06a434d878c802b1ce434b8244801713ec00283ad0e22002c13a84f709b60f9400a86cf0dc21cc439c84cf004614c4008832506422804127898b13122402011c50d05e60f7c434400589b613b41f9810f137a001409a8023085e254462d84050652247a011c10f000a04d4276800b131a0fcc27d853105de0a5c48089891415001601184ed07e613ec13a800509e20c940208284800b0fcc37b810f137a002c27d827509b60234043805107c20f6c021873b0782122c56e852f000a03940a1404380a2043c4de83f3008611b2028c4db09f609d408789bd011a0fcc37b84b50dc21dfc3d7404389f609d4020c77f0fc1008e276810f137a0fcc27d8393194e1dfc57d8269140d002e27d827509da136c087838d0e7a109c1f989bd00a204d401180411172010c005824d011a13c42094041821e13ec27682750e7a0e3421383f300a210bc0948041158e1be2020c2750e7a0e3421389bd00a6014421784db02822bec50386f3158e1a5c3d7804106ba0232011c2750e7a0e3421386d50dba1ba416782d10f16005441783e3063a12ec192840900460a1420e83fb0fc1010e0298a0b04ea22c445c81af0db61c4c37c80b5039a010c1308a0702b605ac4b541cd824606a401f41af84ea0504147826105b901464de838d04ea136c16181af061a0d4437b85ab082a105c175839b065601440e68325050a175c12583590f51105e06a80e7105d10561a885ab0dee0e3413a800b049a02340288413864a004a0b5c16b071d0f9613a8474828f0f940a3440f817603041e2833c880b1c7c38e84ed0c4e281a090c6350c4e18cc4938a19024227620ccc50703310fce27b841687e325644b983f314a1061610d81da82170614254833d02150fa641b88850d720fe21e9c94b12e625b4044890c879b11e436986cd07e22b921dec29705461bbc1ef43818a322f7427f82f50509000e51f800286d710bc1a1c9a315922682022c149008906760a6895883372004486414d900224720a5c4f31099045e01d87091295030e01d8bd280d3033c488406781ca2402023c8c112220c041a2890c806f244401b89170c66011c38d83010e06243201bc9110602243401b8273124500de4888037123a0c3c46083450d6d011e48b84fd061e230201cc4890a020e3a01bc33b12220d9c13d836506a2249c480890f0ada043c01b84c1008d00de27b891f006e00e40338cc30335019e27b872d070220e201cc917060213444864037818613dc396853f00ba1bf421482350e3620e41a18867090a1b2443c825f02fa0594135805d085221cc3dc86fd0e36185448f83ff006e11dc661880d0b862d544914037833a05340a5806700d200e401b811685771c0459242ad8a7a247a137cb311201036e21d803307a501be298853b096e018e06d890080670bbc00e828100c6228c05f80e300de0d7c25b809d006609ba145c28b120101761e6805d11c60ef44b286c714360ab4501805d05760ef44b282ed00760dac38e877f0e3e24a430a85c31382024457b42ad94060ab402e88e305760ef44b282b7007610145108431100219c4494840f05ae29440ee80bb0182240417784ab07d1103e02e83bd12ca00ec521886d0e9e1dfc38f853109b60ca44e0440594060ab402e83bd12ca)))) (q (q (q (ReplayFast.packedGroup 6 0x23c57b804d14021ef42438be708920f6220fc61d0c6a249c20e8419043e25f447084170c6627643138a1904d208d611a8a00883b18d4493841b862626aa1d5c3ab07e9106630e86271432170c30a863313b207ec5058635124e23842768419109a258a20bc63313b2189c50c861d0b86185420b81fb0576282a20cc30d1355105e31989d90c6a249c3138a190c3a087c20b80a9140213bc63a44178c3a18d4493841591c2104e10f834512f907be16281ef05d50df6232837c87db12cc1f6440f8e42137c505431d816a078c18e40cb816a078c065440989ea13cc4684403848a0bfa200c2b50566022a1fdc6f50b8607120f0c1e105020c6a0c9c50103250fbe2e58be287231b44366860e86fb0df41c8812687cb1bbc36043e386ca00c43b2435186ca0d443b241cd891211fc0f180b5039a224a1ebc0b50a210f46377820c878301b40b943bd8ade03c440943b19196136c00284f709da18ec4d089a307ee00921d7c2a300c60f1425c42498492180411043ad80c6190a1d2ca850be90e8e3318671012217aa1d0c4f115b90e760118adc8737018c1e284b6872f299c2d0439583a6093402e404b809601720c9c48906fa049c089819310820caa1c9c4d50723064c19541e78276079a1c6c5c905ba0c7430980b507f1028e02d844700da028a1c5c4470145017e02f87e6870f0fdc08984cf070e0f5c0b8437785de022a006c00d00f105260a48376852b052414a438982921512075c14901d501d60a48074828b05240a241438292050a0b9c173120105be0b7890082e305c4480427f84fe2402173c2e712010c8619089008703141448041a383462402036c06d120101ae035890081c7038c48041b1836224020d6c1ad12010db62af890086ab0d54480436586da24021afc3651201034e069890080e301c448043598aba24021a8c561120104fe09f8900826f04dc480413d827a240209dc13b12010d1e3b5854286571dac29a43298ed6135a18fc76b093501763c8805c863b1e1c02e431b8f16017217fc78900b90bee3c6805c85df0f4402e427584ea017216ec69700b90ad61cb805c85670e5402e42a58b0a0172147c69b00b90a1e1c6805c85030e4c02e42778f0a0172130c77b00b909361ce805c84971dd402e42478f2a0172122c6f900b9081639d805c83ff1ce402e41e38e2201720f0c71300b9074e39e805c839b1404548401989c20062022c2cd0089000e1a5800282eb1bcc0ba40218da60082090c61d0241036e17b80da8393123418d401d805600720aac17902a9071e3768846836b00ac3eb41538dee054a0d9c7410c9106be37a838882fb1bb41434177859e091a0b6c5c3038d05a62e2816882d71bbc2bf4165817e1aa2074c4ff01d1057637b86ac82b700ac0f140958dde160a00dc6b90035001627e8004801b025400641538a6e23ca0a0c5c304d216ca086c297070102a60548402813b0274480410387820172074c2670e6a2e7a072c457057d02e61408900816b0eb402e40b192be00ec59f89fd0e3a2c9416d8645140e02ae2878276814b00ec17f409f80761c0c4af830512f1023615987310c6a27f43818721047a269c4ea84df07ca281a03ec48b054613c425c407982ee2402029c67106961322028c5c703ee2bda027c72703c205ea022c103091201dc03c80b90962177a021c1d30cc1010627b810480671b44367820503f60dec0ae40318a9a2402016c6f709161cd40e24029808a2402011c54b12010076293867d0cee0ef200ac6db0dca1cbc0ff400b9702001446886351135001e1bf8685054a05f40b283a30aa2130c2fc81c8800b043c27d84f5137a1224021800713b2002c29884f105de0864480899b000a017400a813501820d344b88429130a21cc39f8a850b420b644b682b50e3200ca00ac99b000a0102005c99b09ea043c4de8015026a002c27d80230efe021a00ac77f008613d427d800b021e26f426d800713b22714018805d1336005402789850e4a086401182b709121ae40168029003a0b3c1c889af13a9013e15b87030912027c052840f063e1bcc4ea402d8b9213ec27a810f001627144cd89bd0046136c04686f305b62c72014c8a306aa1bcc01683ef1016034c25b401586760d341a0834b120226140da8029003a0d7c17d880a8017002c018805c8017043c00581350ed60acc18189168017001c4ec876b0016043c4de84f5091213ec26d81c313aa1bcc2e380b1096a103c086898514c604e4521861510da24941598663171a245a005c10f09ea002c37b86f3002900c6002899a8017043c4de8719008613d424484fb09b616a419e831d096a2294451803110161774480838b0bca141c1d882190742002c4cd400789f613d408789bd09b6010c14b86ef0b52013c0158489063a0cf400381530156224c28385b7073e266a003c02b052e1bbc19e810f0b8e001c0468401122e0c344cd404f89ea13dc02781b28087010c4cd404185660102021c00500ba136c27a810f137a122427d80b50de603a2019c9af05b62e02011c00500ba1b5c36784f5091213f426d810f138a008c1d8807d1546146c4808a79097600ac086853113b226140298867075d008e36b86cf09ea122427d84db021e00cc0218aa30196146c53c84bb0a0e00ac40d853105de008c4804033821e2714002805d0dae13d424484fd09f6) (ReplayFast.packedGroup 6 0x1c8a055c729003100f6136803d014f09cc00c409f823a2382027c24503fe0e3201ec30512d1006e00c862f060a310200cc1e1007a006450c841512be006c40480b111b900f601e804e80e300145ca404f814e006450c841512be006c4bc809f009e237405c85f4809f01c404f804f014d027e0538979134e10544af82b700322864393801b069a00ec0f0822d013e1f0c4fe8215062623742fa8b1d17361f9c52184ed14b2097c54c886d140e001c21489910a6204a4322858906f6054204fc979013e23740028b9a814f10544af81e1007604e416d864500e223743638405019627f200dc01b007b078418389a68037006c4bc80a7068a237200dc03d12f2006c05388dd017a0f1420a895f00322864393834b007602ac433887315322a1452880bb080a2e545c0877f08fe12240028615147a203205ec41512be029c46e801b007a25e415b801914320d2c4fe82430173290c43680ab882a257c00c818b1431029e01e801b009e01c618989a6809f10544af8979056e006450c804f124500f64bc809f11ba0d1446e803d082a257c4d383c5077609d401d816b042a144405a83ca807f0014426401b807e006c20a895f109a04e404984e50c6a0b6c32288dd140e02ac491403f93fa0f8c00dc01b134e0a2c13a807113fa027c0538979082a00fc4af40a791ba0bb43bf8577140e11fc24486b917020b6c38680ef070d01c64d383bb0171006e20a895f134e0a2c1dd8137134e10544af801b12f200fe18381ec803710544af80191432269c1dd803f1322038c4fe83c500e20dec1a0872d05720a2c4df88b30256006c46e8577140e11fc2c4851117021f9c2b7863514c60b5c05e869f018a07aa00dc3c50546018c1cd851102e201e40ca80a70a52116400d831e81c7269c05cc019143210544af81e503d901c61bd8019143210544af83410e5a0ae4145840100da0f0403c813301760c8c13282d8807f269c1dd828b082a01c405c89fd078a038c22e83c305c20ccc36a86e905920ebc01f40e380da0f0403c813f0276038c0bb88268173269c1458019143210544af80b9026f0f0c15481ec81730edc02b4071877602e43a0873f0bfa01c41908173065a04dc14e408d86360f0c17782e08033269c00c8267048e03e400c826711ba0cbc491830b12f214f450383e3011a27f2197c01918ca091a131c3f70d721b4436a8391041e19341978c6082231944327820e814b04fc1e0817308ba098c19a4019814a237420a895f01260062052c01903c2029408889fc814b10544af867b0033078400c841512be02943ae875b06262374363884d027227f426d800509da1914503833d09120c1c089416b882a257c01d82db000a1c82052c1e1082a257c18988dd0d8e27f40b580a4866311dc17ac0b50b2d07e614382fe81970fdc06541ed9002248a0f0c923082a20044af415f89fe06e40cc405f88020c6a00cc41512be00ec00c8c5b1245006620a895f00be0064399839f02be024c46e415f80be0064399839f0223023415d8a06811b10544af803b0efe1c2c05589d480bf00f4189803d082e248c184808d12f100f646e81e113f9006600c89fd0dde00f42fe855b0ebe1b8419884db096a0f6c22689d5000a13e40af88dc803300f42fe81110da21b34367805f07c600620f0c4150d8e257a00cc35103f20d5c4c8801912f2078405a8a0709be3314209401985ea10544af84970076023400c81ed0e42237426d84f303720a344ea4019882a257c16d863305e6155c46e8019140e02d4231405f86a210544af83e303f20cec1ab8991076a25e458e86290efe185402f4111881600f42fe8111149e1d7c63b82f4822310544af83510222264419f82b9092e00ec63b8629011a1f9c52c825f153221340038b1c807b00f439a84190ebe152420b44198dde105e4fe83e389de0cc201ec73507c610544af84ff073e1d943af89fd06ae1b343698991007a102e4bc83b5866213dc18488dc86631054426895e825f040c0f0403d867600ec01e87e704be2a64097810306360ed420085170a22111c26d82db0e41027e4d3809f18b631a217dc1d305f60cc418d840b048910564d3830d12460c0462e897886b30d64038807888270c1c49143d991aa04dc04543cb8ac6281a199c0b9026e0cca19cc48b161103de38180f6846b0bbc1534233816a0c6a118c4f10461048616882cf1069046e12282dd03fe010c30941198b8609142ac82bf05ba07fc304831d07f10456026871c81ef013438d408f867202040a24017924e286400b841b0b86249c4ec864103f6282c380804d1962238200bca190b86249c4ec8641009a084410d821f12fa03dc505811b0242238408c8a010de617b41f08b01011e08041198425017e258c08a80bb002d048610f897d0e0601340548b071401046e10f897d0e06046c0548473167e280208dc21f12fa013447081191402104c10a411997fa238207bca19009a0eac07b841508ed03de10f897d075623841fb8703011e2fec500404d8c2a189c30e86350c6628642e1892713b2105c20e88e10832084410f897d083e258c0268017141611dc1fb808f0469031e36984910aca0f2a047c5ed046613aa00bc70309da005a026c41f12c6107447084170182031c50083c50241005e07b852b0ff22f2c3fa8a4d147e0adc4ec8a1902362bd408c81dd002e)) (q (ReplayFast.packedGroup 6 0x7ba15ec39b03f2019c1e282bd06b6071455e848d00e507be0f788ca82c7058c0a9c1f907b20d3c1a8805102da076405f83eb02a6194c15f43a3803e0c040f9401987460062063c0c70031079e1d58018802f079c00b43eb87f600621d8c3b10031007600e8018828f051c00c43e79a4e00620a0c1410031014602880188427084c00c4217842e00620d5c1ab003102a60548018807300e400c41af835e00620bec17d0031009e0138018840f081c00c409181220062148c291003107660ec801885fb0bf400c4001800200621b1c3630031065e0cb801886df0dbc00c42f185e20062174c2e9003105560aa801882f305e400c417582ea00620dec1bd0031056e0ad8018871f0e3c00c436986d200620b6c16d00310dd61ba801887c716dc00c43e18a2a00621eec75300310dce1b9801887b71b0c00c43d98b360062076c0ed00310086010801880ff01fc00c402b8056006211dc23b0031080e101801887ab15ec00c43d18ab200620bfc17f003105a60b480188797159400c427184e200621dec63d00310ee64168018876f20cc00c43b5880e00621cdc5c300310e4e334801887231c5c00c41c7838e00621c6c7c100310e1e3f8801886a318ec00c434f8bda006219dc5410031055e0ab8018866f1c5400c43358f8a0062199c64b00310cbe3108018857b0af400c407380e60062114c2290031096612c8018865b0cdc00c41df83be0062012c02500310c8e44480188393072400c41b5836a006214dc29b00310c7e410801885ff206c00c40d981b20062171c2e300310bee5bc801885e7138c00c42ed96c2006216dcb5900310b5e4d78018859322a400c42b996020062158cbed00310a861588018853b19dc00c42938bde0062146c5e3003107c60f880188413082400c41f783ee006213fc2a1003109ce33e801884d30f9c00c42658bce0062128c3eb0031093e2f48018849717cc00c42438fb60062100c201003108d637a801884671bb400c423187ba00620fdc3e1003107e6379801883e7253c00f8309060e06fe48581351989056613a8205025d046600c85c30de617c408d881a803f007c08c815911960c4464241738032037c48d41598232007c1878159061a169a08cc01f118a253c0618313021f316c48540d58032170c2cd863b0035033e00c86f3040a040c278848b0b75021e00c85c30de6046200fc01f129e07cc06781fb010e00640df8269000a25a42b3899a810f06fc488801904d2043c2e186f30c7a2c0410081f90bde0fe41f38107052a05cc06a83ed078e021c071824b07d107ee64281ed8032076412285c30de618f4580836905e20cdc3f2820509162c340d783c682c7218c4cd40cf80321bcc03381ed019e0f14134833d000a329c0b141ed803207b403386f3037e0f14134833d07f224440fcc019048a170c379863d0402101c2f7860907ce0b7415f41ed80ce043c13f817303d907ce00f894f03df006407c8b9504d200120b9c0190b861bcc31e8b01040205ca0f6c01903b21bcc033827f1579007e00c801f008e1a9c1348005198907ae338834f16ed041e00c85c30de60b0c0e98054808f030c62d401f808e041c00f41198bde0f9c08c4107803209a41868106803f007c49a4047821e011c1a2894a814f0a1c05341e78b9e00620f1c309060e2302070c28b0daa1b3c07083d883c3120c28b41518726133a091c08b02460cd2088c35707a100f6567890a803300640a88b808037083c08881fb05260ca200ac3f7153229641bf85510d0a00541de4019803200f40f087e9003502ae0f18205054a0c6a00dc1e1021e006c055803d008f0c3402341e1803602ac00c81e1061e1ca40acc70302b107862b680ab803207840f386270155079e01d81e10fee00f20f0c1e1003218bc0f381e1003218bc00d830901861c720f0c15103c2079e09c88c483c3006c09c83b8839b09142e482dd0c15072e0e981f8838723e41f841bf868a25a20cac6ef0baa22441ea84bc83170b440f34177848a123c15283f709b105660df88c68037006401e801b02b213ec604417383de1f4c17541598396232a00dc911003600f427d8b830031006e465801b02b105be25e899702dd05ae147840282170a9c177831a814f09d40858235014d05463138018815b078c119407b855204da01ec07b007a0c1c03d80ad0079031609a871e815b0c3406180c480f301b41e080ad00f104ee10284f109160e845ab81430a5d042e13a81d306aa0c6c36e82fa814f0eec1aa83c280f701ec01e8019014e0c0408540a784e6243203dc0a7003218bc01e807b06022004055c01f0e4501ee00c80a70c5e04ec03d824f15f630245fb80ab194d04ee08782d50631029e053803d027623042fd88c68277029c01e813b0612243209dc03d014e2004308830f129504de1dd828b078504ce0dc827508e6155c28882f302062162095c12b04621442095c0b50206282c27489d910b20c941464127848a07fc16e82fe8217070c48540ef888e155a071c47f016a07340858510817b040c28b40b18a7e0e0a01ec0bd003200f405888ca8197035441d40b18c4e02c438e403d807a08b400c827304a1031657d8018817b268401e80190c4e07cc05c8c15119502e61168ab8807b00f448840ab8196001201ec019007a232c03d89a10c5e02ac058c6ff0e02268c05a8127000a) (ReplayFast.packedGroup 6 0x6ac1798659010a00d41328b9509b6227a01ac65f03f20e6c1ec824f006a0fe2022c39b060e01145ca8b8109da001430a801b18ca247a022c3d900e100d602282fe8033028412281f9073600640158035052e17642be852704e60a7405782d500fe04441b2849d0206033c18d86ab031a01a2057c02b0bb215f4122839b00d6049403f406b80561764293857d05b6040c067831b0d560c9c0c680b7129e050c1b2403780ca1c8201ac037109a00dc122805100d6041c01581f907360ef415c8201076a0cd414e82ff09162c3401a406b848a014401b806a80a307e41cd8351069e02bc0b68051040202fc2e983db058e0962057c34f07b207ec16d848b0baa0f6c01781cf024202ba071c24700010186148836f00c205f200cc0a100322384071800501ee25f2071c01911c209141cd83ff06a20d3c00b822d0ba60fdc50584ed1989028605080e3022904960158384822b044c038811c82270a5c0fc83d904060854138829d07bd0426015894d129e0d5c346410780ca1c8a071c0370142038c07c88c717722342071c19301f2053c46340c18ec601fe03f896880d7292c4a94061852200ac0fc8371042e1d9c1e384b305a5008e48588c510c2254a00cc745003e00940358061004600644638969033600ec1a581dd01c60b7c23880c1014d038e521886d07360ef415c81f1017e041c38e871f0c66038a083c1bd0a620e0c1e2401983ba03d41a5803b0032039c01d834b03ba03d400c87e714b20e6c1a883311002070438f4019948621b41cd81f9077a0ae40f88019017e1d3c38e871f0a6218cc0de80e3800a2342035c02300c2007c012809100d6021e01d80e680d70d44101803880470184012801f01c625a401180870335008e16a8969004601ac0cd40e3803e0b54071831682030ef4122839b004e1822071c0e3069e018400f80250076039c043c275069e0ef404340e380c2007c01282d501c60c5a073c0650e39038e1a782d5004601ac06cc0651639035640088c080d709d4122839b077a0ae405982050916033c2788103113a0c6c29782b500d302dc0a1402384ea0d3c122839b03f20f14071831907f20ef415c83690046183c10d83c680c3007c01d80370e3d00e61038179012209141cd81f90ba60f24114824f05fe07fc16e8043039900de26d8a2f136a12240898038804b00944d580a1003e00940fc80690546036c4b482b701aa01ac15b839b03f200dc030825101a602cc1e8807d0cc602ec1cb8b7681ab0ef411540d385460e6c0fc8063075e0f1403e86e90dc202fc0e480b305d20922034c02512d2007c01282b700d201ae06981dd00d5034e1a787a5170101a600f80d303ba02440c7806881a70d3c30c899a8143007c012839b03f2232c4b489ab056e034c17b822b077a0ae406581dd010a07c415580bf0a62028425c40d39196032c048822a81970d3c0384025804a023a04bc04d1701023e00f803b0229014e1be80d8804f0ef41cd81f9076a0a4c3278269057d0096012801f004e20045c0890d0c6602a44b64027804a007c15b8027011e0774035803783ba0a8c0fc8179040e02fc1d7834d055614c453b83c70969002e0058b94804f007c15b8025006e077403581dd031e06b4031853d056e05e4103828b06b202fc04b80530682009c142898d031620ba013c20702f202fc048806303f2140c35c80d502a212ec1e48265004d00de1a78036816707e4149832d05fd025e03181f901420e72013c0d103f2140c35c80fd0f920e74098832b0102009a029c1f9055614c404d82431729009600f803b022a009400f808f03ba014a035c72702f5014e0358097118e0304029406b812e231c3388053172a01ac05d84ed007225d204bc727056e05ea047c34f17022e54319800a80d70d2c0fc8b77172a21cc4de89c500162a1415b84f905b20f1405d833c804b007c01d8025022901763a083dc804b007c02e8091004a019a02ec01f004a0174033cb8100cb18d4135406183f20604149405d873607e41de82b9032e0aa41b4832d0cc601741e38023069a2e045bb863310e623441d2896c80bb0ef41f48125033e0ca2011c0d3004500de5ca86190015008e0fc8369077a0cb417f82a907360ae41458023027a05c40d181b100c2022c10e823e804b00ec0fc81fb07b20d4406a836904fe0a8401b878f004900de0088203145e2e5201ac1af078d007e00f81f307460c140f7803511960e6c160805d03ee088c032865f02c600dc03381ff05ba07440a040678582088c1cd81f703b6017432f81f900260bfc192810902820b94147825703a609342ba87ce806f054c00282130606331401b406584420b2202ec39b03f2081424581c4806b07bc02e82c10cbe0e6c0f68163019e00d410480bf07d60b5c0ff825a80bb039c065403580ba0e6c160865f019e054c0fc830305d60a540e98107049a07142468021017e094401a82dd16f60e541778144806b1f94059845f020200d412a808f00c901761cd82c10cbe033c03383c506060af416b848d017e01cc128839b0582197c0678067078a0b5c370815303f20cf41fc8303012e0bec035837305ba184c11282f901160bbc02e409784a207e401a8065012e02040b742d783f20fac25e81ff05fd07b6160865f073607640f68163019e0b2415081ff00420b5a164c2ff0fca09fc16441ef860a))) (q (q (ReplayFast.packedGroup 6 0xde00280a90095009e0128245003e00ac00281f90736140c244831f004e037c0b081af04a5009e002801f006e0e6c0128245004e140c244831f03f200ac02a8023003200d40a480450ab6127414e82dd0cc20c541cd83bd07220332022c1f916b60bb417f403783f20db41d64035859e0b4441d40278912140c0fc8549054a01741d68a77006e1aaa012c0230032007c00281f9004e0a5c1518323004a037c0b2807d0426016400e40258046007c0138113008a0fe41368005052e0a8c191809503f20e6c1de8025006a0ed41c88883066500961de8005054607e422083a1087a0f5410d81f100490116002801f012a0a8c14b8019005607e41cd86b9091201540ae83ad01360b3c0a481a5006a141c297803789a603fc0a140278046007c01581f9068e009c01a807f0ec100d6139829d0fc9009e03f83e48047007c0028023048e009c15181b901260072013c005061e007c0118245004e01ac01b8247005607e41cd8045009601941fc803504e60a7424e848b0a9219b414680518c1e0fbc0384035848a007c01581f907361d7c34880350236156c455404b8032007c00281fb0a1e0d441a7827102d207a412040458046009c035801f048a256c02884e5020d00de123802b03f20d5c14381cb03220f9469a8285103e13946624027803e008c1238245005600140fc839b0a0601541878027006a09cc14e849d0a920a940558a77075a1aac15a8142806b091400c801f005607e41cd875f0d221d842ad849d05ba049c0eb8660804f008c035801f073607e40158489000a140c123824506ae0a1c02e83990396064469a833b103e181410c4023803e00ac0028023052e0a8c0898267024a0e7c0dc801d0a22142c0cc829d03d215bc68383f9051a020c189832900ca1834108813902121a7c4a5402380d6008c002850300a601ac033402586520a2453a402398ca0ab44864019803e008c022802f0032008e00f80230736018417e826c8047007c1cd806101c6045c14883d905fa039a00fc02700460094115801e804f0064011c01f00de08ac03789ab0046012c0378037003e00d400280a9054607e406d83a7007602144b48245000a03d404081dd036e009c043c21d07710216521886d023e337438e408187360ef415c800501520a8c12281f901ea0b640ee80bb004e040414983b9106e0fe41e380fd046d01be011804b006e007c01a806b000a06e413a82a300de25f4493804d132a2f1c5db87ed02562ffc1178211009f013c1a881cc80df0d2c04383d9069e198c0ee8471148621b403785310e9d01be00281b904ea0a8c0de80ef0a221b8420082ef02d6022a01bc01f05aa012c01a8023010208ac040839b000a0914151805d03a607e413a81b9050e049c18d816b05fe0bbc01b808b064a07f2025c0350046012c4d5801f05ee021403780ae810b007c115808183a609140fc839b077a0ae4040802705ba07c405f86eb113a0b4417f8433057e093a040c39b0c1200140fc80a9057220dc04283f88097023c01a804b003e00ec1a5806b01ce01be00281fb0a1e0f641a7806f0cc607743a78a6708e1012e01a8023050e007c01d834b00d6039c0e98245000a0e6c0fd850f07b20d441a7806f03ba174c19783f7071e05d4374804a807309fc1508858806b007c0118039006a0204115405d83f2122c0d9805d063e10f2040c005054609140fc839b01520ef415c809101420bc405980d30916081408184f1027614bc04081830906147201ac01f004600e401a80af98e213e44cd40a183f20e6c1de82b901220da41b080b303660f1a01cc06b0072021a049c10309e21442046c27503a60a1c094808c810b23b402a40718736183c3ea860880730914002839b0a1e0d441a780390ba605e4103848b079203441c7406b86260012012c30b0009008e0118005004a007c185822a806b007c00280a9045500b663289268047009400cc309000b006401a800503ea008c017802d005e091c140812701c600ac0d5857d0a4e04bc089836504e6207c0798218805f00ac0d5822a805b006400281f5004600ac0d5803b005a09cc017806519fd00be01a8005048e0064140812701c6008c16a802b035607ec1a7828304820f942ea8365005e0ea2016c4fb07b2041a011c019006a0014011802b0cbe07e41cd85d900d6149c160802d00d309cc14e88aa8047006401180048097074c16e804b16f50016002801f119600ec00c83070b4d001600f8035003201c400289ab045608ec0d581d3004e26040ee82ae800b01c400f808505aa0064183803502b20a0413a812700d2024c002403784820dca002c005007600da049c34f042a0a0c120835d02ae114401783a90776142a034c019060e01a2042c093003d01c600f8071045600d400c839b043e0ef40d58091039a08141644071803e00ec01a801905020c1c049815904ea049c038827f18b6207a038c01f00d300ec1ec8068806b006401a802b035607d437e80f9022601a60028036804707d427d8023198a0a74139802b03560e6c485802d103d008e00c802b03560f64011894f004300ac0d5802107d5008e1808022808b0e6c030802b03f2011417182cb044605e4110833911e101161cd829106de018432f80bf106a0b341ed4035803e006401a88cb060e035201ac01f0032197c022822b043e08ec1de80cb076e) (ReplayFast.packedGroup 6 0x2c14781ca804f066c1a6803f0c521f9c52c82b70aa60e6c62d843f047a2c7448f84db122e185417a4017801a001c00180c3004e030c0128017000a25cc42684a70d8e13cc4ba88c703ce25b200bc34d002e18a4014834d0c52290c43680b08053290c436853f01920d3457e893b079e198c1b14017806a0ef4002839b134209d40d480290e3a18cc4e780170b422e6c3f38a4309b62964436833107060fcc29888d701de0ddc2884029800a268401a81a904ea09140058313131623e446b8971173614c426d83d707e500360038003001a025c0028727029a1f0c0cd400d81860034013c005006d0036002800700061c9c00689a10f8625a2006c0070006003401387270f860414279896c804f00144b989cf0c662192006c0070006030c0128005001a07ac4398a85004e06844b984a7008225d40f388c6804f001400bc31311f100363938313001a1f0c02088c6801b001447c8727077a0e6c4b9803d11ae2e6c2d0836107e61f9c0638a9900a5001e0618007021d002e0d4808c800f2b3409a89348007002c1368043000e002c00280c3004a0034001814d1002005a001c00507360d440018a01009a2fec470802700520b74107840e804f09d409980ef0802049a001c801000a05341a8839b1226222c486884d0006137c3fa8331123d003601283bb04ea0914002808d05160c640138029005a011c28b8473001900a61c0832100520264434402787360b740ff82a1004d011e1dd8275005a1442021c00b008e242a006c12d001900b614583bb04ea0bbc03c82e1080204da013c043009d005e0a58916800f002c033800b04da002c0618025002e00b404b8005069605343388801172a2e045bb890d09be219c15b891f14b2097c54c801f004e001c487402786aa009a02bc801172a13dc460402d8016059a00bc00b004a005c0b3802d077600140a6805705c20164002814d00c331945f0891e80b30f34019403f800a053200bc3190017005c00580c3077e266a005c313004a002c01a809d002e0014061829f007e00de500823d006d00fe13a805d007d002e00b800b000a268406185d0807f00fc46b400b802e00140618525047a002a00cc0c3000a0a7a00bc017129e00640f3800518fe2682010c245073602d41fb80c70311005e0128017006a02741ff83bd000a030c13a8313006e029c01080c500ba01644b9405d8132213426d83d70ad50166002839b1316235c426811f07e6219c52c8330804309d4154807b0146100200bc005002e253c00c81e706d5006600289a10d8e232a00bc005018600941dd83130032008400b805912e500661898005003225cc4a580598d8e231a00bc3bd007a0ffc11680170e4e07941a58b950ce21b1c2b5874911920054433403d800a0e6c500898b11ae1c9c1bf857713f21ae41fb864c804308b401e8054803300941ff80c306aa006401080590626007c2b58b9480b30094061835507fe006401083bd045a005c3938059056e2e540bd81dd071a0ac413183130ad501661898055826a2e52029c39b08ee2032010c3bd000a0e6c50089590e4e0d2c0108663172a1d2426d886715320c4c46b83f30b3a031c4064021856e1c9c1de800502f62e540ee838d0562098c1f9831311ad00661dd822d000a0064154827f0542005c010837500ae21a2010c35507020082028c51f0711012e1a883f7091e014200ec351046a0e6c19d820f003a07dc16e80e5052500960128005134213bc638402580a6009416a8005009625cc66380d680971c0c59f80050095014e18680248097317448e404988222132022c02b04660d9469a802b04660d94076876300622c2201cc35107360cec107833702f20b74108852b01e205dc01c80130462092a012c0c3167e001401280c308d1009606180251296012438f402581862cfc0124037845a005a01ac245051e021a012c00512b2009415d89f8804b00141a288d703ce0092019c01f003900be11a82010769009e1a8833b003a0b3c01940258b3e273a00cc28b01220aa400c827900da0382010c13f014a06c40d1845d0245007e1cd83510035007635c839b06a20fdc2e9838c803302441da40058032001400f801d0cbe07e4160802300410016002894f003e00640178005800a0c2400c4023805601a200ec65f005600140fc848b0a9223c41ed82cd009610f200cc01f000a07e41cd8025048a006415185d9003a024c081805d034e04ec1374019804a008c00f8005004e00640b9831107f20154263800506220154122803505fe037c01581f9097a0654246807304e6046201ac00501be00ac0fc839b0916152458683db035e0f9c21e4019804e00941228023003e00ac0fc803707f2011402980190ab6015424e8009006a22aa02ac39b053a046a00cc053004a007c011824503f20064374807f00561d9c1768273115500660298037004a007c02280650046009c1fc8245003200ac00281f907b60144025803500aa12f40318149027206d202ac39b05fe0a3408d4053806e007c0228065004e07e4245854904861c8a028c39b00a1012e06e83e6808b008c012801f006e009c1fc8245005607e41cd83bd05720e1c304821b05ba02fc1ed804505fe0e4c1398035093901160128245003e0e6c1de82b9004e00dc1fc8387043602fc1ed8609004600ac0fc8549087a02dc35582610181)) (q (ReplayFast.packedGroup 5 0x460018007000a009400689a10dfa17440018005004a001c00689a1005e007c63f400d800a099c1b3830d01d203ec01080ed0022004c5a08703001a09140388351047a0862006c0e904ce00841b380ed18ca207a003c025000e00341368005018600542e889a0802b030c0078005068500360128003000e0014006801b002e0f4c2ec8021002a0dec00680650016038c12280c3005608cc00c802707fa1f9c52c8843047a2fec390821111a2137c027801d13a1009e071800b001a17640108245005608cc3a28005123a273c66280f309d2027c4fc815f063a0b7424e4021805608cc13984a0803b057c24e40178bb200ac11983571a6a005a00dc0250006001c00685d9048a08cc1a88271002e005420082b30376111c00d82270ae207541c6802309fe02f200dc0150bb2091401582330736013c305849d04ee16d200bc5d9005608cc1ab8287041a03b405684ff021a18d440f400d8016038c2ec8245005608cc002839b077a00d40e381a9001a005415a8401054e005c0ef829d093a13fc1d98762802f0f2c03a805b071500562ec8245005608cc18d812702061272007c59d004100362ec802b06ae0a1c08583c2800f030c0128003000e25a44a78c81000a26842e88005134208cc3a2839b07961b1c426809f09be0fd44d140078006001c0338233006600140308466800f0c4c012800301860474003800509ea1c7a003c00b023a099c00380c30b4a00141de80c304660e6c4b98959038621343f383f300360054289400b84ce00ac11982e706ca1d8a003c2fd04da0006133800080070014001800b000e003418789a1001e2f844d1801d002d003e0038003001a0c3c00289a1001e005e03280d904ba25b2007c003000a002c003800d061e2684122823507360d4400b8155040a012c63f400d800e000c012800b190a001407d8027001e003400e8028801f001407d827b005208d4002816d002e003c0758352804f001407d8027005301942048722804f001407d8027003a0036653800c804f0d441af83bb04ea091411a839b002e0b140aa8077040a040c1c083c100bd005e0bf827f046a0d441cd81d905260cb40b6824500e20f1c0088205161900362b5871e8017001c14c80070dfa000c11a8005001625cc486853312da00cc31a8b0712e9002e001800700160c3c37e823880171bf40028468800f000c1868969000a268405c827c80070094002839b0186000c003800d002e009c500897d124e002c1a48c91198a1f9c26d84f309be29644ec8a0b06a20bd2005c027009a249c4be80051402002c31487e714b21c8426f8089141600e44ec400b848a20a419f8275132a) (q (ReplayFast.packedGroup 4 0x600181f5000a0c1c000806509ea1c8a000c00b000e000c183839b06a209c40008015001a0a041238127001e0564004400f802e000a000c27106a208cc32f800507360a44000815b0726051c02888ad07b5002e0038003060e00140058411001e019400c824710aa0112007c00706ca000c18381f507360d44138800f002a006c12380ed07c200c4004c0130012004200dc003000e00660fa80f900150056119865f059a0a0c1ed838d09260f8a008c20b078e0a6a007c00b01f2038a003c00700060c1400180070602000c18189110c6a0ec439140078006001c185826d00060c24003c005000e26844a7803b0ba2001c008801504da00144d0800f18fd005600380050092253a003c007000a280447084f7009a1c8a003c003000e0054183803f0a7e001447c834d189613dc40081e2802b04d400a8002800f000c0088307000e005c0df83bb04ea017200bc005082221340028411002b0c1c662890a8023001437e800d13421694465400d8006001c183805700a9001e18380050339000e0128003000e003464280250006001c006802b04660e6c17e8201005e0cd4139829d002209142ec8035002a095c00b8019078e05b400484ff02060c6c524818703c100660158233161a0f8a00bc20107360b140c2401584660b0c1bc84ff0045) (ReplayFast.packedGroup 1 0x1dfc00180010606001418089a1060a10340fa4001800e000c000830b04d9001e0018309000300140008003129e268401d85a503e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376139 : (runProg 6 (evenMask 217) (s2376139,get4 s2376139 0) p2376139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h64 h92 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376139 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4138,Z905,Z905⟩,Z1844,Z2627⟩,⟨⟨(R u71 Z320 71),Z3886,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R Z2058 u120 120),Z2798⟩,⟨⟨Z529,Z3974,Z529,Z529⟩,(R u92 Z1421 92),Z2251,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z725 7),(R Z4050 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1568,Z2415,Z3251⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,Z4167,Z956,Z956⟩,Z1868,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z370 71),Z3916,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1201 56),(R Z2138 u58 58),(R Z2856 u120 120)⟩,⟨⟨Z573,Z3992,Z573,Z573⟩,Z1469,(R u101 Z2310 101),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z785,(R Z4070 u32 32),Z785,Z785⟩,Z1595,Z2469,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,(R u101 Z1901 101),Z2689⟩,⟨⟨Z452,Z3940,Z452,Z452⟩,(R u121 Z1265 121),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z644,Z4010,Z644,Z644⟩,Z1507,Z2351,(R u121 Z3150 121)⟩,⟨⟨Z809,Z4092,Z809,Z809⟩,(R u92 Z1651 92),Z2511,Z3384⟩⟩,⟨⟨⟨Z189,Z3861,Z189,Z189⟩,Z1108,Z1957,Z2748⟩,⟨⟨Z483,Z3958,Z483,Z483⟩,Z1322,Z2227,(R u121 Z2940 121)⟩,⟨⟨Z690,Z4029,Z690,Z690⟩,Z1536,Z2375,Z3206⟩,⟨⟨Z875,Z4116,Z875,Z875⟩,Z1752,(R Z2567 u58 58),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z4142,Z910,Z910⟩,Z1849,Z2641⟩,⟨⟨(R u71 Z331 71),Z3898,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R Z2802 u120 120)⟩,⟨⟨Z541,Z3980,Z541,Z541⟩,(R u92 Z1426 92),Z2258,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z740 71),Z4055,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1581,Z2427,Z3259⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,Z966,(R u37 Z1875 37),(R u56 Z2659 56)⟩,⟨⟨(R u1 Z398 1),Z3922,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1219,Z2144,(R u56 Z2869 56)⟩,⟨⟨(R u92 Z580 92),Z3998,(R u92 Z580 92),(R u92 Z580 92)⟩,Z1475,(R u101 Z2317 101),(R u57 Z3110 57)⟩,⟨⟨Z794,(R Z4074 u32 32),Z794,Z794⟩,Z1601,Z2475,Z3321⟩⟩,⟨⟨⟨Z158,Z3783,Z158,Z158⟩,Z1056,(R u37 Z1910 37),Z2700⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,(R u121 Z1274 121),Z2198,(R u57 Z2928 57)⟩,⟨⟨Z652,Z4016,Z652,Z652⟩,Z1517,Z2361,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4102,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3427⟩⟩,⟨⟨⟨Z264,Z3874,Z264,Z264⟩,Z1115,(R u37 (R u7 Z1974 7) 37),Z2762⟩,⟨⟨Z487,Z3962,Z487,Z487⟩,Z1334,(R u60 Z2231 60),(R u121 Z2944 121)⟩,⟨⟨Z696,(R Z4035 u32 32),Z696,Z696⟩,Z1540,Z2379,Z3210⟩,⟨⟨Z882,Z4120,Z882,Z882⟩,Z1756,Z2588,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z4148,Z917,Z917⟩,Z1854,Z2645⟩,⟨⟨(R u7 Z344 7),Z3902,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u56 Z2808 56)⟩,⟨⟨Z547,(R Z3984 u32 32),Z547,Z547⟩,(R u92 Z1434 92),Z2267,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z748 71),Z4059,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1585,Z2435,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z996 u28 28),(R u101 Z1889 101),Z2663⟩,⟨⟨(R u65 Z422 65),Z3926,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1231 u120 120),Z2158,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z594,(R Z4002 u32 32),Z594,Z594⟩,Z1495,Z2329,(R u121 Z3132 121)⟩,⟨⟨Z798,Z4083,Z798,Z798⟩,Z1605,Z2483,Z3327⟩⟩,⟨⟨⟨Z180,Z3823,Z180,Z180⟩,Z1067,(R u101 Z1934 101),(R u101 Z2732 101)⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,(R u121 Z1280 121),Z2218,(R u121 Z2932 121)⟩,⟨⟨Z680,Z4021,Z680,Z680⟩,Z1527,Z2367,Z3186⟩,⟨⟨(R u65 Z847 65),Z4106,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1726,Z2542,Z3436⟩⟩,⟨⟨⟨Z293,Z3878,Z293,Z293⟩,Z1124,(R u101 (R u71 Z2000 71) 101),(R u56 Z2768 56)⟩,⟨⟨Z493,Z3966,Z493,Z493⟩,(R Z1363 u28 28),Z2236,(R u121 Z2979 121)⟩,⟨⟨Z701,Z4040,Z701,Z701⟩,Z1544,Z2385,(R Z3233 u64 64)⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,Z1762,Z2592,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z4156,Z940,Z940⟩,Z1864,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z366 71),Z3908,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2118,Z2845⟩,⟨⟨(R Z569 u28 28),Z3988,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R u92 Z1444 92) u124 124),(R u37 Z2291 37),(R u121 Z3041 121)⟩,⟨⟨Z759,(R Z4066 u32 32),Z759,Z759⟩,Z1590,(R Z2461 u64 64),Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1007 92),(R u101 Z1895 101),(R u60 Z2667 60)⟩,⟨⟨Z436,Z3930,Z436,Z436⟩,(R u57 Z1242 57),Z2166,(R u57 Z2920 57)⟩,⟨⟨Z629,Z4006,Z629,Z629⟩,Z1499,Z2342,(R u121 Z3142 121)⟩,⟨⟨Z803,Z4088,Z803,Z803⟩,(R u92 Z1639 92),Z2487,Z3339⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,(R Z1075 u69 69),(R u101 Z1938 101),(R u101 Z2740 101)⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,(R (R Z1311 u28 28) u58 58),Z2222,(R u121 Z2936 121)⟩,⟨⟨Z686,Z4025,Z686,Z686⟩,Z1531,Z2371,Z3200⟩,⟨⟨(R u65 Z856 65),Z4112,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1735,Z2560,Z3488⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,Z2048,Z2786⟩,⟨⟨Z519,Z3970,Z519,Z519⟩,(R u92 Z1372 92),(R u60 Z2240 60),(R Z2998 u124 124)⟩,⟨⟨(R u7 Z716 7),Z4044,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1550,Z2404,Z3244⟩,⟨⟨Z901,Z4132,Z901,Z901⟩,Z1813,Z2601,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,Z4139,Z906,Z906⟩,Z1845,Z2630⟩,⟨⟨(R u71 Z321 71),Z3895,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R Z2060 u120 120),Z2799⟩,⟨⟨Z535,Z3975,Z535,Z535⟩,(R u92 Z1422 92),Z2253,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z733 71),Z4052,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1569,Z2418,Z3253⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,Z1869,(R u60 Z2655 60)⟩,⟨⟨Z386,Z3919,Z386,Z386⟩,Z1209,(R Z2140 u58 58),(R Z2857 u120 120)⟩,⟨⟨Z574,Z3993,Z574,Z574⟩,Z1470,(R u101 Z2311 101),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z787,(R Z4071 u32 32),Z787,Z787⟩,Z1597,Z2471,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R u121 Z1268 121),Z2177,(R u57 Z2925 57)⟩,⟨⟨(R Z646 u69 69),Z4011,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1508,Z2356,Z3155⟩,⟨⟨Z811,Z4093,Z811,Z811⟩,Z1656,(R u121 Z2516 121),Z3386⟩⟩,⟨⟨⟨Z190,Z3866,Z190,Z190⟩,Z1112,(R u37 (R u7 Z1962 7) 37),Z2753⟩,⟨⟨Z484,Z3959,Z484,Z484⟩,(R u92 Z1325 92),Z2228,(R u121 Z2941 121)⟩,⟨⟨Z691,Z4032,Z691,Z691⟩,Z1537,Z2376,Z3207⟩,⟨⟨Z877,Z4117,Z877,Z877⟩,Z1753,Z2579,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z4145,Z911,Z911⟩,Z1850,Z2642⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3899,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R Z2803 u120 120)⟩,⟨⟨Z544,Z3981,Z544,Z544⟩,(R u92 Z1428 92),Z2260,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z742 71),Z4056,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1582,Z2430,Z3260⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u37 Z1879 37),(R u56 Z2660 56)⟩,⟨⟨(R u65 Z415 65),Z3923,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1220,Z2145,(R u56 Z2871 56)⟩,⟨⟨(R u92 Z586 92),Z3999,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1487,(R u101 Z2320 101),(R u57 Z3111 57)⟩,⟨⟨Z795,(R Z4077 u32 32),Z795,Z795⟩,Z1602,Z2476,Z3322⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,Z1058,(R u37 Z1913 37),(R u37 Z2703 37)⟩,⟨⟨Z460,(R Z3945 u32 32),Z460,Z460⟩,(R u121 Z1276 121),Z2207,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z675,Z4017,Z675,Z675⟩,Z1518,Z2362,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z840 65),Z4103,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3432⟩⟩,⟨⟨⟨Z284,Z3875,Z284,Z284⟩,Z1119,(R u101 (R u71 Z1988 71) 101),(R u56 Z2764 56)⟩,⟨⟨Z488,Z3963,Z488,Z488⟩,Z1339,Z2232,(R u121 Z2945 121)⟩,⟨⟨Z698,Z4037,Z698,Z698⟩,Z1541,Z2380,Z3211⟩,⟨⟨Z887,Z4121,Z887,Z887⟩,Z1758,Z2589,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z4151,Z919,Z919⟩,Z1858,Z2646⟩,⟨⟨(R u71 Z362 71),Z3904,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u56 Z2811 56)⟩,⟨⟨Z550,Z3985,Z550,Z550⟩,(R u92 Z1437 92),(R Z2274 u124 124),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z749 71),Z4060,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1586,(R Z2456 u64 64),Z3293⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,(R u101 Z1890 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u65 Z424 65),Z3927,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1233 u120 120),Z2161,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z599,Z4003,Z599,Z599⟩,Z1496,Z2335,(R u121 Z3136 121)⟩,⟨⟨Z799,Z4085,Z799,Z799⟩,(R u92 Z1633 92),Z2484,Z3333⟩⟩,⟨⟨⟨Z182,Z3826,Z182,Z182⟩,(R Z1070 u69 69),(R u101 Z1935 101),(R u101 Z2734 101)⟩,⟨⟨Z473,Z3949,Z473,Z473⟩,Z1282,Z2219,(R u121 Z2933 121)⟩,⟨⟨Z682,Z4022,Z682,Z682⟩,Z1528,Z2368,Z3192⟩,⟨⟨(R u65 Z849 65),Z4107,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1729,Z2545,Z3437⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1125,Z2011,Z2771⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,(R Z1364 u28 28),(R u60 Z2237 60),(R u121 Z2980 121)⟩,⟨⟨Z702,Z4041,Z702,Z702⟩,Z1545,Z2388,(R Z3234 u64 64)⟩,⟨⟨Z895,Z4129,Z895,Z895⟩,Z1765,Z2593,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z947,Z4157,Z947,Z947⟩,Z1865,Z2651⟩,⟨⟨(R u71 Z367 71),(R Z3909 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1186 56),Z2121,Z2850⟩,⟨⟨(R Z570 u28 28),Z3989,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R u92 Z1445 92) u124 124),Z2299,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z769,(R Z4067 u32 32),Z769,Z769⟩,Z1591,Z2463,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1011 92),(R u101 Z1896 101),Z2676⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,(R u57 Z1244 57),Z2167,(R u57 Z2921 57)⟩,⟨⟨Z631,Z4007,Z631,Z631⟩,Z1500,Z2345,(R u121 Z3143 121)⟩,⟨⟨Z804,Z4089,Z804,Z804⟩,Z1642,Z2488,Z3351⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,Z1076,(R u101 Z1939 101),(R u101 Z2742 101)⟩,⟨⟨Z479,Z3953,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),Z2223,(R u121 Z2937 121)⟩,⟨⟨Z687,Z4026,Z687,Z687⟩,Z1532,Z2372,Z3202⟩,⟨⟨Z859,Z4113,Z859,Z859⟩,Z1749,(R Z2562 u58 58),Z3489⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2050,Z2788⟩,⟨⟨Z520,Z3971,Z520,Z520⟩,(R u92 Z1373 92),(R u60 Z2242 60),Z2999⟩,⟨⟨(R u7 Z719 7),Z4045,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1553,Z2409,Z3245⟩,⟨⟨Z902,Z4133,Z902,Z902⟩,Z1814,Z2615,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z4140,Z908,Z908⟩,Z1846,Z2632⟩,⟨⟨(R u71 Z327 71),Z3896,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),Z2064,(R Z2800 u120 120)⟩,⟨⟨Z538,Z3978,Z538,Z538⟩,(R u92 Z1423 92),Z2254,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z736 71),Z4053,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1577 u32 32),Z2420,Z3257⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,Z1870,(R u60 Z2656 60)⟩,⟨⟨Z387,Z3920,Z387,Z387⟩,Z1210,(R Z2141 u58 58),(R u56 Z2860 56)⟩,⟨⟨(R u92 Z575 92),Z3994,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1472,(R u101 Z2313 101),Z3105⟩,⟨⟨Z788,(R Z4072 u32 32),Z788,Z788⟩,Z1598,Z2472,Z3317⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,Z1051,Z1905,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z454,Z3942,Z454,Z454⟩,(R u121 Z1270 121),Z2191,(R u57 Z2926 57)⟩,⟨⟨(R Z647 u69 69),Z4012,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1509,Z2358,Z3158⟩,⟨⟨(R u1 Z814 1),Z4094,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨Z192,Z3868,Z192,Z192⟩,Z1113,(R u37 (R u7 Z1971 7) 37),(R u56 Z2754 56)⟩,⟨⟨Z485,Z3960,Z485,Z485⟩,(R u92 Z1326 92),(R u60 Z2229 60),(R u121 Z2942 121)⟩,⟨⟨Z694,Z4033,Z694,Z694⟩,Z1538,Z2377,Z3208⟩,⟨⟨Z879,Z4118,Z879,Z879⟩,Z1754,Z2580,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z4146,Z913,Z913⟩,Z1851,Z2643⟩,⟨⟨Z334,Z3900,Z334,Z334⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R Z2805 u120 120)⟩,⟨⟨Z545,Z3982,Z545,Z545⟩,(R u92 Z1431 92),Z2262,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z745 71),Z4057,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1583,Z2432,Z3261⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u37 Z1880 37),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z418 65),Z3924,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1222,Z2148,(R u56 Z2875 56)⟩,⟨⟨(R u92 Z588 92),Z4000,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1489,(R u101 Z2322 101),(R u57 Z3112 57)⟩,⟨⟨Z796,(R Z4078 u32 32),Z796,Z796⟩,Z1603,Z2480,Z3324⟩⟩,⟨⟨⟨Z164,Z3787,Z164,Z164⟩,Z1060,(R u101 Z1932 101),(R u37 Z2716 37)⟩,⟨⟨Z462,Z3946,Z462,Z462⟩,(R u121 Z1277 121),Z2215,(R u121 Z2930 121)⟩,⟨⟨Z678,Z4018,Z678,Z678⟩,Z1519,Z2365,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z843 65),Z4104,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,Z1121,(R u101 (R u71 Z1997 71) 101),(R u56 Z2766 56)⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,Z1341,(R u60 Z2233 60),(R u121 Z2977 121)⟩,⟨⟨Z699,Z4038,Z699,Z699⟩,Z1542,Z2381,Z3231⟩,⟨⟨Z891,Z4122,Z891,Z891⟩,Z1760,Z2590,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z922,Z4152,Z922,Z922⟩,Z1860,Z2647⟩,⟨⟨(R u71 Z364 71),Z3905,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2112,(R u56 Z2815 56)⟩,⟨⟨(R Z567 u28 28),Z3986,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R u92 Z1442 92) u124 124),(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z751 71),Z4063,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1588,(R Z2458 u64 64),Z3294⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,(R u92 Z1001 92),(R u101 Z1891 101),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u65 Z427 65),Z3928,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1235,Z2164,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4004,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1497,Z2339,(R u121 Z3137 121)⟩,⟨⟨Z800,Z4086,Z800,Z800⟩,Z1635,Z2485,Z3335⟩⟩,⟨⟨⟨Z183,Z3827,Z183,Z183⟩,(R Z1072 u69 69),(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨Z476,Z3950,Z476,Z476⟩,Z1288,Z2220,(R u121 Z2934 121)⟩,⟨⟨Z684,Z4023,Z684,Z684⟩,Z1529,Z2369,Z3193⟩,⟨⟨(R u65 Z851 65),Z4108,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1732,Z2553,Z3449⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1126,(R u56 Z2028 56),Z2773⟩,⟨⟨Z499,Z3968,Z499,Z499⟩,(R Z1365 u28 28),Z2238,(R u121 Z2981 121)⟩,⟨⟨Z703,Z4042,Z703,Z703⟩,Z1546,Z2389,Z3239⟩,⟨⟨Z897,Z4130,Z897,Z897⟩,Z1773,Z2594,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z950,Z4160,Z950,Z950⟩,Z1866,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u71 Z368 71),(R Z3910 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1189 56),Z2124,(R Z2853 u120 120)⟩,⟨⟨(R Z571 u28 28),Z3990,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R u92 Z1446 92) u124 124),(R u101 Z2304 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z771,(R Z4068 u32 32),Z771,Z771⟩,Z1592,Z2464,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3774,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1016 92),(R u101 Z1898 101),Z2677⟩,⟨⟨Z443,Z3938,Z443,Z443⟩,(R u57 Z1245 57),Z2168,(R u57 Z2922 57)⟩,⟨⟨Z632,Z4008,Z632,Z632⟩,Z1505,Z2346,(R u121 Z3144 121)⟩,⟨⟨Z805,Z4090,Z805,Z805⟩,(R u92 Z1649 92),(R u57 Z2490 57),Z3352⟩⟩,⟨⟨⟨Z187,Z3833,Z187,Z187⟩,Z1103,(R u101 Z1940 101),(R u101 Z2745 101)⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,(R Z1313 u58 58),Z2224,(R u121 Z2938 121)⟩,⟨⟨Z688,Z4027,Z688,Z688⟩,Z1533,Z2373,Z3204⟩,⟨⟨Z864,Z4114,Z864,Z864⟩,Z1750,(R Z2563 u58 58),Z3500⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3884,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1141 7),Z2052,Z2796⟩,⟨⟨Z523,Z3972,Z523,Z523⟩,Z1384,(R u60 Z2243 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z720 7),Z4048,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1564,Z2411,Z3246⟩,⟨⟨Z903,Z4134,Z903,Z903⟩,Z1817,Z2616,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z4141,Z909,Z909⟩,Z1847,Z2639⟩,⟨⟨(R u71 Z330 71),Z3897,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R u57 Z2067 57),(R Z2801 u120 120)⟩,⟨⟨Z540,Z3979,Z540,Z540⟩,(R u92 Z1425 92),Z2256,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z739 71),Z4054,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1580,Z2424,Z3258⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R u37 Z1873 37),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u1 Z389 1),Z3921,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R Z2142 u58 58),(R u56 Z2863 56)⟩,⟨⟨(R u92 Z578 92),Z3997,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1474,(R u101 Z2316 101),(R u57 Z3106 57)⟩,⟨⟨Z791,(R Z4073 u32 32),Z791,Z791⟩,Z1600,Z2473,Z3319⟩⟩,⟨⟨⟨Z155,Z3782,Z155,Z155⟩,Z1054,(R u37 Z1906 37),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z456,Z3943,Z456,Z456⟩,(R u121 Z1271 121),Z2193,(R u57 Z2927 57)⟩,⟨⟨(R Z651 u69 69),Z4015,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1510,Z2359,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z817 1),Z4100,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3412⟩⟩,⟨⟨⟨Z261,Z3873,Z261,Z261⟩,Z1114,(R u37 (R u7 Z1973 7) 37),Z2758⟩,⟨⟨Z486,Z3961,Z486,Z486⟩,Z1331,Z2230,(R u121 Z2943 121)⟩,⟨⟨Z695,Z4034,Z695,Z695⟩,Z1539,Z2378,Z3209⟩,⟨⟨Z881,Z4119,Z881,Z881⟩,Z1755,Z2586,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,Z4147,Z914,Z914⟩,Z1852,Z2644⟩,⟨⟨(R u7 Z339 7),Z3901,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R u121 Z2102 121),Z2806⟩,⟨⟨Z546,Z3983,Z546,Z546⟩,(R u92 Z1432 92),Z2264,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z746 71),Z4058,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1584,Z2434,Z3262⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z992 u28 28),(R u37 (R Z1888 u5 5) 37),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z421 65),Z3925,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1225,Z2150,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u92 Z591 92),Z4001,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1494,Z2325,(R u57 Z3118 57)⟩,⟨⟨Z797,Z4080,Z797,Z797⟩,Z1604,Z2482,Z3325⟩⟩,⟨⟨⟨Z178,Z3791,Z178,Z178⟩,Z1064,(R u101 Z1933 101),(R u101 Z2729 101)⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,(R u121 Z1279 121),Z2217,(R u121 Z2931 121)⟩,⟨⟨Z679,(R Z4019 u32 32),Z679,Z679⟩,Z1520,Z2366,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z845 65),Z4105,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1712,Z2541,Z3434⟩⟩,⟨⟨⟨Z290,Z3877,Z290,Z290⟩,Z1123,(R u101 (R u71 Z1999 71) 101),(R u56 Z2767 56)⟩,⟨⟨Z491,(R Z3965 u32 32),Z491,Z491⟩,(R Z1362 u28 28),(R u60 Z2235 60),(R u121 Z2978 121)⟩,⟨⟨Z700,Z4039,Z700,Z700⟩,Z1543,Z2382,(R Z3232 u64 64)⟩,⟨⟨Z892,Z4123,Z892,Z892⟩,Z1761,Z2591,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4153,Z926,Z926⟩,Z1861,(R u56 Z2648 56)⟩,⟨⟨(R u71 Z365 71),Z3906,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,Z2117,Z2843⟩,⟨⟨Z568,Z3987,Z568,Z568⟩,(R (R u92 Z1443 92) u124 124),(R u37 Z2285 37),(R u121 Z3040 121)⟩,⟨⟨Z758,Z4064,Z758,Z758⟩,Z1589,(R Z2460 u64 64),Z3300⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1004 92),(R u101 Z1892 101),(R u56 Z2666 56)⟩,⟨⟨(R u65 Z430 65),Z3929,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1239 57),Z2165,(R u57 Z2919 57)⟩,⟨⟨Z628,Z4005,Z628,Z628⟩,Z1498,Z2341,(R u121 Z3138 121)⟩,⟨⟨Z802,Z4087,Z802,Z802⟩,(R u92 Z1637 92),Z2486,Z3337⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,(R Z1073 u69 69),(R u101 Z1937 101),(R u101 Z2738 101)⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),Z2221,(R u121 Z2935 121)⟩,⟨⟨Z685,Z4024,Z685,Z685⟩,Z1530,Z2370,Z3199⟩,⟨⟨(R u65 Z854 65),Z4109,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1734,Z2554,Z3458⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1127,Z2033,Z2784⟩,⟨⟨Z503,Z3969,Z503,Z503⟩,(R Z1366 u28 28),(R u60 Z2239 60),(R u121 Z2982 121)⟩,⟨⟨Z704,Z4043,Z704,Z704⟩,Z1547,Z2392,Z3240⟩,⟨⟨Z899,Z4131,Z899,Z899⟩,Z1799,Z2595,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,Z4161,Z952,Z952⟩,Z1867,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z369 71),Z3914,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1195 56),Z2130,(R Z2855 u120 120)⟩,⟨⟨(R Z572 u28 28),Z3991,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1447,(R u101 Z2307 101),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z776,(R Z4069 u32 32),Z776,Z776⟩,Z1594,Z2467,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u101 Z1899 101),Z2683⟩,⟨⟨Z450,Z3939,Z450,Z450⟩,(R u57 Z1248 57),Z2169,(R u57 Z2923 57)⟩,⟨⟨Z635,Z4009,Z635,Z635⟩,Z1506,Z2348,(R u121 Z3149 121)⟩,⟨⟨Z806,Z4091,Z806,Z806⟩,(R u92 Z1650 92),(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,Z1105,(R u101 Z1941 101),(R u101 Z2746 101)⟩,⟨⟨Z482,Z3955,Z482,Z482⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2226 60),(R u121 Z2939 121)⟩,⟨⟨Z689,Z4028,Z689,Z689⟩,Z1534,Z2374,Z3205⟩,⟨⟨Z869,Z4115,Z869,Z869⟩,Z1751,(R Z2565 u58 58),Z3505⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3885,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1145 7),Z2055,Z2797⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,Z1393,Z2250,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z723 7),Z4049,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1566,Z2414,Z3247⟩,⟨⟨Z904,Z4135,Z904,Z904⟩,Z1818,Z2626,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376139 ok2376139)
