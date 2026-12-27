import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s830397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (lf 1026919682362613892) (lf 127008023060679) (lf 7449976939)) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (lf 3288686605) (lf 14430150867) (lf 2056439)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447603) (lf 119311307448473) (lf 1139548161054703804)) (node (node (lf 2214846487) (lf 2064463) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 107598678076773038304280612) (lf 3408169))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 7969930299079227113608) (lf 139104396091627)) (node (node (lf 10805715081) (lf 102264782405656) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 119311307530389) (lf 16712114405)) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 9224371956933029675162) (lf 3219847)) (node (node (lf 2214846489) (lf 15436873830) (lf 2214846489) (lf 2214846489)) (lf 34638576148527) (lf 1892455) (lf 3506485))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (lf 89464347826477860678582308) (lf 5436448781) (lf 1080995317913600174)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 103367511432038939215151174) (lf 16712130791)) (node (node (lf 101715631349909) (lf 1835203) (lf 101715631349909) (lf 101715631349909)) (lf 9076653869361651826838) (lf 12913148743045081579550) (lf 3383707)) (node (lf 12013838499) (lf 680003) (lf 8781695141208057757862) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716705222793) (lf 1827023) (lf 1007735)) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 48934106505241) (lf 1121530463204868280)) (node (node (lf 120407194820755) (lf 16107765832) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 1859683) (lf 3473689)) (node (lf 55528894308389) (lf 117111747322053) (lf 136904835915977) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 1646665) (lf 16040960235)) (node (node (lf 1433745) (lf 1835143) (lf 1433745) (lf 1433745)) (lf 7315267597) (lf 14430134419) (lf 2056419)) (node (node (lf 84023517438318590189256710) (lf 117659958689846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447589) (lf 136904298930329) (lf 1007727)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 9224227823600260169882) (lf 107598678076773038304034852) (lf 3522857))) (node (node (node (lf 78582687194285503361908741) (lf 3539301) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 8560262142083443753096) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 119311307415701) (lf 16980549845)) (node (node (lf 84626873552489231146975240) (lf 126456320278586) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93694038668630720082395158) (lf 1567303803656110156) (lf 3285391)) (node (node (lf 123705863954585) (lf 126459138850916) (lf 123705863954585) (lf 123705863954585)) (lf 105015844192430) (lf 108203214782563847118798886) (lf 3424567))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 89464347826477860678565896) (lf 14832771277) (lf 132507057856721)) (node (node (lf 5704425491) (lf 11274936360) (lf 5704425491) (lf 5704425491)) (lf 3691421747) (lf 119311441748119) (lf 16577781943)) (node (node (lf 101715631349897) (lf 1966275) (lf 101715631349897) (lf 101715631349897)) (lf 31339772813353) (lf 1008928926708908190) (lf 3162383)) (node (lf 12013887651) (lf 1728707) (lf 1908841) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 11275395112) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 123709085556937) (lf 1007715)) (node (node (lf 117108257235077) (lf 13893009460) (lf 117108257235077) (lf 117108257235077)) (lf 12550824099) (lf 119311441764553) (lf 1007675)) (node (node (lf 2214813717) (lf 14228774996) (lf 2214813717) (lf 2214813717)) (lf 101716973658265) (lf 7181492323) (lf 3277083)) (node (lf 55528894275589) (lf 117111478853765) (lf 132506789388489) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 99135754527527676485877828) (lf 16846282987)) (node (node (lf 1433759) (lf 1966215) (lf 1433759) (lf 1433759)) (lf 1351139265060569100) (lf 46734814781461) (lf 1859763)) (node (node (lf 118207768879251) (lf 16107618358) (lf 118207768879251) (lf 118207768879251)) (lf 6936804533563976614036) (lf 6376104027) (lf 909407)) (node (node (lf 12819095707) (lf 16913170516) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 130307766132901) (lf 3440941))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 1794253) (lf 1957999)) (node (node (lf 1812127763) (lf 15033630744) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 8117540287063797563540) (lf 16443416757)) (node (node (lf 84628054252200188107210760) (lf 13422362691) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407757334) (lf 123709890928845) (lf 3391749)) (node (node (lf 1335331) (lf 16108011622) (lf 1335331) (lf 1335331)) (lf 516153) (lf 128108608643271) (lf 3178809))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 15906611405) (lf 1085498367919390896)) (node (node (lf 5704458261) (lf 15033761832) (lf 5704458261) (lf 5704458261)) (lf 3959873587) (lf 8191327264458147414166) (lf 136905775325369)) (node (node (lf 7969822186296669536392) (lf 2064579) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 123709890961617) (lf 3293455)) (node (lf 55528088969251) (lf 55530505183301) (lf 57731139051561) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 12214919222) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959808043) (lf 132505178546321) (lf 811059)) (node (node (lf 954846693886673028) (lf 125356405981236) (lf 954846693886673028) (lf 954846693886673028)) (lf 31339638579221) (lf 136904298930391) (lf 16980598971)) (node (node (lf 6241394709) (lf 1835215) (lf 6241394709) (lf 6241394709)) (lf 833265998702641304) (lf 15772459235) (lf 3522845)) (node (lf 99517145063557) (lf 8412670172896167502018) (lf 128108474212521) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (lf 88859811120685952352403462) (lf 128106595147973) (lf 7315742821)) (node (node (lf 1187857) (lf 2064519) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 102762974708232082422267924) (lf 7852564565)) (node (node (lf 118209782145171) (lf 13087752250) (lf 118209782145171) (lf 118209782145171)) (lf 9002857884217955877012) (lf 14967087323) (lf 14093861976347205419070)) (node (node (lf 8191210140627843104918) (lf 16107880534) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309023) (lf 8707908163813707907236) (lf 3375413))) (node (node (node (lf 73735) (lf 3178861) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 12013707411) (lf 16644243480) (lf 12013707411) (lf 12013707411)) (lf 3288670225) (lf 9003002018649834291348) (lf 974903)) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (lf 7010591510958326464662) (lf 1008927827197329612) (lf 3482023)) (node (node (lf 6644129827) (lf 2064624) (lf 6644129827) (lf 6644129827)) (lf 401441) (lf 127008828350631) (lf 3440955))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (lf 101716705222821) (lf 778319) (lf 1007733)) (node (node (lf 3556941829) (lf 16644374568) (lf 3556941829) (lf 3556941829)) (lf 3959840787) (lf 9076798001593970114710) (lf 1121531563521933496)) (node (node (lf 3959676955) (lf 117661166649416) (lf 3959676955) (lf 3959676955)) (lf 3825541145) (lf 1013431976714764448) (lf 3277079)) (node (lf 3557105701) (lf 55531042086981) (lf 128108608659625) (lf 3457353))) (node (node (node (lf 106501) (lf 13422362631) (lf 106501) (lf 106501)) (lf 129204361715875) (lf 5839167571) (lf 2056437)) (node (node (lf 30238247673875) (lf 16912908340) (lf 30238247673875) (lf 30238247673875)) (lf 11363716797751741530132) (lf 123709622493385) (lf 139105067049149)) (node (node (lf 1279072873855795220) (lf 1966159) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 34638576050203) (lf 15772442787) (lf 3260711)) (node (lf 810740302977712260) (lf 1630279) (lf 136904835670185) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (lf 1368103) (lf 7896134315035445444742) (lf 7315742763)) (node (node (lf 647185) (lf 14362001415) (lf 647185) (lf 647185)) (lf 7315267627) (lf 14698586323) (lf 2023651)) (node (node (lf 47832446984211) (lf 12214460470) (lf 47832446984211) (lf 47832446984211)) (lf 101716973740181) (lf 136903762026649) (lf 1139548161054572732)) (node (node (lf 2080595991) (lf 2064591) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029098) (lf 107598382910851810972958756) (lf 3424553))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 8560226109437932765320) (lf 139104127639781)) (node (node (lf 11879456905) (lf 10201096216) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 121510330785941) (lf 16712114389)) (node (node (lf 13745439023113) (lf 117660227125306) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 1810525) (lf 3227907)) (node (node (lf 270361) (lf 1966304) (lf 270361) (lf 270361)) (lf 34638576148511) (lf 61029942616103) (lf 3522869))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 89464347790445215167578120) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (lf 97318457376912) (lf 103367511432038939215151126) (lf 16712130775)) (node (node (lf 119307817394325) (lf 15302418532) (lf 119307817394325) (lf 119307817394325)) (lf 9076653868811560468630) (lf 123710025195735) (lf 3178761)) (node (lf 15235063971) (lf 811075) (lf 9076843046387410583718) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 10200743943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6789194545579406164104) (lf 1958095) (lf 974947)) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 48933972287513) (lf 2056315)) (node (node (lf 119857371898002) (lf 16644636744) (lf 119857371898002) (lf 119857371898002)) (lf 101717107875993) (lf 6913040483) (lf 3490073)) (node (lf 55528088969221) (lf 125907840344261) (lf 136904835915945) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 40136939708425) (lf 16846266603)) (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 7315169293) (lf 14698569875) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 15033876534) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103916265447573) (lf 136903761928345) (lf 1007711)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 130307766132963) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 876635) (lf 139104127590605)) (node (node (lf 1204243) (lf 13892780056) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 121510330671253) (lf 16980549813)) (node (node (lf 84628054144109948558278664) (lf 16107651130) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730989123407855654) (lf 123709890978005) (lf 3318163)) (node (node (lf 123705863905425) (lf 16107995236) (lf 123705863905425) (lf 123705863905425)) (lf 105015844192414) (lf 108203214755541699262988326) (lf 3473719))) (node (node (node (lf 13745036271621) (lf 3473779) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824421) (lf 15906513101) (lf 132507057856689)) (node (node (lf 46732801122323) (lf 13892911144) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 122610110881943) (lf 16577650871)) (node (node (lf 6789122479188201341064) (lf 2031683) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 1004422578034032798) (lf 3211535)) (node (lf 8338730055520019054755) (lf 1859779) (lf 57731273498697) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 12080021511) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 132506252353741) (lf 1007699)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 136903762043093) (lf 8255135803)) (node (node (lf 2214813709) (lf 14362001487) (lf 2214813709) (lf 2214813709)) (lf 136901614280873) (lf 6913024035) (lf 3391773)) (node (lf 99517145063587) (lf 125907571875973) (lf 132506789388457) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 99135754527523827993837576) (lf 16040943787)) (node (node (lf 1695903) (lf 2031623) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 102762974726248130400632900) (lf 1728691)) (node (node (lf 100615985504407) (lf 16644489270) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759972) (lf 6241869851) (lf 909375)) (node (node (lf 12819095703) (lf 15034138710) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 128108474179749) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 1925325) (lf 7449960551)) (node (node (lf 5570256915) (lf 125354526933016) (lf 5570256915) (lf 5570256915)) (lf 401455) (lf 9003002018649834406036) (lf 2023543)) (node (node (lf 84628054252200188107194376) (lf 13423370312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730988573316399126) (lf 139103322218709) (lf 3416479)) (node (node (lf 2886000675) (lf 16644882534) (lf 2886000675) (lf 2886000675)) (lf 516145) (lf 128108608643239) (lf 3277113))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222823) (lf 14832738445) (lf 1085498367650955440)) (node (node (lf 29138736029701) (lf 125355600674856) (lf 29138736029701) (lf 29138736029701)) (lf 3691405347) (lf 9076798002144061571222) (lf 136905641238713)) (node (node (lf 7969822190145161576584) (lf 13422420040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 123709890896033) (lf 3326223)) (node (lf 3557072931) (lf 55531042054213) (lf 132506789404901) (lf 3375433))) (node (node (node (lf 7379382255801213173892) (lf 12482723847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3959775267) (lf 132506252353681) (lf 679987)) (node (node (lf 7822230218758660702340) (lf 126455917625396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339638464533) (lf 123709622509721) (lf 16846250171)) (node (node (lf 6241394701) (lf 15302516836) (lf 6241394701) (lf 6241394701)) (lf 1116994424628740248) (lf 15369789603) (lf 3359011)) (node (lf 125906229469349) (lf 7822338331541218279556) (lf 136905372803273) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 96218610196643) (lf 119310502125705) (lf 7315693645)) (node (node (lf 2214731785) (lf 92369177608216) (lf 2214731785) (lf 2214731785)) (lf 91277957943850287122169894) (lf 102762974726246480931749908) (lf 7852564533)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (lf 9002857885867424645268) (lf 16846135515) (lf 3162371)) (node (node (lf 1318945) (lf 16644751446) (lf 1318945) (lf 1318945)) (lf 516151) (lf 9003056068993060733092) (lf 3391797))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (lf 57727649128487) (lf 1679437) (lf 132507192090855)) (node (node (lf 14161191059) (lf 16912678936) (lf 14161191059) (lf 14161191059)) (lf 401425) (lf 1761367) (lf 7986798679)) (node (node (lf 119307280507029) (lf 14362001475) (lf 119307280507029) (lf 119307280507029)) (lf 9076653869361651925158) (lf 1826911) (lf 3514795)) (node (node (lf 87650737709102135901454371) (lf 2064632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969377509408) (lf 135805726941351) (lf 3473723))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (lf 97318121808009) (lf 909391) (lf 958563)) (node (node (lf 5704425477) (lf 16912810024) (lf 5704425477) (lf 5704425477)) (lf 12282405043) (lf 1777753) (lf 1121531563521802424)) (node (node (lf 3959644179) (lf 15034024008) (lf 3959644179) (lf 3959644179)) (lf 11511025036863824265240) (lf 1013431976714698912) (lf 3375385)) (node (lf 2751766533) (lf 46734412128261) (lf 136905372803303) (lf 3490121))) (node (node (node (lf 630797) (lf 13422878792) (lf 630797) (lf 630797)) (lf 128654538793122) (lf 6107603027) (lf 2007267)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 93091568007182266614972436) (lf 136904298930389) (lf 139104664527037)) (node (node (lf 1279072873453092876) (lf 1966287) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 67623924883483) (lf 8634112179769926238370) (lf 3309863)) (node (lf 1026919682362613922) (lf 56630687899719) (lf 9150666052579048063176) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (lf 30239321546787) (lf 8486430125394151096454) (lf 7181459499)) (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315218469) (lf 14295916691) (lf 2023635)) (node (node (lf 47832447049751) (lf 13893025846) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995749) (lf 136904298930377) (lf 1139548160517701820)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 9224227824150620029082) (lf 107598678058756990325784612) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 8560262138234951729288) (lf 139104396091621)) (node (node (lf 14026940553) (lf 13087473688) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 121510599237829) (lf 16712114357)) (node (node (lf 31337759301653) (lf 15033909306) (lf 31337759301653) (lf 31337759301653)) (lf 34638307581975) (lf 6241869909) (lf 3252619)) (node (node (lf 270353) (lf 2031840) (lf 270353) (lf 270353)) (lf 4228341815) (lf 61029808365607) (lf 3359031))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (lf 89464347826474012186542088) (lf 7315628109) (lf 132507192107217)) (node (node (lf 46730922074131) (lf 13087604776) (lf 46730922074131) (lf 46730922074131)) (lf 131953275027600) (lf 103367511405016791359471638) (lf 16712130743)) (node (node (lf 101715094446217) (lf 15435874371) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 123710025162911) (lf 3211529)) (node (lf 11476983971) (lf 1614019) (lf 9076870068535266164902) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 10201653272) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 1712209) (lf 974931)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 1549287205854838808) (lf 1007723)) (node (node (lf 119859250970779) (lf 16913072200) (lf 119859250970779) (lf 119859250970779)) (lf 136901614297257) (lf 7181475939) (lf 3522841)) (node (lf 6778429477) (lf 112713432342661) (lf 128108608430249) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 48933166948361) (lf 15906726059)) (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 1351106279309082636) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 87421443301523) (lf 125356540198966) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 8265118743802991411352) (lf 1007679)) (node (node (lf 14966595743) (lf 16107864148) (lf 14966595743) (lf 14966595743)) (lf 12685099188) (lf 128108474425541) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 1080994218402152652)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 134704470204565) (lf 16443547861)) (node (node (lf 84628054252200188107210772) (lf 16644522042) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855638) (lf 139103322218715) (lf 3326211)) (node (node (lf 88521290481808) (lf 16644866148) (lf 88521290481808) (lf 88521290481808)) (lf 105015844126878) (lf 108203214782563847118569510) (lf 3506487))) (node (node (node (lf 22541129293829) (lf 3506547) (lf 22541129293829) (lf 22541129293829)) (lf 101716168335525) (lf 14832738501) (lf 1085498367919587536)) (node (node (lf 1677893637) (lf 116559507521576) (lf 1677893637) (lf 1677893637)) (lf 3557187619) (lf 119311441649815) (lf 136905775456473)) (node (node (lf 7969714099905612644488) (lf 2031811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655849) (lf 123710025212113) (lf 3244303)) (node (lf 1351717) (lf 1613893) (lf 57731273498665) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 12080701492) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 132506252353737) (lf 1007667)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 119311441764505) (lf 16980599019)) (node (node (lf 6241394715) (lf 14362992726) (lf 6241394715) (lf 6241394715)) (lf 136901614280857) (lf 106993846205060452603936802) (lf 3440925)) (node (lf 125905424130211) (lf 125908377247941) (lf 136904835899593) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 99135754527527676485877768) (lf 9224444023324234498218)) (node (node (lf 1695919) (lf 2031751) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 102762089264516544363790356) (lf 9224480056518695862450)) (node (node (lf 118208171548823) (lf 16912924726) (lf 118208171548823) (lf 118208171548823)) (lf 9002857885867424759956) (lf 6107586587) (lf 778303)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 516155) (lf 9003074085041039229124) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 1794255) (lf 7449960495)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 9002984002601856041108) (lf 974951)) (node (node (lf 88520954929301) (lf 1695939) (lf 88520954929301) (lf 88520954929301)) (lf 101717107957911) (lf 139103322218701) (lf 3424517)) (node (node (lf 3422871587) (lf 16913317990) (lf 3422871587) (lf 3422871587)) (lf 516129) (lf 128108608413863) (lf 3359035))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824393) (lf 663631) (lf 1085497268139327664)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 9076770979996205891734) (lf 136904835801273)) (node (node (lf 7969822190145161560200) (lf 13893173320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 123709622460577) (lf 3211543)) (node (lf 6778298403) (lf 46734143692805) (lf 136904835916005) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7181131819) (lf 8265082710607389065360) (lf 111830139851395718072385586)) (node (node (lf 954862087049461892) (lf 16107601972) (lf 954862087049461892) (lf 954862087049461892)) (lf 11363446580124630417428) (lf 136903762043081) (lf 16846119099)) (node (node (lf 6241296397) (lf 15435874383) (lf 6241296397) (lf 6241296397)) (lf 1116994424494424216) (lf 15772475619) (lf 3211559)) (node (lf 125905424130181) (lf 8412634141899923931268) (lf 136905372803241) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3228003) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 128106595147913) (lf 1639370194860933196)) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 102762974726248130400518164) (lf 7852433461)) (node (node (lf 6715326495144419672198) (lf 12482895930) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 14832853147) (lf 3187075)) (node (node (lf 2214846489) (lf 16913186902) (lf 2214846489) (lf 2214846489)) (lf 516143) (lf 9003074083391570215076) (lf 3424565))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 31338833174537) (lf 6241787981) (lf 132507192090799)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 52232775720983) (lf 7986798647)) (node (node (lf 119307280507017) (lf 14362894422) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651925142) (lf 6376087639) (lf 3522821)) (node (lf 11208532131) (lf 565315) (lf 9076870068535266394310) (lf 3506491))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 101716168319113) (lf 1712335) (lf 958547)) (node (node (lf 5704687637) (lf 100067638165556) (lf 5704687637) (lf 5704687637)) (lf 12550840499) (lf 48934106603593) (lf 9187586568371679461560)) (node (node (lf 6107389979) (lf 125357748158536) (lf 6107389979) (lf 6107389979)) (lf 101717107974313) (lf 1013431976446263456) (lf 3408153)) (node (lf 6778331173) (lf 55531042021381) (lf 132506789404873) (lf 3539273))) (node (node (node (lf 13691363460) (lf 1695879) (lf 13691363460) (lf 13691363460)) (lf 128655344124075) (lf 5704933395) (lf 2007251)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 11363716796102272647188) (lf 123709622493337) (lf 139104127525053)) (node (node (lf 1279072873855746060) (lf 2031695) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 11585104751532957909034) (lf 1876069) (lf 3326247)) (node (lf 1026913085091496068) (lf 98530627489893313900199942) (lf 8855486620552901755048) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 548869) (lf 548869)) (lf 56627600613411) (lf 8486466157489704943750) (lf 109412288176133265261609002)) (node (node (lf 1302673) (lf 1835015) (lf 1302673) (lf 1302673)) (lf 3288637453) (lf 14698602707) (lf 2023603)) (node (node (lf 84022336846697872777953286) (lf 116560447045686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996995733) (lf 123709622395033) (lf 1139544861982818492)) (node (node (lf 6375596055) (lf 15034122324) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 107598678076771388835266596) (lf 3506473))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (lf 100617059360931) (lf 8560262142083443769480) (lf 132507057823949)) (node (node (lf 11879587985) (lf 109961363914776) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 121510599237781) (lf 16980549861)) (node (node (lf 31337759301641) (lf 125356808634426) (lf 31337759301641) (lf 31337759301641)) (lf 65424633159703) (lf 6241820749) (lf 3260675)) (node (node (lf 2214797329) (lf 2064608) (lf 2214797329) (lf 2214797329)) (lf 105015911309487) (lf 108203214782563847118798918) (lf 3408183))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (lf 89464347826477860678582280) (lf 14027432133) (lf 132507192107185)) (node (node (lf 3556941843) (lf 109962437656616) (lf 3556941843) (lf 3556941843)) (lf 1466419) (lf 103367511432038939215052822) (lf 16577781975)) (node (node (lf 119307280490633) (lf 1966147) (lf 119307280490633) (lf 119307280490633)) (lf 3825655861) (lf 1008928926708973774) (lf 3227913)) (node (lf 15235080355) (lf 1630403) (lf 9076870067985174806694) (lf 3440961))) (node (node (node (lf 110512261111941) (lf 11274616839) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 1513254010252525584) (lf 974899)) (node (node (lf 99516071190661) (lf 12080242740) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 123709622509781) (lf 1007707)) (node (node (lf 119859250946194) (lf 14227767375) (lf 119859250946194) (lf 119859250946194)) (lf 136901614297241) (lf 6778806307) (lf 3195163)) (node (lf 6778298373) (lf 125908377215173) (lf 136905372803301) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (lf 30239724199971) (lf 57729259970569) (lf 16040943843)) (node (node (lf 1433735) (lf 1966087) (lf 1433735) (lf 1433735)) (lf 1351139265060618276) (lf 1744981) (lf 1859795)) (node (node (lf 100615582834835) (lf 126456051843126) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 1794139) (lf 974911)) (node (node (lf 10671579287) (lf 16644735060) (lf 10671579287) (lf 10671579287)) (lf 16912982196) (lf 130307766132933) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 1695949) (lf 1135037413930598604)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 9003002018649834406084) (lf 16443547829)) (node (node (lf 84628054252196339615170568) (lf 16912957498) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104703966975552176150) (lf 139103053766869) (lf 3350935)) (node (node (lf 123156108132496) (lf 16913301604) (lf 123156108132496) (lf 123156108132496)) (lf 105015575691422) (lf 108203214782563297027211302) (lf 3522871))) (node (node (node (lf 40133315338245) (lf 3539315) (lf 40133315338245) (lf 40133315338245)) (lf 92919941079177) (lf 15906480325) (lf 1085498367919587504)) (node (node (lf 3556974613) (lf 117659019165736) (lf 3556974613) (lf 3556974613)) (lf 3557187603) (lf 9076798002144061571270) (lf 136905775456441)) (node (node (lf 7969822190145161576596) (lf 2064451) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655833) (lf 123710025113761) (lf 3260687)) (node (lf 29139809902627) (lf 46734412161093) (lf 57731273269289) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 12214255623) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 123709085524113) (lf 811091)) (node (node (lf 810731505810817156) (lf 15033860148) (lf 810731505810817156) (lf 810731505810817156)) (lf 31339638579237) (lf 123709622509769) (lf 16980599003)) (node (node (lf 2214764557) (lf 1835087) (lf 2214764557) (lf 2214764557)) (lf 136901614182553) (lf 15504023779) (lf 3490077)) (node (lf 125906229436579) (lf 125908377182341) (lf 136904835899561) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 99135754527527676485861384) (lf 1941613)) (node (node (lf 927837191354318982) (lf 2064391) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 102762974726248130400632852) (lf 2007157)) (node (node (lf 118209782161559) (lf 12482797626) (lf 118209782161559) (lf 118209782161559)) (lf 9002839869819446395028) (lf 104576584825608357357961242) (lf 7449862207)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 4228309039) (lf 9003074085041039229092) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (lf 31338833174565) (lf 1925327) (lf 7449927727)) (node (node (lf 10403094675) (lf 16107372568) (lf 10403094675) (lf 10403094675)) (lf 401449) (lf 9003002017000365523092) (lf 974935)) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 139103053717709) (lf 3449251)) (node (node (lf 6644097059) (lf 2031856) (lf 6644097059) (lf 6644097059)) (lf 466993) (lf 131407143526567) (lf 3391803))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160359) (lf 647239) (lf 974965)) (node (node (lf 46732801155093) (lf 16107503656) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 9076798002144061472918) (lf 1121531563521933528)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 1013431976714764496) (lf 3227927)) (node (lf 55528894275619) (lf 55530236715013) (lf 128108608659657) (lf 3424585))) (node (node (node (lf 139277) (lf 1597575) (lf 139277) (lf 139277)) (lf 10994736881380318601250) (lf 1728595) (lf 2023669)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 11363716797751741530148) (lf 136903762043033) (lf 139105067180221)) (node (node (lf 1279039888104259596) (lf 15436734566) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 1531963) (lf 15504007331) (lf 3227943)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 132506789159081) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 8560262142083443769540) (lf 132507057873125)) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 121510599237843) (lf 16980582645)) (node (node (lf 7895918115861830975622) (lf 13893058618) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772796967) (lf 16846151899) (lf 3195139)) (node (node (lf 270367) (lf 15302656100) (lf 270367) (lf 270367)) (lf 516127) (lf 9003074085041038983332) (lf 3473717))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (lf 89462576903014139050622984) (lf 7315529805) (lf 132507192058031)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 52232641470487) (lf 7986667575)) (node (node (lf 88520954912905) (lf 1835075) (lf 88520954912905) (lf 88520954912905)) (lf 9076626847213796245654) (lf 6376054815) (lf 3547567)) (node (lf 11476967587) (lf 581699) (lf 9076870068535266394278) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 1695943) (lf 958515)) (node (node (lf 46732801122309) (lf 102266661453876) (lf 46732801122309) (lf 46732801122309)) (lf 12148170915) (lf 48934106603545) (lf 1121531562716496056)) (node (node (lf 10404369013426501148690) (lf 126457259802696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107974297) (lf 1013430876934635680) (lf 3424537)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 132506789404841) (lf 3162443))) (node (node (node (lf 253969) (lf 14227767303) (lf 253969) (lf 253969)) (lf 128655344099490) (lf 6107619411) (lf 2007219)) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (lf 11363716797751741415444) (lf 136903762026697) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 2031823) (lf 1302559) (lf 1302559)) (lf 11585104751532957909018) (lf 107598678076773038304280644) (lf 3375401)) (node (lf 1026919682161262724) (lf 98531217785703672605851654) (lf 1925227) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p830397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29361b7836911ed292e47281f312b92926236855e948f038c00e4a458522161c521c7911483214c4114919923221d400e4a2f813a026c0128023004228bc3b5878f02fa11141484a35810200143aa87210f1609dc4f9807f0102012c026877906420c9404e809b0046008451a817d145e1daa51bc0eb0a02054251ac07f0102012c026877906420c9404e809b004a008422282910f1e28be39987c50775287650e850312c528b635586b11321287650c80eb02a128661b6836911b110ae2f8836903e609a213bc42b02ba09da4f9c7e10ece020c03f80070006057c13a842c93b30bd43ce87370eda1e440be8291088a144c301842c8ef300140018001020e08543ac8303907a1de2180c69706020c0c480830d86c21b1436d43038d2e0c0c4ab869912ba0c04368895f12ca0c3436688c70716246c32f85790346229c1b689d90dc11b4636085d50dad1b361b585ef0dc10c06181895712ca0c341c5891b0d32257434b865f1266286418086830d0e1b0436286d10d9a257c4808579118e07cc2cb83170b3618ac01a83f286030c0c4ab869912ba1a5c18089f29433068c4538a118a12256a2bcc39313d90c06181895712ca0c341c5891b0d32257434b865f0cae2554499834506da0dac1b0830106121b5445388c71202068c15b839313da0eec4af87c30ade1d042cd85970f4a113c31186f7065a10e434a8101090e2562186c30312ae1a644ae89650d2e2554499830d0af21b5450c86890dda1bbc21c862b0e0e11342ca45798af20c0c4ab869912ba1a5c4f9c6d913b3179c4b04579861a0c0c4ab869912ba259434b887b12aa24cc34086870d861b443818701062a0c4c3118a1113aa0384286430d8d2e0c0c4ab869912ba15e4499895512ca276434086890dda1bbc36d8439061a18ac2ce844d0e0d15e618189570d3225744b2869712aa24cc4f98a1d0d021bb436b85910af21c1a50ec69912ba259450cc69712aa24cc4ec49f38606255c34c895d12ca1a5c4aa893306321a344ecc7030e02188c2bcc9d512b50c0e50c836d06d60d8445388c7120228b418189f3034628da181ca2d060628641b0890106d6231c1b688a7143a28bc34b8955126628d434589650e061c044ec860d034628dc1c883930706246a251c9e90efd0c0e5168933145e21ec076801d14320c0c520869712aa290c251896513b21bb42bc86949487287434b8a450d16290a522c69712aa24cc25789650e061c1c37686ef089e10e2520ca1d0d2e1a044ad8a4114871c0c4b24a418a66259251ac87b12660c6425984b51422113401b83f49433287434b8a1b12b2286445389f501d61a1c18a4a1b8d8613ac36d4a19926621ec34b8a2f143a048425d8a191436240250cc2db0d8a28e41898315037a286250dc65f0cae04041a7839b065a1e943a0877f145a287434b887b12661b6c37086870d8217241898a1b12be0734463820d056e090250ec697143a0c2c07588a7146a1b04362895f1202256c27d86e10346197c1cd89610bea27b44634a35943a0c2c34b8a34947f04b451ec7a510ba1d6a51dc085085a1d2c515c8570fc12876517869710f624cc50e890105b60d8436283170db21b6c4fa81cd138e28ac2e484eb114e231c1ac82b712ca0e2c48d8a39040609043c187370f8e0e541dd4a3986760cfc0c9811e943b28bc34b887b126628741a2834d069e231c45389c713ea1a1c18b4a1d8d2e28743438301146b28b436d4a1d8d2e2874515831706da068c4534a2b8d2e0c244b28a2b03461a144fa88a6943b28bc34b865f0cae21ec4998a35138e0c2446382b712ca0e2c48d839313da0eec4af87c30d821d0436d89f50f4a13ac4538a1d065928d634b831706d6231c15b8a35073628de34b865f13da257c36086d70bb6258251ac36d114e197c32b84eb12b204044b2838b12360e4c1dd89eb065928ce2f386d6946313ec5144a2f92ca28bc299895a945f1a5c0728485096628b627d895a9457068c453895b0a0628a629984b2944f1b042ea86d8944b140c36e4a2389021352510c2e101ca0c524f9c2db05ba27cc48047af8e7e1eba50fc15706fd216e42e885a943b04044ac4a1b86260c5407289c6943300cc00e4a1785b60cf250ac6f10d29284e17082df003928460f781f700391ea642987a89003214c4004a0f89061a523d1c73f0f45283624084ce8f371e6c505c8590eb928263fc87a0940f038c24284b2940b1abc43d893301d6039c070801d0ae6166c2cb844f07e5280e0d580969403211433a4753810a018c3a488550e851cbe042872f0ea527fe0ec82f693fb078417b47f98e761fe24fdc6a50bea27ba4fcc47912b127de1b389f58a061a8c36d49f38726246a4f8c3610db127be1b586d89057217441549ed8d7a0d3415b820d07760cac4f5c7c313d321743d249e78bea1b624f2c8530f8d278e0be817900f2056c0ac87258012021438f88570e951c8e00487250e4527863cf89df908620924eec2c905f1276e1dd87c98e7e1f224ecc52f0a6e10e24ebc8590fe5275629685350871274e1ec89d1801210b439188510fc5273e29986fe939b1cdc3ce49cb88e60b0432949c990b21e6a4e3c1eb03e200724e2c5df044a09aa24ec91b124e24841e98492892b125432e849c93870f9c25749c186260c5407080e703d600724dfc34711ed26f61a3834f1139) (q (ReplayFast.packedGroup 6 0x28d634784b290230a4440887f4945f1bb4509c6ef0871284623685070abd27662f1895d12be158c2c249c184d606f413649339412126243dc6a309fe1b5c45b88ab10ca22941bc842708da22c2412c4db09ea126423c88ae8fcb1b1436e46e18a161b7e36f86770dc11e9647b869d131d0dee1bd88eb0d3223c2390c1ed04d1000e02387208003000c0268001009e231c3b8c8d90be6235a001c04d0096000444d804f118e027404d80250046000a3b5c8590ed5151e351850b0dc1000e46c8003068a28641b388bd117e0b241cd878a8007236428589f311b50006027804b0002229c00185f7116d000e0258001000622e2294c6250b2d12b630b81af8a461bfa041c5570abe06340d6407f889e113437f40038096000402788a700062274003c0050a0a22c2002c36b14b9000e000804b009e229c45888bb0a0a1a7c00286e08003013c0418963095a172404180070136013c025807f004a008c0138021000600042f785e312ba06bc4af44ad809e020c4b1832786de256c4b281c18a1227ca041c0070136012c03f80250046009c01080030002020c2e485e50be217e44d989ad035f158c34d85851046209439b87390eda1e7c0be82fd0a260b24165815f146a041a041c00714c20bb407b8049003e020c0098047112a10941b7815101ea12b43704083800e020c1b783630a8d020e024800714c2007c19380f70132054c2948083035e062c3bc87a48107007c02480f7064e14a40038a6102a62764041877105da02640d480970436296c13482a103820ce43d2ca650a8f151c4894327800e0c9c002c34500091e3635086dc8e431a7c1bc86dc86f71a6c34e8988864f001c530837b009601fc00180010f1a1c8419380048e430bb400f80f70092054407a80170c3a1a84390478d85da007c07b804902a203d400b86970d3a1874390c6dd000a1b141a3890686f72984003801f00920bb452d87e501ee02640a9815101ea005c0ff8269053e025c0d4837a8a8f0d1c002437b934e27cc4d24327868e0c9c3d2810686470e4c1dd40e388021b1c26a40838a020f9c356808303da007407184850969020e3568322800f013c00380830f1a258a041c5f70bf226da003c0f7009e012400f8083000d0de636086c3080d020e5268877008a011c436887b112a10ac51b850b148d001e00f80490042009c04c804f01ee055c5088a4d013a0094003893311ca258c50986a51382020c4b28379138e0c3c060868513dd0de649986a5142627041c5830112aa09a418b829f01c2025c00e821d043e27bc370895f0d021b0c28481430ac60ea452281990c2e151c28c86fe81070de44724007809203dc526800714be253447b89c701c229540a84007803e012401080270132013c07b81571422293404e804b010601fc012800700060004134829f058a28bc2be8a5f12fe253447b837b142628dc34c89bb0d560c5c18980e107160074496821f02ba26cc2b18a450c36186421687e10e421d5408484bb080e29545234a5f8a16297a532c6a30dc1297e3708a578d4a1a7c47c4a2f94ae26b44a688f70d5e28bc2cb86251375295e2858a5714bd298e341859694bf23c452ec6a50dc12846526826b04da01140de8a5d126623944b1801d01c228440a84a5d949a297452d8a5f14c3142c52a4a5f84d60114136815101c227644e34a5d949a09b40f988f70a16295e35086e094970f9c2cd4a05843a0b9419f49f38d3e1b82294c5010a5200744ecc3c5078e1092410c2fb0fcf27842c247e5885e24d422e845f07ee108a3d2c8570ea918764a6861d131d1e4e41288430fed0d0634383408f1b17d44b04779843a0b9419c476785421d060c58096864f1d9c04e809b00fe009401180270042000c3a085130a4e0c9a040c6ad01010c9e193815f051a0b2c3c982fd0e721e7a3b8c45d08be109a3a0c17d0eda1cdc3ce87f505fa19cc24d472b8e7e1dc2394c8430f250de64ae8a4b140a0c5a191c3e70ef2166a13bc8591041020628083e702a21de42cd80e303da0072002c323013a026c025808300fe00940118021000e000c000800505fe1e643ce87410e6e1e943b6879102fa0a441468513088a180c21683270fca1c8439487550ed2041c084815f0d7e295a002c323013a026c0258083010201fc01280230042001c00280030002195c32f89f305ea27643cc87e10fca1f9c3a087210e521cac3d287550ed21e34083827706560de40af4a5b84da09ac0de81fe93830da44e04a5983d60c4a52bc2d106f20caa52ac5071349291e2138425088e0fda517c68f0d2215cc00e80e1018112ae255855e8ef31ab43478573148e12d2192c47909310c8e191807f0102012c026877906420c9404e809b004a00845174a538802170a51ac75510ae1d9a517c3bb051a1f143c7c8590f1d27ce17a828d10221e7241cc2e101c20c52408c8530f211e2e1dd82f50e6727243e245298a0214a230ec501003a14a6071815086f723dc51b898e864f0204002878b04ee27ca191c07f0102012c0268779064a0c8c1908001000628d40848a2f064e027404d8083004a008c0108007000a0eec3e187c50e821ccc422876b0f1e05f414885130c0627cc21687210fbe1f943ba871d0e52085c40888390ed2057c1bd861d0ac62944294493992720072528c4790d3219d2527c46d084d28764728a1d12ad) (ReplayFast.packedGroup 6 0x118c320457b879615ea2a5c4610a95101e1e3840688070f1c201464388c6190a202c3c70809289e3508a26945701045684a0180822b5241dc6c7080216f2409c4790202130a3a7c74f01091c1e00487070ea910b62a0842d1456204a38fc71f00111efe3e587be8f6b21743da4767814e1d9a3f0c1190679114e283814e8757217450043a98de60e0a054c3ab01220ea203ec42d0c721f8442b883a806301a4054815508a600c403e4b118d96046c19e4ab5956a0be2587c11709a12c362a686509617226c0f088b2961307844d54b0782c60e12582c53f0a7a28ea581c6310c9d2c0608a854509a1135e230845d0ab91346268868509ad1d3e41e874e95ef0b24532451b8a3614741c24aed95da2bda1fbc3c507ed2bfe1588650892319bc248858495fb04442694afb88f2125a57cc46308be171257bc6530caa1144304843895eb00cc07a4af380de054a224c44d0892107a578c1e503b2234a577c2c913fd2bb61e283c7083d02a603480a895cb2b942c3459f88c6117432945998b3e19ec2cc4aeb88f21312574c5e90b2929360338a4c95cf199c3328acc95cb0f342144ae38d4e07d42cb4ae18cee19ec111863f0b7d2b7e160806d04d51e7633b867b0f391c6e42a871b00111f3e42887ce95bb03dc262474790a21d1a56dc4c104021f4a56cc6810cee18a437f4ad789aa135c243854895ab0284015813f00e12b4e1b5831095a30284015813f00e52b3e51e8130959b0be45048496959717d436f47e98fd210b2564c36b0db92a063508a80942f0d8450b4ac78dbe1b5c3528370958b158c2e68a611526160253cc1330f360be23a0c69d14f112e619f833d05521d02258c4b10cfa12e2561c47909ba0f4c24c87930afd15a62b4856b13a127ae1a7839305a20eec4f58aae958317cc55fc5050dbd2af607e80f90e492aee0f082c905f52ae6101833e956f0d5417f4a5187a6294255ac673092d2ace27886da9563087451c4aaf82021afc1964aad8b9e1d961fd85aa8ebf214c3af473f8e7e1d923a5c74b01092aae3cd813293eb0dbc4fa4aa98d1619e42af8447095d1e162f086d68e731ce43c24aa7853a09f2552c22506752a8e0de8a388f07214c3c14aa18ba6165a54fc2d10726083453284a3048d27964f28782953b1a0433c89ee9537148c24a4a9982320cfa3f1c7e308592a5e04483ac952b18644e84a0b82661e1442187608fe7282c3f94a9384ee1e02528c5630afd21162b184790d76126452887f110ba2112548c68b0d022a3e08b84d4951b080c1204a8b80920922544c5850cde1262543c3d306492a1608b833c95071a0433c8505150317b436b4a7f89c601740994a7d86ce29ee28486da94f3035c24c4a77843a0cea53ac3ed0b3929ce10185aa874308241d0832a8ec7206c3b149d58d4e1a242b889d50dfd29c619f833b01ee0e440968a6f877627943af4a6d859627fa535ca1303ea09a42cb859b089e00bc1f94a038352280a534c117067d299e2b786c70802175c2e1461d8d82178430e4a658d7a0834195431b8b9207942c44311862219fc18d4a618b9a08341204a2f841a173c122466d8cda1c042268a2e94bf14cc27d84b88ffb1a7406b82fe840321743fe41fb83f6003c1004a5d816e14740b14a558bde29360fa8268943b0634053809694271ab40fa83ef0b3527e62a2811509a527662a18556938f18ec326487b8c7615d42de48258a86121c26748238c221a523fac2bf012d1f7e2b885948f3b08942e1477187c212ba38ec71d0fbe10b23b7c2cb05ed1cee2b185808e6f0cb4195810304260844392470790ae1c7a382c4070bca100a336c0050e0618843148a128c3b1004071868f0b85151e23c84c2813f104c04f8410864f035c27182f90ce6126204dc203044a26cc2b186b50b51013e374837c809b19a433685850097278417b402791ee07844d6402585560a8c135402390a61fd2010c6b9074a0cb2002c7050cf21c1a000c04d0096001444d804f118e000404d80250046009c01088d90a160c9c45e8a190ee21b7a193c327068a0d9c45f82c90c390c9e28586df0b9217842f688d511a6158c34d858510461cdc3b68176860311b42ae42fd87ce165205cc6cb0679007e2b98596800f1f8421640058096001402480210046009404d8001009e229c01388b9000e007a040c73b0edd001e2fc8006803f17e444e81770eda1cdc3ce87f5003e21ec456401f8d3a209417f834513e622ea002c001013601340278099004a008c01380210092007c04080f706d20bb40028963143a0c040bb876d0e6e1fd441180b909b613dc4fc849881731a9418086df0d9a17244ec400581ee0da40028a5502a6054407080b90352269205cc895129a271c00e836912fe025c10d82690bee26da002c50b0bf20012040c00101ee026c0278099004a008c01380210092007c193877911ee05dc3b687370f3a02041a282ff0cbe1872040c8f714c2253444a815302a202e42a382fd0d3626b42f880808a8f054c44a897f05920b2c4898547125a062c1d38096817323dc44a897f0f4a03d417e80b905920b2c4d28913125a06a404b8a4784420e9c19c477986de17e4370432791ca258c19381770b9217bc2f1876d12ba257c39b869b0ac6208c2c2461d82ee0bd44e6876c8a8f123c2a388950c3a1de448945478bf2151a51bc5f30dad))) (q (q (ReplayFast.packedGroup 6 0x1bb4455801112792dc635386250dfd2bb6576801d8c4a18ac4bd801b0022006400e4aed935625cc314801b00222bb25b7c8f50c4a23c25b6c46d0ab52dae1658ad4927b22ac37686ef127921461e483cb0d291f363f4871d0e5a1f3416b885107bd110e24b84430931145e23d815d0a4a1c1c28b4b6987820ef424c4b6780ae069c09941878342061c096470788f6144424b410b88f211f4383810a96cb0f041e183aa89230b5c0e8856709220eaa3e0c8cb0f812ace3618ab296c718c42df4b6189b6126423c88cf09e223423e0c011003600643e04b5f824e13125aec1a314fd2d6e2828a8095d31ddc10c43e387c62ba25acc97f000a1c0c31086290dde15aa5abc6b713352126008884896ab0e340024b538b0a20a441387a30ff20bec339874096a3133419f4b4f840603dc1a14b1789c62c5a3cdc7fd0f3629fa5a6c7a10ff21d02594c03b007204ba3e5cb2909a90ff63e5885307fa0bec2d38b4b901e1e7a5a4c39d073e1cd25a3c5630b9a16023f7c72d0fdd2d1613b87d49687277c2c24b419052161259fc7890e7e2ce2551c69f0d8a0d8436c82db10ea00145908aa306292cf6315862315c323a45704b3b83ba160259cc2db0492091c0e68203062e0cfc06180f7025d2cde19d833f03262cd605a811e96670f4c20b4b31920a006c0088019105d29c61018a7093cb27941204b2f84021d6a596c9d709292cae0de822e9653046c2a484ce964f15bc2ea8596964b034424c4b2386c21b72590c36105b60c4a58fc5bd0b860aac320423d847a104a58ec3d30b092a8e019859103fa005c55143bf8e6a1f2c1df4b1b8ac616aa58cc4f515012c5e2e883d308b524e60088938962b136c27186d70bc2246a471c5e10b7d15ae00888e2837709cc2b581ba82e7137c23c8101092e05cc09642b9857201dc1484b13934622244d04aed80322022573c47d092d2b8600d80190022207256fc27306f927fe4e489fe95ab1a7406b82f8946b13c444449c38bc2254627a86d6929b13442698047090e122400d83c892931b043c249438bb61b624a0c9e914c924f600d8019106d24e600d80191231212600d8848926b036c03c83d500aa076c39348ff8f122182471c01b003220d239dc1dd0e7523263d68805098923161a6834f1135230e36086c3132d22962ea856f1123166c2cb888b889e0fca444c6c10d3e22162ed86d691030774124487d8d720caa33cc8c911861c92133c6790d1612ca0a2c267028a099243bc93f12de221c392486d8cf628d2434c2c9109a0be442ec9c90f4d216626884d30d8e101242bc6ad0ae21a5242ac6ad1385214e16682cf0e4521462b383aa909f19e434584b4909b0b24196484b85920caa2e0c5c10d061712424c0191035211e1e284b68af30b442bc48138d7e204a001c45f00050076448801c90872224421483d913220f241bc865106d20d644a8834905f21c4417481d90da207240dc8811271205e442881a9013222c40b47c190d22022382c45f0e0910e643e8438878f011c1e3437988be0de2203c45f080d100e22f8402880b117c20243ff90fa1f021dfc457077d0ff622b83fc877f0efc1ff43fd877e0ff221cc8770871006e00d84388023004421c4019803210e200ec9490039210e4a0801c907b254400e4837914a007241ac94d003920be47f801c903b238c00e481b927a007240bc94300392026462801c8f8324d400e43c7878e00721e4c3c900390f161e2801c87970f2c00e472d8f821cb23bec7c10ef9021640b8084801320f4004456d90a215b23e8c85110111dde42887768eaf21443ab47cb90a21f42003c857000d1c7e42b871e8e7b215439e40298f9600a23c4c7cb0f111e563e587948ee7214c3b9473190a61cc23ebc8530fad1d4642c87508e9b21643a6472790b21c9a3dbc8590f6d1d2640d8748900b206c40247db90361f6a407c843105d1f6642187d88a2f217428b429b90ba0a6a0ddc85d037519d64258674901b213433a4797909e19d23b9c8490ce91d4642386748c0f20dc303474d906a181a2b6c81d0ad9145e40685168e93203c28b429b8f2e0a6a0ddc773037502163a880848e7b1d2404247358e9a0212014c73d00511cc639a80288e4f1cc401440098e4e0022396c72d00111cde35d8736957b167c5764a8980762af2422c699108929ae0088a6a88b71a6454443278d3a0c9a03ec45b00f92b0e32b8ae68ad30f0c2b44a9f8d322b0a336c34d153d19661e2866c86371a6c18d404d8cb201323a9c0390ea5204e26f8812892319742484aa98a622aa24eac3cb13a90c8e1a3832280070f1c0014a5f8bee2b7a30ec4f50c39291e34f8a5e8e0b0f1c38246cd85c6291a010c2d1004110ae037842a8c731a843664219807a086210ac03d0429041e01d8106842f00f410b456d878615b21efc3bd07bd150622d863888cf11642a040638072018a030c03900c1017e01c805e87ff00fc1ff43fd807e0ff222ac45508cd042e01d810a821300ec08449ef8d4a27ba518c6a914612b462ef8ae0942f1b1450b4a1d88c228721bcc3c706f11b4635086d094371a8c50d4a218d6228821f9c3c507e501d6020807480e301040384073808201ca23ac45d08e9047e021811e823b010c08e422f808a08ba116c045045908c602282308a9311842a4448d879212321f8c3c507e10fd61e283f48c83) (ReplayFast.packedGroup 6 0xc2454e88de8b271a7c48f8bd913aa164c49088c9118217bc2cb81f30719164e48f89d50d3e13ec29986ff0d161a0453a84af0b261b5a464c69f123e2754247892b0bce165c2ca8b93039a00dc1e6892308f2280446f88c914c60d4c36283670dae228426d8a9d969a1ff2531c8df046603cc47d834d05920bdc3cc89e906e214243688a0b92520e6c53248c98d3e1b6456086811191280601b848f0d3e2f641848ac1153a232248cc30906e103ce079892a919301fc1f940f3925a2f2434b891f01e6248434e8699125e237c49385e70c4a1964185830f14c61b62079cbcd125a03cc5e488c911be1a6c49789270bce189448c81f91192237c34d8927125e24b434b8be50b2d24661f780330b3123260798bc901ca03b448c40f3925a03cc49746e189f61b6a079c92b01e617245e688c11792030c34b85e70be6249c48d869b0d32237c49080eb11420174370830b143607741ac81a3056e248c12484e114151b8648f86e10c5218845e2801b0dde1c0a370c701000a1bb45e240f397921a5c48f80f311421b8407588df0d3624bc5f189268dc303cc450892d001e1a5c490869d0d32237c493836d0ae607bc2cd8597089e1b841f940f3925a03cc49544ab89862cbc09643018a0a1b5a079c4ab179a230434b830101e61b6436286c10d8623ec494892306a20404464891b0a0a2492079c92f0242003c00b8bc90d2e247c500892101e61a641858659124d2806180892f09562f344608bc90d2e13ac25484ff1246246c02e8a0111be1a6c49385730c4a1652500c34506c223ec0d1810116a50c06255869717a22fac47d86d7179a23045e480c30cbe197432b86c10d8624a4491820d02020cbc46487ad12361d8c402812d098624940cd853b060112ae5e68bc910ea136c5f4891b125a2f7c490892b17da0de4492846d084e107c50084aa97db24b434b86d697d71a5c36286d697a32f344608697068a0d445e886dc97bf1a5c26f8bde97d31a5c270892d17bf24945c98922979b2f7c4964a75923e1bbc3768bcd14ea24e25f3c2df06ba2ac25efcbdf17c317d44954bdf97c2249c34d88df06d61b7c5f089270d322f7c4904be58d2e2f24341868917ca24aa5e2c91f0a5e2f125f2cb71094e1b5a5f0cbe106d624bc34b891f17c70e3432c892a97c31a5c36c868317c2248434e892f11be07cc5e1892a97c31b7c5efc4fb12492f265e48924973b0fec5ce46598c4a1c0432c86890b292f4e402883097932f244908699124e1a7446f892d17be22841b6850917a61b7a5efc69717922484496869d11be1a644938bdd11820d645e9869d11be1a5c49681a301a2197c4f88b9311f6248c26f8101025a1d6c4f4839b155d2f761b581f30bde0c5c34386d8953b1a04541891b14f622845ee88c10bde2a725eec2b706b22f741cd88fb17a627c253dc36d14f52f765ae81a314dd2f6e3e383ba97b3247c5ec86ef0dda2f3449c853500092f6638187010a5a2f325e7c5330e052f264978bc90a6624925e4c92d125e1a5c5e484830d16247c5e786ff00fe2f5e49c862112552f561b58aca97a7179c4954bc9925a2f244974bd18d8a23ea5e7ca4712492f3648f86230c5624e2464c65f0cba195c10683fb11912d4e32f865702621d6c4f48b52979715bc2e14bc9946224925e3c6ed0d292f1629b8938978717ac29440f581ea0542564c5f915912f0650482f8977b1b0c2758a0c95c32b841a987c0854b0a945de4b8f8d3607a417d4813955e2e3c4094bbf8d720d1c06e8bb6941f1a8c5074bbd838a09ea3fac2c10fe92eee36b85db0be610122d4c5a913712ee60298724976f0e6c4344bb585922d4e1cd832c966727244eb832695ff1a641ab81e116a619c4337893305f51d86080812c8b53269c2e485db0bea17cc2f389b511b625944d784e300ba0f4c2b18bb5122a1af4106835116ba158c34c875b0eba1d8441582770e721f642d4857f048e2ccc318861715fd2ed61e984e301a22ed41a2836116a623e25dac69907a6138c068835916a6295c559899d16ba1fcc1924b538d3207845a94bb386b2236a5d8c46d085127e6349868713f12ebe1068a650b5a2eb640787aa975712bc5d4c4b3174f00d41fa4ba58a6211ac2af484f909e113413340cd80a203340994b818c322e02308c2db06be0cfa305c6110c1619425d1c2e505ce0f125d0c0ff01f61c925cfc2d305aa1c7a4a0c1dd14c22b143bf865f12812e7635e85cf173a19c43378a65171e13025cec6bd041a0d342d5883310621ebc4028a650ce613025cdc6ad07ce166c5ccc67b0d1e12d25cbc6c10b8616f45cac2ab04592e4e36184f10dad27c635286c513e104be24c87f3025d2e4623685050abd2d761ac80d116b92afe2f68abe919323241974b8f900a1eb2591c6c516452e3608c848901c50c9626f832497170d8416d831697130b8416f883495f7137c57d419d82b206740bc4b8780f628ea5c2c6310c992e0e23e84989703159459d429785ae159c3a8407d852e01f21d0c2d107410e8e16880fd07452dfe33785aa96fb1f8c2b3872296f709dc4eb83dd03c6116a5b4c88f128e28ea594cb2916d228ea5bcc20109892dde0d38734969f2d3c0984b758bd20fca599c46508da259402e8b3296e701440f18248969f2d3c12343a387460cb241ec9830036004400c883c909325a4424493d8dde)) (q (ReplayFast.packedGroup 6 0x1e044e480cf156d0c062f9830094eb1b042df867b0dad298e2b9859b0b2e18ac1f940f381e6249251fca3f1099133e26a84cf032a02d408e4a0189a2135456b8693032e2c42367cb270d9e16524fec0d7156d0b1e1638ab8924f1b94493495188f2130249cc4110b4e20ac3e9492b81ee054a494c481095d249e3738a3a924715d434a492181d212d40178150923714bc25948c99056169a3cdc0d70f3523062f38595088e21d632a864d0546190a3c9c5f3035d1e160f08b468637185c18d473b8d0216542cb86d580fe1b3e01b83f28473172c2b182388b271b042f186d8864f0b244fe425f8d8213fc3c242398ffe200c13b87d9101e161420982390b5507ee3768700835f1b0c4a8412388f2125c26089d70ffd03ce34f80f3035e097c5c989230246248427d85330dbe1b5c0fd83450d0a1acc36286c10e0628c447d892901860c2c1cd88df10d20b2408082f911421e641b789e914ca2302091c25f0d3e048c49486c10dae1b6428485051142246c2c988fb06ca27c446088df064e249c2e886c107a62a722c9c25f0d3e048c49486c10dae141448d850911421b641a284db1726248c23c86bf02020c9c49383d30736164c46f884d0e821fe43d645938d3e2e4c36086d70a0a246c28488a10db20d1426d892308f203cc1b588c100ba04be068812e864f1a7c12f8b93024624a436086d710ea141420181af0c4a188c2b78b1e82471a7c12f8b93124606bc30b85930a0a246c19385cb0245164e12f869f0dae1b1447d839b0dbe2e4c49181af0c2e0c9c1a286bb01e62c944508101093a237c1b5831b1181127606b886886370adc4a0425f835e185c34f85c906362acc49185931242097c5ec8927093a24a453a81238ac611e407984dd02460f4c291857f0c031e4c249449d8d3e2f644938ab3124611e42e480f30d8217842f186db1236230426d850907a6228424e8a9d00ba0d6438188df0d1a2a8c18a88fb01860404097425f8d3e0c6c2c989210c0224a436085e10baa178c36d891b124e230426d850907a622840ee825e8c0306bc37e859312421a7c18d8ab31246172430b8a631236048c193c327124d048e26e83fb0d7611e4079856307a62a7c2bf881f104e08043ed84c509821044209853b08ca048c2ab85091141164e18d81af0d3e13ec29986db0d0a12bc518858f089e00d453183f4863706bc18d83278c4a24aa18dc3271242249c1a281af0c2e03cc18d88290f46164c46f836b06c2230447d81dd056e2b1458a4593868a03cc0f282f70ffa232218dc5c901e60c6c1e9891b0bf21784460873b12510c6e2e480f30b120c6c0ee88df06d62302193c69f0a6606bc36a81fb0e06247c1c6830b1462291c241844f17ad07ee48f868b0dde1bb4257844f127106be34f8a01035e248427d85330dfe1a0413386db06160e320d7c69f0b26249c0fd81af0c020d14367832711be0dac53d83611182228447d81dd056e034457f8929165e298449587810be609dc58b891a864f0c9c58ac92915ff176c4954a9d962a247606b8afe864f0c9c54e49178cd61d02193c563068a172407981e1125617cc48d83d30b0a20a441387a30ff20c9c17b88c991420b241b388fa90e7155c0c6854a8c0306bc34f892701e6247c559892308f2232436d84db0a121414450891b07a6127437f868d0dde1bb449c843b0c0212643a080c3062e237a300c3d30d3e2acc49184790b9203cc4398917123a1fec39f8601169a24a2300c7f713be1f643f8882b04021adc2b183fb0afe13042d3809f0c0218dc582449d92361a7c55989230a4612743fd873f16ba2a765f088c091931a7c559892308f206bc2e4892701e6247c4398917123a1a0435986c10dfe24a429185350a5a158c531849d1272246c3f887f70bfe0f4c26e83fb040220ac3ec89df0afe13042d38411013e14f429f8637087e28ea0d7c48f124e1a7c5c9892308f2232436c8a9d0d0206ba464c69f1726248c23c80f3068a232448d85050dae1a0435986c50d821bfc47d89290a460e6c59288a109be040406881a3092e1fce3f9812c964b0d14079836f06da230446f81e1041a0b24195885d05ed23261a2869f1726248c23c80f307a62324450836f0a120db41b388c10dae237c47d85d103c21b0402682c912520bdc2b186b314170eac3cc48c989ba0f4c1a280f301a2068c19287fb0e7e2d7409688c102020d9447d41fb8d3e28042c9892714161bfc34081fb17261b6436b892309b6142428284791142246c1e988c883f70734493869f03f61b6c26d85090a0a228448d83d304bf2acc491847901e62d4c59241fb8612097c0fd4a0b839a123c34f8a010b26249c2918a0b1566248c23c8a9d16a6298c24ec479091e03cc48d84dd09392d4e3fd873f169a2cbc4944b4d8d8217842f186db123623042848b5d11412cbe3fb89df0b9203cc2b18b4d0b092a7634f8ab3124603cc36c89f30d661b1436084db0a12141447d89291142246c24e810107f62de43f84a0b839a03cc1a2830911be037417f87990f421e7c4f487f913be2a74450836f0a120d9c46088fb05922cbc36b86c114152cbe07985c9165e2d361e98a74965f126c3378584953b0d140e680f311be037417f879f13be1e843fc8afb12462e4c12f88c1162e29d648d8a638be624aa500c91f0e02001437786ed0a6a24e2464c345039a) (ReplayFast.packedGroup 6 0x21c6632858490cb21c41a78864968b22ac1a78904903b17d400589bd13de1b0c3598687068a1a942c9802505821b7c52c881d162207340f98b451166229c45788b50b96158c1fd85ab105a09dc45884fb115a0f4c34c8584968b136c62b8c4318da2c0c0928939927231a2092c3fb07a61a642e5856302492c465fb8268903b17d400589bd13de1a1c1a286a50b26009415f86df0462092c00b800f062e2074078893989f6310240ec6df01e211d627d88b0801700942fa83450dbe136c52c86c513e22f5c4f386970cfe19f4351869f08ca11d400587f5103a064c10188bb1872312c61a8c51187a0f4c2e585630d6a0fec092c1250b55064e19f819306750496416883113ae2014192812515d5002e0058864903b10143fa811b1622065c26c4475986622aa232c6c5179a08940238464804b17d41a286df14b230fc01286c10b2627ec33f89bd179a0894232cb51080500962fa83450dbe296401284fb103a1194235847517ae2d4c3418939137b30ac4de49398d4207cc5ee859b006a0fca40ec65517de194a23ac5f5068a1b7c01284f109f6136c52c847513de27c4359881d18ae310c6348c6d12722c0e1a7890c92730f4c34c83fb0b96158c5a289390c2e2c0a40ec8a7115a22cc45788b5103a1a641e983fb0b96158c3188b450c2e193a23ac37b08ea18c432786171876229c45688b3115e30c445a4c3b86f630d46288c39189630f4618c3d307f6172c2b18b4488eb207461a8c511872312c23a8c3c903b229c45688b3115e22d423ac3d30d6e0fec2e585631271009652c85f5068a00944f3869f13e2207445d4025804a193c329844b08ea0224618402597de195461d80890556009261dc643086611d4618c0a518752fbe30486450c8630c40448025804a2fbc1324c6d869e243a635c4c5100a2032634c34f120d319e09384c698cb20144134c6396fa0eaa630c69914a12f4e5e985a697a31a845e84c5f890a3174349831698bb07ac0f883c898b712d4259844d07e920761aa88f88017004c0058015103931660218045067d315e1a7890098ab1614629c0c3039a0c5a628c35511c9313e132802d04d52ac61728ab094ef0b9453b4c4d8c260e22624c225067d047e05e811e987b0d544754a5994b231242fc83450dbe141461e4c4b86aa23ca61cc35511e129661a28c3893e714144f942df85be29621c2c6f105ba0e2c1c24ad383e22b4a624c5f9068a1b7c28289f1188230e2294c1f30a5130e661c88b6988f113c1fb4c45896612bc07283c498870d3c4844c41869e242a61fc041008a09aa61ec35511dd30ee13589c1046126f64de889e98732b044584c3786aa23d261ac35511d92c963518b2498670d544744c2b86aa30aa40ec355103930c632a865305561824321433385a20e941994c2f9162261c26f8992985b0d3c48a4c2b937a2372614c6a30d4a23aa613c5f900de09b2612c06d04d9063e1c583951259047e0c7811e81a7034c02981329453139c5144c2385ca08a419f4c21829e00ac0a94c1f86a60d1c45f402f805e0fda57cc2e5078d247627185d112392bd61aa8353113513362f1822515f2164c33d867f0d461a943ce85bf067e0cec02382ad0326025c60e84cd021e045c034840304d6142c3b38af502a9307613280a304d113362c9867f0bc6089435286a10f3a1b7c20dc047067e133420d8a3904d2003400b81fe9837037406788ac90470b9c19d82ad067e02fc60d88230c812a661738a98983715d43204c198ade07d40f683c70b85106e20d8402982f2dc42918acc86831b042f1879d0db90ce61a083389757120427386a90a662eaa60ac97f0c4618ac2b54c1392fe18a4310856a98231bc437a883c981f006400880ee959b1a745664a4989f229222bfc4990cde15fa5bec56516f9303608b86cb09da288a605c6170a460012604c3630226054a0c4c15503120542603c363044a09ac0aa815103121fd2602c4b3095e030c1e687e705fd273e35489ce818f031c17c4c0385ee19c42c24c018ba62ffe2b786a70b292ff60f08588907718ec2ba883a97f718ec2ba85be97f304340a546598d4e196217ec6ad05f92fde18b802b00e52fd627586dc97e70fcc21988c097e31a8c24084eb09651b8635186e097df00b40394725811201ca102c209040a1c925f6c3cd095d2eb635e810109c20fec40184c50ce619bc1978bad0b55200e35e880710061ebc407832f0ce216aa5f5c50508da107c213802f00e202840518b910aba146455e4be98ce613125f2c48109d61a8c3618bbd1446133c0ca84b3173f14642a443998d7a04041fd8aea872f031406a871e83a30e641cb83510f5e1e24122824703c6074415e8a890e962e7c19749ff93fe1e9a56bc6c315ad2d162bf8b4508211e362f7878c88171af41068a2f081616aa442c6c111092f8e36085d50f192f862f386de97bf203c3fb4bd989c228de1aa80cf03462aac55b49f78d8a27da4f3c6c506ca279a497c6a309fe28da079c0f3125d2f5e35086c506ca2f462f786d8979b0d945e4c5e3178b1e742c94b538d42179c36c491d87a624725a6c7a303ca1ff25a3c93305fd2cbe1ce839f14752c962fc84ff0db92c563d182f695ff00ac01982688b8b178c2e24ad789ea17e436e4ac589022152056c0ad020d2a8e07b804915452ae6154819707592a8e0cd8152953b)))) (q (q (ReplayFast.packedGroup 6 0x1b7c1a282b501ee245448bc32710671e644f485af8d722ed215ac2b513fa0ad42f986c30dae19f407189b5150226bc48b85cd11b6134c44c89830b5e1fd42a289a68b5f1b0c15a892f13222a044d786990be61b5c52b86df0cfa13541fc80e3136a20cc45d80d7068a245c2e688db06ca245416481e505f627343e3879f13be1e843b1879910561af42b18981129e195432986170c1218bc318858708a2113c2d783dd085208441098049134e2e440cd839b02520eec15d8a88922f1b0c15a85f30dae295c54089af03ca1b0c15a85f30dae295c4978991150226bc36f86990cfa13541fc80e3136a20cc45d80d70ac60d1448b8365122a1af416482fb0f321e7c41589df0b4e160431886170c9a27f623689a6922f1b0c15a85f30dae295c4978991150226bc36f86990cfa13541fc80e3136a20cc45d80d70cfe236c48b891513fa1ad42b187990f3e20ac4ef85ab0b4e1e1410186310c2e0d0c326864f054211c416149178ac61af41068abb169616aa419c563068a0dbc1b388db122a07842e686bd059208342d58b1510650ad63618965122e288c26a89910cfa11dc36b86db0b92179c2ed85f5068a26bc4da88db0ac61a641e985a911760d9c1b6891511f21af4164832703c21e6402683aa848f083435e805d0f5e1e245328331145e091c16981e3057a0ad4544491792ca1b0c20286d10bb626bc36b86df0cfa134c29d89a70a8a1a8c4c883d3068a295c33d86970bb622644c18a6b11b60dbc1b28ad11176245404b84e301ae2ccc35c839b1396298c42f86310f421c643fc891694d70f4c1a281e10ba2247402688bb06ce245416483270d720e6c3cc89e910b60cac38c820316c5298e1a289dd05ea24540f0836511b51406284836f15950bf617e83e70a022e62367c6c10d9d230631388c0893b0d345ce41258d7604921a5c34b09391bae1a386ea927319ec49c48a58d4222921e0c6a714c5005600a8a6a82170f0408547858d361e12254c36b09510c9e1a4832697770de45dd4abb8d362aea5f7c35516d528a62408a28899b1b2426647cd88be118c2e043bd877a1f32248c6990921200e35f88028d9f1a84367440b8b9e102a5f3c5df180d230635088c082e703440b94bb78d762fda092c4e1024928fe1de8bee90471b24411457f8d3215fa102c34b147d00f601e8204893b1a7424e4ba180762e825d7c6bd175d2c1622c8b048dd71ae45db45178dd6145a5a8c4e116a124e6347893896d31ac4622479b86ae1e6a531c00f14c529ae00b8be6821700ec085486792f22da23e5c6cb0f9519e643386788973316425c4a4d949a29aa60cc5d918311d9600a876489532f5c254439989ba0e62193c69b064d2fae2f98bea9777011c5dd4bbf8d3e0c3255dc34915752d9e34e8bbe968b0d645b341bb85ae06ea1a8c351168930c62e58c6086830d941a043338d720cca514c6a9145113361b284cc900304844004c2786de309a547c6cb151d2a862b78aa08b8b1b042e24a7b8d4a29ea564c6a515912f0e3538bc287c7189c1f149c38d86270a54cc6cb153120ee2ee883a84bf1a8c12f4c018c4a30024fcc4f313f12c8e3528b2297171a945c54b278d422c9a00ec62300392c663618b1896431a94590456b92fe15aa608c6f318211c16023870486f3011c1bc4407808e101a202c047080924b6079892c9857141c5d84797955e1ebc3cb4a5187a61a0433b87010e06185c291860114a124ae024892a97bf158c34c847907f613741e985ab17be12625fbc4dd07f611e434c85630b960f4c2c2881f104e08043ed87f9098a104c24c80f70092030c0a84bf38cee1a0c4484a5583ee2fcc2ca423180ca2954136829f04612fd607381f1062d2f7640f8584949719dc34185ed14952f4642e8aae96ff19dc343836b062d200e19788030f5613144078b7e979707f418c4bad87161c0a5a2c20d16892d7e34d83d703d216125a2c5cf17592c6e4c7848113350bfe2b185cb0b010bd617a865f05fd2c461738834949b17c45264b038be2165256dc5d9179528e662c8a388d9f15bc2de8b1f086618243674403808e100a039cc1d00e609a2558c2e304420e9c19d4939895e12cc01a80b50795222e44583591179222e0908af49003001c40044a98d4a17bc31c8bd103e62f7434188650b36165c254888a90cb003c0158aff006a09b42cd829f0ade08c2418c561103b080c2e14801869e2442190c6c306411f5e2e58b1a8ecb005c558447f83220eb2190c6a317e900962e585630ec9002e19085aa800f17d452c83450dbe136c01282b10582002c4de86a513de164c34386b30d862d1443287f502fe20741018b11039a07cc00388a7115e22d444f88b307f60c842e5856308fe22c427d88ad0d3221c4575447f87a6110623a88ac800f17d41a286df18ae2c0c1a7800707a624e2003c3450d4a17d44f7859318da2c0c2b185cb0d86310c1fd86b30dbe136c23f85a70c66001c30d85831052209c3ca87db05221104208447f905a20c413b87db100a1614209865d16bd001e1a286a50bea27bc47e89030b2631b458185cb0d86310c1fd803d0d661a0436f84db046618c431b8007042a11fc0d98791051e185c32689150dfe1544620447f8fae200404f8413160a319a003c7750ef6001c042853d08fe2b6c04f4bef87a20f5c4e84b518ac6172c1e986990732) (q (ReplayFast.packedGroup 6 0x24e4bf897b086a10dc049897315da0cd2049c1730466072430b897b086a02540498437085e15f4317869f069217242ed85f312aa0ffc36280bd06c20b6c36d83af08be1bdc1d68a17067608bc00b81c7037a1a5418b84c90942123222fc69f0d8a0d8416d857d046602540498b21062a00cc0fe81bd075a0cea1d7c6f107161c0c1d78386817b1b144bb86b50ac61a7c0ee8233086a10dc21788e90d361e1440f88290f921e8c3c4845f125a02f41c882b715c209241dd805d033625c4455850909ad02f617186f1086a0254049838902c602f400b822f0685117e3748a6d05960eac1a283570db622ac28184f712d211e44b643ff8bb625dc15b8905069a2c221a4c233012a022c58a42a586922bda0b9c8cb12fe0a940e4861712f610d421b85f513062bb434f859f04a6164c4bb8173123e0ffc3e688e887270d1c164839b10f90a964c1897b15fa25dc0e48617086a10dc5768173123e1bec152890505a20e4c34386770d021c0c4bf85f50d861ba42cf896d08be0ffc474445f8bea189422f845d17aa0dac26d8313062a096c0f880c3094e25a4623884508460f4c4aa4393923e0e4c16886170dd2118447489fb12fd118635e856308be118434d81e5068e2aec3cc879f13d2216c1d589df10960cb423b85810b4603dc38c84d9097e25b2152c6fb15fa25dc30b80950126290c15288e9075a297419d867f07fd29761b2897e854b1aac1ae82db062a0b7c189833f00660a92521c6c512fd1bee48f8afd12ee185c37d83ff11d225fc3e6c5f513ce27ec2cf89050d860ac44b68791115614044b84791834627aa1ffc5630d3607943c8858110521e8c55d897f13ce2412152c0b507fd05ce30b817305490ebe52e8314854b1bc41d788e905ba0e0c35582a512fd0ebe2b181e50d361e442c088290f462aec48283af0d3e25fa3c8c1e50d3617242e5897f12aa1a7c4f38779035e241400388ab12da0b2455d839b17a105ce2b1861708be11741c586fb11d21a6c0f283af120a0d1c55d87a10f3e1d8c3fc872913be161c2c082ff12fe0f342e489550b3e1de40d7841f09fe0ac4455896d12d205cc14843af93ce25fa152c0950126279c1d741c98c2e25ec21a8095086e09bc4c18aed04fa09ec152801703921f344658a430b3e0ac43c8897f0de210d404a80930d3e279c1d78b068f2309bc30b838b0df623a434d81e5051e1e444bf89cd13ce2aec4824a438bea25fa3e6ca4312ee1f342ed897e948708cc3788095011611742318a430586194c4bf869f15de17cc381882912aa25c4618853312d12c56161859e96130e6c4a04aef8f2a077415b828e94870e2c474878514862bba57ec5df0f992a061c58a8095df0adc0ec828e95d30d245774ad18a46155a4f0c1e10f0a27843b7404b83c2012c3c24abb85920d1c17b4a8b8a0a13c42014a818d4a0dac16f4a6b9312035c45944a389462982198c9a903c223ca194c3310cce0ca2471c6c111c529a635b88ec94c70d4c1a688dc8147028c03843fd8d6a158c1a9824916e6015c1fe8b488c830a8c32047438d8a0d9c534471b8e361d0a529c4db02a928f65748b48945f235c58488f493fb235c4d585cd136122064d585d112c1213e27b850b080520ce352836b0b25114638084510e050e961d2887c81b3036442946d389fe215234bc0d7092d189e06a8b7a8c3f0314573444b8ca6112c327460b855a19422d5c59d0b2e11345ba43a98c1a0ea22a6c6210e01102e2448afc854f0e6c48641df83260cec0e582a70759073e0ef81cf0e450cd6313861f10790cbe51e832c856b1e0c5ed42478cb616aa0e8c5d1110104763618981112e253c15a86970b9217cc2f385db0bea259420289af136a236c2b1832f11f2295c36d834506da0d8445d8915023a26441e981d10d3220a40ee858483a3083435e805d03a2091a08ec481141a133c0ca8c5b001a0472197c6970bce26bc2ed89b50ac617d446d85f3080a25942e482b501ee1b0c34d81e1065e245408b88bb123a26443518a1b0902283419a840b13be16141e684af0a9a14643e5440b890228bc06184b30a9a269a197c349065d0cd634b85f511b6176c4da85e7135e17cc4b285c9056a03dc1a2832f122a0d9c19a432f83c21a6c2b182c90d7a083419787a70f5609dc39c880f0816161219ac6970da60d142fa88db0bce26bc0f0869b05da176c4da85f3080a25942e482b50d8622ec1b8891d00ba046c08c83351322120450688330c161e7c517876f018624b44278c108c17147c0f0869b0ac61ce44ef82490b0a0ac41e6860b095e20f42988548906726bc45d891d1322120402e81e10d360bb44da85630d2a033c517873913be09243c285850562185c1e68651096a183c2bd800f01dd1a5e15a86c30dae1b7c34b867b14ae1a843518345135e26444fe883306ca0d9c19b88db117624744b28a53123a259406b81e1136a245c517c79f156d245e2e6856303c21ce44ef87850b0a185c1e6865508520ac45454833922a1b0c36b86a313221a844d786df068a295c34b82b501ee20cc48b88da9067245407b836f1176035c1a2883293fb1b0c36b86a313221a844d786df068a295c34b82b501ee27f41b783651176245406b88339066298a4fec6c30dae1a8c4c886a1135e1b7c52b88db145e0d9c45d891d13fa2592517c8db0d861b5c35089af14ae) (ReplayFast.packedGroup 6 0x26cc35b899b0d72244c3f282fb12c6138c09082250cc22a642ec89ad09421fec3d1866706aa2b522ecc5d90c39198620d81ff0d66028c46c86b513661adc4cd86b912261f9417d896309c6035c33286610cce0d14465892d17de0e543cc87a115861ed43fc852306fe1d042508157079a26b42ec8bff182a150c24386ef0a41232e0ff80a311b21ae4489834508361acc35a89b30d6e266c3f282fb12c6138c332866705c61bc456a87a10ff21d0425083cd135a17642b78bff0d2a121c60a42fb844a17942778b8d080220942e185750aee15ac17d8834883707fc35b899b131e1f9435986b50d7212fc2048b1b122626cc17689b70a662d64273841b07191f960ff89a4896712bc01a84b288370b8c37886950ade15d41f8852f0a6e15aa1f8c4af096601fc5d341ff87e21ae40ff86b7121213c448543f183fe1adc35a83f1132e13c44d043f183fe028c35b83f109e22a2c5e688ce87e307fc09082ed0d660fc41b285e3044a1f9433f86a108361e72410c6b713251f961f883650b2518762b78c19149a01ca0ffc0a30d6e1ae435a81ff121e242445f85e30c3a1d9648a86fb8d3e2e4a30ec6b9121607fe05186b503fe23541b28acb1361178634f86da83ff133430e86b305da048435a86b90d6e028c0ff85e10cca199c46b88cd066e176c46386d10dbe138c4698345068118761f885d786ca178c36f43f1814623421a0c3f1094107fe04588cf0bae0d941a085e3044a19ec33f86a10eca011c2018a3911c60cec0c9800d055a025c0ff8c1c8bc3028c35b86b90d6a1a8c2eb85e1121e22fc2f18b931215178635180a30d6a178446a846308b9178635a80a30d721adc35185d70b72235c2ed8b9311a1175e4678997121216e62f1845c89d3198c3338657095e16e425944bf93761aa42478b1b1226266c4d9896309d212fc299891f095d16e606183cd1041167e37686ef0ad5147e2f986de88d325644c2891d1329111e4d586fb12c10fae4d6899b1366258c26b840109de175c1148825171a20d460a83eb17fd0d5e35085e717250cde2f084f1171a0d5c5c986df0cfa0cdc0714357811613c420088250bc2170430e85c30c1e010c2bb83cb00220bee1f28469083d03be2008bea81471adc05189bb133a1af43e640a38a3e1adc35a80a30d3e03bc4cb89a117260bec4d485e713610bee35a86b701de111c4d0869f132e2e4c2e484f106ae198c33386b30cae078417d879f13be16141e68929131624743f244478186035c2cf40ef8d6e1ad4077844716261a7c07786b7088e16e449488890da226ac35a86b30df61f922dcc88909b31adc4cc4447888e264c54584fb0a0a26144ac891d132a175460086ce888f13c427584f5130e256c48e899f1802268a077c3570cca199c1e680ef09b6136427884eb088e261a26cc4db06ae1adc3328667132613ec4c284478e820fc63fd87a315a903be35b888913321a7c11986b902420bb4077890b06e22aca077c6b501de2c4c06b848f0d3e0d5c35b86b502421acc4e186d107e2111c2af819b09b21e843b18a7f0fc903be444812105da16e446580ef131924e6549858481df03bc51448cb8d6a2c4a2dcc6b502421acc5898489023213545c6801310b20b9c006869f0a8a2e4c36885b50b620fd41a18695088e1bc454b80828147147c11986b70d721ad409082ed0d6626944d9899b06ea244c46580a3131e2c6c51486a9095e247c077801305ce046454c885914460cf411585b90a8a28541d640ef806a03ba48fca29006a1aa45c6840107c220d4412856b05ca15dc5e340a39196028a455c0350841028e35b899b0d6a26cc4d283570466048433286670d662b543d087f911560f343a084e312c6100441289b71076304c2ee846d0ad6109c32a83e5014524161f583c491571adc4cd86b51366269445589ad123a258c20089b711d31774236841e91571ad445589b291971adc4cd86b5136626941ab86650cce136c27384ef131e258c48e89ad15aa1e843fc8741079a22ae60089b68a3f0d5c35b86650cce148c28f84db0d7a232c4d285331156263a465c4db0a460d5c35b86650cce232c4c984eb1156261a465c4db0a46199433384fb09e22614455c0d715991af64dd89a709e2267228fc6b70a3e1af44dd887d933a1f3608e89b88d7b148c1ab86b50d6614d4296853310fa1a7c3f286d70d7a17542ed87cc90fb1adc35a89b31336263c2b589b701ae20ec56184e312c51f9634f86d70fca257c18089b08fcb22242f089608f9b26ac37dc91d13191af64c580d709c62b0a28fc6b5134a2c4c4d344bf9366266c4898b1b131e26ec4b180e30d52100425f8043141a1f2c28f85190d2a12bc2d1c4b3006a2e8a26cc6670cae0bdc17c81e109b1167e4cb8bf1131513660618a6b17e2265226bc9b31336258c53389ac89930b8c19f44bf8aee1a3c20084e901c628343e580430a3224e2232c3650b261b7c33f846489430f4c3a04463936617d44d84461873610f222fc5e30d820dbc512445d86ca1f9221ec101069510de1fd84c0886b10f451d40d981b20bd2217c74700c10ffe24283c8874b030c5c540958bc22caa049c0f7098d022e4bf897b074a17d4049897b012a022c22e8463075f0b0c32843a5812625ec22e84630c990d26087833e866b0b6c1af831483931b2c542417387160c5205ec2d10749))) (q (q (ReplayFast.packedGroup 6 0x26943628367047217825b1c69b0edd11c62388426969707845db466186be0b6c36481171656198457c8b4781c2039c1e340d986be0b6c08b8b2b15f22bba063c0d9059e031a5a1c6ab07160c4a595c6cb022e05440a780a108350bf62f482fc963b1bc43548694962b158c4d64b138bea2c4211cc9a504720d8c3628b131622269a589c5f513452c4634f86d896131794136481b83d607c440d481783d607c440b4afd95de0c5a55ac18f1375211e1e4884694032554500833895271a6455a423995fa269427b89930a06261c23c8a931342142c4ad83fb11a2173c362835f09b6268c5a9899f0d32158c1e981dd04721614260881f0e222322300c56307a618042c24b078d3226b222bc6ab06be0b6c1c58315062604ec30881bd08ad2bf64778afd1349282e505876e95fb2344285895b09ee264c281898708f20d4c362836709b60374562899f16a6268a55ac3d30471220e34e89c913ae2ad225cc04109711c1631285e90b2d0f2e36482250c22043c08b82db06be064c19d8c590d560cd418b838b03d607c41d683cb055a1c1222bc6ab06be0b6c62c838b0de20cd41dfc0e101ce21420e7c19f034a1cd206cc1cf01b100fe22b83be807700ec01f8aeb1105036606c82f6889b11345704af98d92308a570cc010c4a0fcc01b8aa095272a4c57089a482e71aac0b94af3810e062c0a5802d00e92bbe07080e710692b864e289a295272a4c56a89a48c830d8c11286c90bbe170c348833f032604f433145758b8617042ba864095ab0d8c4278bc895272a4c4d288ef0a06142c1b384db132623444ad898706a611e406e8ac5144e267a562c69d03c20f4c5a34ac3836e086254bc86110be1e8c13b8c028d9f175436749438d3e250a549c4f713492a363128aa0950b07ac0f8883494d71ac418b81f118b529a635286da94cf0d7411282db0aee07ac0ef476585be0c543b283128caf15dc32b4a4d8d6e26124b9c01712e5287635b8958938b176c4f8492181ca03b442848e986b2233a41dc0a314d1160635485809013104c04f805e8cff004400d867e8ecb00cc41a474392d220d4114833a8e431ae448a467f803220da333c0110032006c40446638bca271220ec363112a0cfc19c841d12d114c6298856a8caf08a42e145d7843a1c8225cc06b012d028e05184b90d72244a25cc5a309720cdc35c87650d72176c48845a38d6a1ae448744b98d72242a19bc6b90d6e242207ac6b9113d028e05186b301ea0cdc44a88b90d6a1adc1b189b31336089408b833f12d212e42ef89b6897301941b1822506720cfc5068aff0972052a20ec0651842054425c803304c50cde1b286b3066e107428485a3022e175c32b867f0cfa31643a18a8f044210140ff8af28caf14241b286da8baf08942dc867f0e85168e2668a42866f0d9405186b3066e107427b81170cc21b7c25fc5e30bf2101220ec0a3099a289219bc3651486178c20e85d7109e2f1207ac0f511b2248419b89ba87d71ed40274337814622e435b899b09e6045c35a89b306a60c7417686670d66195c1f589ad004e0bdc3cf89df136e12fc4c7833712c6038c33e85a2866f198c32b83368b4713cc200883b104a23a454884e980fe15aa25fc6b713361ad435984e90ba212fa1f5c0a311721adc4cd84f30d6a26cc44a86b30afa15bc35383eb0b4626dc20486251802174c550803707e614d423586550abe155c32682a31439168e35385330b4624a437686ef07d9248607a89a4866f174458e40f581ea293419b8a670a121b7c35986db0cfa19fc28486b50d6e26d42ed89990b6b1d0c2da8a8e8643045c35189210641299e05188ba94bb176c36f4a4d866e028c1b388ba866f03d405186b30d3e0cdc55985e10a12107635b88ae866f03d405186630cce1acc32b834506ce289435b88af066e1bec45385c90baa22cc58584e905ee22b43cf83d3168503d61768a6714ba293453589f70d66290c27b81170db61b7c330867f080a1d0c19e841d055208bc00b800f01e929ae3598a6b14db1adc4ce4a6b89ee29ac33f86da94d713dc08b87430dbe16d43304a678d661a7c52e86db149a13dc4104a5d81460d9c4584a4d814622c2490c481181a24842da82e70e85290e35a86b7132d289635a88b48fc325a43f088348e0b171c38285be941b1a4411285c3189e0b9a501c53713852806110809685cf0b9c57c49d589ce0fb449444e98a661aa424084e709d1168e299848109ce1a542d1892893870064008801b1085260e00881f887db0fbc1f6897f8872006400d83c492f713bc2998ac492ef11ac2b54973845228e24b8c5350a5a15aa4b6ca8d06710fa61f484b092d30b9458840478086011c26a49558086011419c494d9412232a48fc9871196267a471c99f18622682465c4e30941160629983f0881f103c2c047f58fca231c2e588d48fcb17442e6895e8f3b120c3e04767896219962c786fe8117022c60746618116280232cc08b17cd187604586588bcb022c3fa40118116004200cc08b00311766045894c8037022c00d44b981161d9a20dc08b09710d0604589d483ff022c50140978116025a051c1ff014626ea17dc0cf05f1028e0ff80a311b21ad44d986b912260bec35b899b06aa106c4b186650cce1aa4353898f135a138c1a0441b8bca10043ce42fb83fe26ec332841b03fe1acc05188d90d6a) (ReplayFast.packedGroup 6 0x242c15b83bb0f8e1d7c53f895b13461e4c617876113251d4646880d103460adc1dd87c70ebe29fc4ad89f10e8b17cc4d1447f85b60c5c0f881eb150a1f8408c848915320304154847e8a37200445f43df859a02dc36283611642011401981bf10a10ea616d86ab06ba2ed405b876486ef03f447743158c5200120b9c6ab07220e6c1ca889f01e61b1416d8361142e0cec1c58173062602d40de8033106d0b3616d836106290a26355839107360e5444f88a105c61bc41c583850e021c0c228851d075219fa0e9c69f0bde24ca07ec0fd134d0146028813282bf08c445840fd930e03364d282310a3622c44d180d706aa221c49f896f0d3a1a7c17681a3071a0ddc37880fd07360e7448589e711a207643cd8ab70e1a256c3cc87a10be606bc3b187f9185e264c066812d168a11e457d8325174203ec5a484430a4a0b343e78c6307bd03f606b83550d3a1a7c39988d10bea279c48582c9069610f44ee89930f32273436181af13d21f1c36b832b07760acc26d895b01ae1a744ee879f13be1e843fc80810ec603f407c82c9110e24fc4b78a7901a60164544874f03a608440db8769134211344cf891f07a611ec2c3815f051205da226cb71089a3002399c355056e07641dd8733156d146e11889a517a2268c458869f03461d141c8839b072a242c07982e30de21c0c228851a8e8b1a7406b899f03ca2adc4e687c70f3e277c3d087f906aa1a7c1dd82b711a217d44f3890b087a264c36181af0dae256c26d891f07a619bc24a8c0b0b0d14e62fc845c8a37146c29c40638ce60b3416784a10e3e1d14031450b859e2e72251c69d01962f045c143c18fce2aea17cc05b00790b862518a648463269c11882fd134a140c170423185fa08c44d282e186de2b2c4d14231930e08e4485839b110e24fc4b782fd09b6269427b850b109e264c4ad847905f223bc41c89250dd20b44118899f0d320f4c41989a107f6172c2b1884514d6002e1fd85cb0ac61d44635882d001508c634f836f0bde07cc5e483c10462210c17080e1062d29ae3a8873798d6036c3d387d5020a027c39b483193d220c241cc69f06de2a041c58ad31072210a17cc9a505fa08e417c491b95c60fca17cc36f134617d4588868112160d1c16489870d3a13dc4c984790a16256c26d80dd05f2305c3d0899f0ff22a1a118c5ef06de08c22a6c69f0a9a268a2d6c6a90906246a2a4c6b118bd0106075804116f612142a44013802616b22a4c31703e629aa0cac5df171d000e00186a909021b0c56b8bbd14461e340ca8549086214bc5d4cba91251000e25f800295a7039c5694b8f8ade14a20c4c26b04d217941878188926715c4311859681bf037c1ee8933171d2e760658b9c971f037c5c74147828e0194188cb89062d0b7e16f8aef06220c541708a8495fb1aac0f985eb17860f043488afc97071a740658b828b5b0da4070848902220544037885885fb301c17e88ef0d6203ac2d689a506da29a436f89a30d0e1a142f38c0285fb269c11c890b180e23441a6839b0b5a26944d1888913422bdc3d387ab13921ce4106834d056e076453082f50482267c06185cf0c4a0bf44ad4c07934e26944c388d10472242c1cd85ad180e264c4d1888913423044477836d0dbe179c606899e98230d3434e8c0f859227fe4ff8af6981b07745db89a30a3e256a603c9a50d3e261c468823912160d341cd85ad0d8629a436b89a317e223bc1bd85c90be622244cf81e112b626841e98af70ac61e9c13b858497e31a7c51989a2973f1b0c3518bf1096a0f9c2028bbd09aa06545cf4c038be62e665cc83168b07160c32d858897ff1a6c5fe41638706058c1c343bf8d8629a2174c57705d22c720c8c191002e0efa5fbc47908fa0422573c69d01962b9a0c8c6f105ba0e2c1df8313038606fc34a8383070e121c0b1c19102c520be0df882e94d30db45344be791f2295c1b686da97b723cc44488f4801f100c0074b9d88fa2b320f1c1e317392b160f781f7106916b62d685031349280e2978a0291c7083401245ad89b608e448588d1130e0e6c4d284f70a16213c4c9895b08f22b14477836d0d4a0d341cd89a3134e14444d0849d041a0fec2e78711175e16b4168882d124a09dc378838b0e022f4430b88e2877f0b7437883bf02e52f464d18bcd8bce1872562c95b11a2242c1a689870d3a03744ee8ac50f32267c4f4800f15ee26824a1c6ef07da12da288c6c112851116222851116f9003e36085d5001d2f2636089430d9d2f1e46c8bc5869a244a5dac2dd02e52e5e4d985cf12c520c616886e9017a20c43a84b958b8616f40de8b94942b07342c245918b221c02452c2dd1429003e2b78b970b86003c0de88a4974f0cac196810300792e761ee858491f70e6c1ca88fa960f2c1c4c74b7981ee2de25cccc5b006e12d21ffc2db06c601045ba8b7a808301bc032804101d61ac418b81eb03e60ffc62d4b9381862a1a5bdc0eb0d62054418b8bf5008607ac62e83c509692a1e34c8a86912307cc2f5831701ce22421c0c21d14ee15cc0ef838103952dd6070810f02a125561b185e50582044c20d8c08920b07945db408f8a8e023a2ebc3e70be21092264c5e504d511c644a89ad0be210942eb8904811f131c1fd8956811b17dc238404580860114046808f12aa13241d6476784ce1d9a11cc239134d282e1658a0a8473)) (q (ReplayFast.packedGroup 6 0x1aac0e282db01ce0c3c38285ab0b3a101409d8b7107e62a44377846b02860a720c8c9b311b21aac0e2838b125a0d1416d892512fa224c4a58895091e26b458381910ac617340ee89630a0e11b414e853b027e2cac25c899b012211e42a5850f0a5a1bbc37f86171676207c414885b07561e5438c82d705b20a4431981c780f201ec4e8413f8d560714187813e838b2d6429a852d0ad6304c0fd413f95de0b6c283846d053a0b5409f86cb022e15143088887067904fe35582db06262bbc073850708da0a7429d88d9135a07744d985cd124a101c0e281c70d06072c11b8a1115b204fc1fb8420846f14d429686fd0ad6152c13c8613010e0eba0e3c2db0c22064c09a854b0a5a28420e2c46d0a0e22541018227038e07140ff8a110a6a14b437c86fd07ee15ac2108615009218c412188ff0e3106461a282db135a07742e68563091e2c1c355889507a6161440f882710561f6c11e8bb713361b2c08b883703222242111c15f04460abc11b8a630a0211ba11bc34502be142436f85c9091e1a9453d8ab30d0e1b0411b85010ef20b142318911133226e44b089ab08f20f4c26e8bb70d320c7e52881cd07160c5c53580f2846f057c53d86c10d0e0d143528ab30a121b7c2e48a39118a1e4c3668ac117c211e418f8a4f07a613745db869914a207341c5831701e6030c3748236855f17c400388b684470d1436282230a1229ec2f086df12aa17d44dc42238d8a0d1445d88b70d3e2b04003851116a62acc4538af5113622d445988af113a1f3c16d80f70fcd087e03785070446087c0ff8aef02a909fe42882230c7e0afc157864f0c4209fa428c1ff02aa053c034810d012d1efe5e385df068a1aac16f838b125a22543df86c7028a0c5c5c489f900ca2c220a2c5df0d560b7c1c580e115de0c1c428821f039605145fd8aa68f7f10245e3834505be2254201899b04de0c5c348868717121efc2e1426f89ba2bbc2bb826e90cb177c4e585c10446093c0ff8bf9012d21860328b888f7f019411181ff02a909be0618aef060e2a1c10f81cb04de1fc20a9c06f0a0e17dc23688771856101c0a981f1188e0fdc219887482a717dc037850704d209b414f85e503fe04540a9478d87a6158c430885f0f7e09dc027828598620a142c2400b88f21374005476d89b613cc4cd8479001511be47a8347122110ae478834712190b16280850903e617bc3c6876d184e0de4037842b053e109c23782c48edb1a940f985ef0f1a1db44328b7e94d7030c37482d110891db60f985ef0ed9298e60f8a6311790c7e480834d118d08de3cd8845046e0c7c45f4a4f921a0d344694a39921e0d3446a48c591b60d3448a479392220d3446b46cd92120d3446745f1918a227a2a9c6c9068a177c331865700ca20d2238c06f0a0e22541a289ad08e217c400b810f084e1e4c0a985530d9a28361c6870292371a0433b86830bd618943eb807f123528164d984090b92172c4d689b712df18943eb834115c60fcc219846b10e91f5e35385eb0c4a0d042ca42c79056158c3eb82c707550bbe26e834507a60bba1e4c8950d96045c547841d140a12241e4822103fe3082177cbb705e60bba4aac8f906a6236a177c2ef10890d264aa86c90d5e0b6c25c831704560d2456249558a122f8a0efc2db03bd12e628381ff029e055408984b890a319ec344857717ea214249fc93f0679077e16a81de927f2bcc11583ac82e305c424949338a0e189423685e910ea109c32a864d00d618f4161491f85b613cc36581171656247c5028b46924b1aac37186e9125a0e2c5ac87010a5a304a14ec8950aae157429a852d03fe15ac609863d0dda194414f82a1053a0cec3418614923f0b6c27986cb022e2cac5478045140a22ae07380e10791229616d84f30d96045c5958a0515dd22465958611067a15145778887844e0eb20a1c55f0352152a09dc62506821aac16d80e701c204ec0a18ac505aa16742d583f315b211ac308833d1572156a11ec4db09e6266c1fd823d004921de2fb8a4e909f0b6c44a8963136e141c03785f708da2dd42138a85080e09b4421c6cb12a920e60f986af062e26dc5778573112120de3658117161e18441fc8a72904713cc587443788f2137421b480d8c4a0d045e145c5808a0cec0c985e5012e0ab43294575844a178c36285b909e22a2c2e285751046283451c4801914a0b545da80bb00660f223f3ca17074b0cfc1548203045e1e6c0de83a48f9f2b0455986db16a6229c45784db11660fec5498aea8f37172c5ef479383fe1da41a2850700de30240aa8153012e02d423788ab10691db65f9878c8ed323641a988f6837f26ec57786f1037e0e0a3a8ca8511b1187e206849a8b531b2455243eb805600d45d8426f84de0faa00fc1ef003d057e247815f134d14a615982bb0e96278c38f876d0046187a1bbcb2d0eb90ca62d489f085ab0b745a140d587362452028c0d500a10b4e2ef864282bf08c40af8377134a1d841698c4106b21b143b488d085a703440d186ab0ea20dac3c9890b1066268c4d089fb0bea2b2c34186c309b614a44c9899f08f2040434c8563025a12ac3ad875d0ebe1d8c385853f13d2275c3e3880d065212641dd82d505a6084c1ee82bb10ed1e4e362876993f6268a3b0c6ab07220e6c1ca890b01e60b6c378838b070a0f7c1c1475191a203440d186ab0ea2) (ReplayFast.packedGroup 6 0x138c0908345091e26cc50285630052026c08886cb13360fec54387f10fee08043ec8aeb024e104a014c07903ce014c0148b4081370f4c10181130ac625f4449894b022a1fc43fd87f710561cac4ef809b18621614319861b051605f40bb852502b6274208ac3d30406044c4be88931296125424c85270a4a19cc23e80e10e5a20b43f486330135044e2b181d503762f72088c2db06760cfc0c980b5150a0b541d680f1054200ac131410d815226ea05fc5f70bca02fc1108264817f17dc2f28c25012d02a6005835906aa048405488bd000e30da054c00b06b20d3c28d86c502420d140af86a5015217844f88ab309b614142e480bf000e20cc5eb82db0d8a04841a289b112c226644d583fb0d320f4c2b1812504060cfc59b80f717162bac0e68870817f057c1a2800b06b20d3c28d86c50152178428284db0d4a2acc16d80d111d2231c46b84790d8a0d142888b5311aa234c1fd8125150e080c3f88b79067d02a600581211766001c4dc403195fe01ca005c34502be088c45c8895137626dc0898bc7122626fc35582df0016177c01889630a0e01bc10f81888063088c0898bc7136e002c2ef815f1376244c4df8013135a22e41a286ab05be0e2c49682d1015224945e288950762102401880bf0f7e07ac13f8750817f2f1c2ef848f122626fc0098b07068a1aac16f838b125a0b445e2889509e6266c201847902221d4418288650c7e18ec0ff80bf021a052c0348097022a170c3428681018205846098167003104562b0868f0ee603043dc8a1e821b04f408684c8817f18fc0ff85df0496093c2dd85b7029602fc0868695012e1bdc23986548223177c3558317028e1a44343868d171209b42de863b0c8e1bfc29a852d002100c648989bf178e0d1435582df071624b41688895061e09bc0a286c71335002e0af8223137626dc0898bc7122626fc009889511720d14247800b02a6258a009c1f31019002e01882231366044c48989bb137e2f1c45c83450d560b7c1c5892d05a2057c4db8925178a22541d8848f081228142028afd135a2c1c005876d13362c042f280e10f4e045409b8751060a122400981110a8605940604137862e2184131411584060ccc07b815100ca093c18840e187a6158c3db8277050a0df2018c2231366044c48989bb137e2f1c45c83450d560b7c1c5892d05a202a40af89b7124a22541d8848f01c22bbc183830f101a26b4583815312c61014502800b0eda1e344cd81150d061a0458085e50062086c0e5826304f204dc2688543182615ac0b3c5350dfd045644a88251826059c08a82bf0436098c09b84d109aa14ec34587190dfe18c4586411583fe00c408a8545033100c60ff85e5012e11cc018855e8227088c4db89bb112a22e41d883b7068a057c0ba876903f608a4089850700de1962089c769044a1b2444a822f083a045c08781130806154a117c4f308061902114c2250bbe1b2444a8aff12d20cfc0c981370cc507ee111815f076e0ec44dd81750ed226dc45c8345091e08a4115896303f626b42f5896e8457141c037887702a2045c20341fb844626cc2b1815f076e0ec44dd817511ee123c3d2876911720d142048a0507a607ec20282f305e2161440f89df040208ac4cd84f3079108ae23c84370e1619d2114c22302be0edc1d889bb02ea1da44db88b9091e08a42be85eb0c3a1f5c31286a7101a00dc1a081ed12d220d405d838d0de201fc34a83f30d96101c23842298186088c0af83b7076226ec0ba8769136e225445c8345135a07ec4b1850700de17dc1f5887712d2101c10ac84314b507ee11189b30ac6057c1db83b1137605d447b876911720d142478409140a10140fd83c913360fec17784dd150e1c2446487f083f7158c11188b902be136c279899b07f62a1c3f881ef840220ac21b81918e22169a0bac31d136e22e41a282ed0d5607141c5892d02ea08cc1ad87b30f620c0c0c881b183de0f2a0c8c8a5133611e411982db136e2494355831d12fa252c24789b3109e102450284dd107226b4583856307a6064418b81cd0c021614293852514821c7413a86190c66181a0c8c56309ba0fec0618aef150e1e6c0d887f1042a20ac14c85a682eb1aac0e2838b05b622541a2819102871b240f7831702ea0d24562810f127e050a0bac2db0d5607140f783170d9222540ba89630a0e177423684b902aa18fc19d82a10ca505d646c82db135a07742478b070d5607140f783170d920e2c44a840907a617440fd80d90806266c23c84dd02ea0556115822903fe07f4016815483f726b446c85d107a6102416d81dd091e2c1c35581c503de1b241c584db09e6100c4cd8479045e05d6308833b0326043c1d681fb0c7e171c2b086890b0a1bfc41386170ff22a7c5228175092508be279899b09b626b446c85d107a60b6c0ee848f160e1aac18b86c9038a2254115822903fe07f4006802d029603dc089809708e607ec2ad81f70a76185c2a38c650b1107ee29a852d0df215ac246892283ef1bfc2ad86ef0a9507be3648aef061e08a42bb81de83231aac0e2838b05b60d1424781910277039c18b8ac500ea141c4998b2b080d01d608782db0d560c5c0fb81ef0c4a050c117813b011201d45ba4143821e0b6c35583170c220ce4342868115e603045b8851d02c904ee1178089053e0aac03a86510aaa052a073c6250682))))) (q (q (q (ReplayFast.packedGroup 6 0xadc0e8861b0776016c0c08a3b01ba06820ddc69d0376173c34e890d03c20f4c2b181718b0a20a43d18112827b123c0af812f019604dc176800f027a229a007c69f0bce18941ab83410806165c2ca803707e610cc29a88c115b2003c32b81f8827b22a4451886302be04bc34e809b091e22cc58585d107a62a5c026813d0f421e7c3fc873913be2ff42c285610ce219bc2b188b50d8222242ed84db1516128c24980df0b8616f422282030c6209041d98718827b306c17a41378196057c097869f091e04dc284813d0bce189436b83410e7504f6097815f0a12222434f8165013604f4479895f1352243c53d839b0d02230c26e847907a6174434c82b703ba07ac30b85891052209c3e487f9077605c454341eb86da1a7c37f87010a460e2c24980f30fe21fec16889e90f921e2419683bb1546092209ec15f013607ac1cd813d11ca257453d821f8d0207ee34f82b703ba2504170861705a21c041c580f2827b057c04d813d0b9e142434f88f106da29ec5598681132a13741fd821b071607ec079421b8e021c0c22886210a5a199a0fdc2b7041a15e4168866d033624ac401413d8b9e026c34c83d3027907ae34f81650a122374480890d06da2acc48481dd176d04de065815f025e1a7c247889d026e07562f3862506ae27c41a0800f14aa165a09bc15f025e1a7c065889d0332228415b8289114e22a4451809b11661a642e883d3026e227c0ee813d116a1b0444485db151613c4457847905a207541dd819b034a067c0f586170b12207c41489e90f2a2e9c03c829083d707ac29a852d0aa2271c33f41eb8dfe1a2449e85bd08d618fc0fb8655010e0b0a0eac7c310621f120ccc6f107161c0438184510c4214b433f413d8ac60adc0ee893914c104de45988a7113a1b1409e813706c20b6c45a8ab30f9e22bc07b83a48197057c097869f0136123c0cc80cb015222dc0b281c78d3a24444d881bb8736303a054c0a90da1032e4b0869f116e0594440869d05da24444d58a2f07360f4c19383c10f321e7c337856513d2277c2d7839317fa082419389cd0f8e1e7c39c87a10ff20f4c4a389790d3a0adc30d81d10776015402d8181007a219c06581a18a4a126a0ccc15f025e123c0d081bb038e22dc4b0815f0a121a7c04d8911073623d44d8836d14f6173c36f8ab30d0207544cc80f309ba0fec168819883ab0b541c58590838f003c27886d08377057c09788b703761b0453d88f4837717f40e0836d11e906860af812f0d3e059e0b288b6825f026c0af89b911b6059c45d818b025e0684282846d02c22fac35083f9135e07843fe869d09be11e43cc87a104021fe426086970a762b420d0c12f1372059c45d88db12ca01740c5869d09be065e0ec8a36825f057c4dc818b08f212ec0b388bb11b6026c24788f914ae05844b284e300ba0ca448a8351020226d400789af0d320f4c097418b8d7a04744ce416791b6057c4dc809b091e14240c5869d02ce2b041b3891507360b240cb86d113fe26d20cbc509023a26bc0ba8379080e2b041b38915073611b42f98509023a267444c8981129e225c1938799139a27a442d87c7109621341018209020a2fec53a86310c7e07fc5c8855d0a3214ec41e8abd0e3210ec15886e50dce28ec0d283ba82cf057c4dc88db0316142408e899d0136259426e8167122a0e6c1648197135e1b444da85cf07f6066624e8711175d065e0af89b911b6062c4b28167122a0e6c284811d08061a7404d85d107a6078419383c10f3215842b189e9136a212c36085db1039059e284811d133a1b140b3836716a6176c4d78b4b1369062e284811d133a23e452b8be706da05440b286870d822b044d78915136a25941068bb718a61e6a0c4c433118105d623685050be62b0420f8427029200bc2248b9082cf14241b386de82cb1b1453e41618a0a2eec5f541518a120db45f0413d938a2274284836714b904de362813714fa227209bc6c514f60d8450b88b501ee1f3a095c1a116ed049e3af87831671049629e81088227037417a410d86fa06cc10b40a995161b3a04dc15f068a002c1aa8359069e02a447b88d912260b6c086809b12c6044c2fb846d034600d601a86c9044a297c2e240358d5607140688ab508da23642fb8013124a0b6c090848f006a0c5c3a881f10176297c2e28a990d02266c203812509be108c024825b0ca6195408a86310dfa02441568a01035a03dc5b6812b0a761d6c42d8718817708841258114806b004c4d689b30ac61aac0e280d1071624b455a848f160e11b42fb892505b625f4449894b112a048418780bf012200d407880ab016a02ec34086cb1336101c23c8115024a108c12a8339032e062c5b685230a6a14b437e8afb003219343f887fb0bfe18c442d83ab0e561c6416b817d0a7a071a092c07f07ed045632986550c42190a01ac035022902ee043846d016a02ec19e841b032e2db429a852d0df21bf400c86950c1e193208ac46d0bee019c1f5842309de101a089c0a9136d026e00580a906b223641aa88f7069e244c08686ab05b62254090834502be123c20489b7124a004c0e289ad160e2ad41c5892d0346044c18b81cd0ea207c404d86c9044a0cec0c986630e4a0eb204dc0d107a6138c24789b3140a158c01485850136209c54c87f9150e266a089c121068a123c08986c9044a0442089c0d107a6) (q (ReplayFast.packedGroup 6 0x2b2c43188a31152227444f88af114e136c0cc828908f2172c1e983fb01e61ba416880e10e6e21120e3c36f03a9059e0af8017018a082409786990d3e23d445b8961122226640b3836b0a122edc2e583d309ba11e40e342098bf21de44f981d586d622720e3c687063d059e47a8a7b116d04be34f89e702cd03164d7815f002e26e428088bb0316071c0ea89b5025e03120eac15f002e071c0c5850111760754062c0c51229075628088bb038e035c0c584df08f21b141b28ac112ca12840b187f104021c2c21b41c78a0222ec0c584df0bea23e452b836b13de20cc4f88ac10d0e26d448a896507322d443ff81cd13ae2e4c18b4175920211844ac416388f21a6454387f1027b0fec1008add058d04be2fa83651582119207cc3650ae903160808b6680d7141429c405789ba2a1a01fc6c10bc61b7200bc15f091e04bc34f8017007e012c0b0800f827a003a025c5e70c4a1a7c28481511776003c236806a802f005c0af812f0d3e026c469804b0242015c45e80d7018a1e843cf87f913be235c0b088c709c60f4c54388cf0df61724578845a818b2bc43fe40578096048400b88d302be04bc34f848f007e058407888c701e6015c5df8889117e23543fa856305a203440d183950dd20f4c34c809b005203843e287a707760e8c05e802105760acc10880f90cf1015e00b815f025e00fc02581210d3e058446388d3013613c446783d309c61a640d180d116c21fec39f812d01ee040445f86c506c20b6c4e2833f11aa080c3cd404b802e057c097869f1136059445f850911a61a64247803f11122eec46a81750ac6231c3fa83d3009622f457883c080970f4c34f8165117e142434c836d14d22acc34388cf08f2137418f8bb6807f005c46b401d8d3e1bc41c587030e021144296800c802f057c097869f007e015c0908161002e2d6c58c8a83157e1b141b8869f003a0e2c079899903460adc4f58910802f057c01f812f0d3e015c09081610a0a252404d89fd002e1a7406280f30dd20e541658b6b13561e643cf81e10f6a2d944ef804f111e25e44d8804b0ac6180c50581e30b0a11ec23e83d90fd209cc39640c582be04bc00b805701ae1a74176869f007e14144a4812102c227f4204809b0de2223c4bc8947135626c451787fd03461e843cf87f90e72277c3c286170dfe148c57d82b70e661c4c1fe4017825e1a7c0af803f00ae04840b0801701e61a7c0af8505129223d44d583950d3e026c0ee89b1056e068c06883bb0af21f1c48887830411015e097869f02be00fc282894900ae2d6c2f68abf06f2031423681610c4a01ae213864d0caa01ac065c2a305850316362809b116e0db40e388f480af057c01f8505025e1a7c247805702c22eec0ba4057825e1a7c0af803f0a0a252404d80c501e60e5402b869d059626ac0f0876f116e26c43cc816513d22994488405781e6141447a80571355031600b89ab03b2037417a879f0e72076415b869f116e26c40b28a611221015e15b83950d3e077445b816514d2244436082d105c226c200bc69f0de2015c381870108a214b400b400d8c5a183400640178c5a183447a800d85ba0e1c0b1800d002e02dc5e54057871623d201fc15f025e123c06282ed03aa00fc0078960807f032c0d181d502be026c09780cb018a25740f087fd12c21e7c39c87a10ec61e64100887901ae1a7424782b70e660e741cf87150e26015c2d0888909b613c45a28469007e254202bc39d03c221e4498895301ae1a7404d895f0fea2dcc124824107fa015c103847909be2e8426141d5818a032c02e84e30d3a065a062c0cb02be04bc04d848f018a04dc00788f4826f123c09e813712c104f634f81d4826f1a7c09e81370de2007638087030a5a007209ec38b026d0316065812102be04bc34f809b091e031409e88e501e203cc1ca848f0d3e048407880f3044625720fecb37006606f40fe42238d3e068c06882b703ba0eec3e187c713d21e0c104890105a21e445328959146a257a104c6c513e20d8416d85c90db6090426d8a70827b057c097809b091e04f41bd88f10d3e06ec079886b11c207e61ca86e907a6174402e84e301360adc0ee81d10efe1e043c3878313ae09dc3ed87c7162e162420b83bb09220e5c30d81a70fda11520ddc3d30ba2138c37880d116ba1d744eb8277092a12b42bf413d891e1a7c09080f1026f03cc1ca81a316ba0adc53740f18de20e2c16e87030e02114429686210032004400d81fd01e20c62062c961019604bc04d815f018a23d44d5812f07a61a7c04d813701e60e6c0d180d116ba1d6c3ae875f13d2275c13b87c7017a2c5c11a83ba826f138c378838b0e06148c068837716b903164d588f5018a2442093c39111f61bc416e838507061c0c38084510a3a183459840c58d8a2204090869f13e20d8416d85fd156625cc09b83610d8a223c4a3899907a61a6402e84e3056e07740e88127167e1e043e387dd0ff620a431383bb082e0c942c28589034e10fc22a80c50ace1fba09bc6c506c2011416d869f07220e5419d80f30b662002065c15f025e1a7c04d848f019604dc176800f027a14240b28889037624044ae895f07362bdc42e832683771a7417681bb111a25d44a289a90662243c2e883d3064e0e6c1e087990f421e7c4e6866f0aca27a43fc873913be1f1c2d7839317fa07ae10483d30d3a) (ReplayFast.packedGroup 6 0xa263648742850b13dc2da427f8d62248213cc35313c10816051820484b7028c4344259859e128a0f1c69903c5095635f88e2849f1a9c570424385ca25ca11fc6ad13a908f627b8320846b0d6428d41958d7610da046c6a7032901b6036808c84471a9c38240258d76009208ec4f10239086e1a385ae83eb028c42641d58146212a0dfc6a50599007e357801e836b14cc50141998d92195a0c3c6a308bd05ee5458bba827b1b244d940438086046c04b412f8a4e01ec0bd40618eee1d1c429806107562b0c11f40f985c60e44355818f06be0cd40df83128153068c068812c8053061c3838b28802f057c247801700521a842f780c501520d5c4f380f9025e203431287d703ea04f40ea840912360fcc589846b02eb096432a413d91e62f6c3608a271516093456d412f827a057c00b802901521a844f383570bde026c09781990d82289c2b786d106022a2c0ba8adb040609342cd83cd16661e9c1c98914833304bc09e801702be02a401486a113ce0d5c0628222827b057c00b80290152140406288b50d82289c3688a8b15b6093440688ba8153031400b80290bde057c24789b90df607045eb8199027a075420480a9044504f601d813d036a23ca0ccc199116a06d620480a8818b00a400b815f091e168410d8357080e031440686250fae07d41a081b4818b057c014821b06ae005c28080c5117608d41cd843d133908d600b821b00521a844f389148437031400b80290bde057c4dc86fb038222dc11e801700522f5c48841c186de0702062c5a1002e00a42f7857d02be123c0628357080e03e40978b6f101a1f5c1a08ae3036b06241f985051582097443b412f82be005c01480c511f203e61b58ac10951031600b802902be26e447a803b86d6059c2544029802e026c0af848f018a1a7c014803b135226ac28085f513ce22cc37d890d054e26542038101025625741cc88070f5e213401088f101e61bc41c5821a807700a40af80c50d3e005c2f188330b261bec478836f06ca2654459890d054e10f2014c15f018a1a7c00b809b0d3200a407c85f513ce1bec01d81d508120f4c20181b509c6035c59987a7046a0e6c16489dd025e0cac3d0879f132e230c10187f913be170c24a85610d12148c37f8617046f07942c3423581ae138c4848a8704132d343fd41b582be005c2fa86fb0d3e279c0ea809b046a08240b1c0dd025f137434c89dd14122a1a01dc15f018a005c07c85f50df61a7c4f385010052123c2d08407007604ac0ba88a6825717d434f81b48077158c34c809b0b960f4c09784e301ae2ccc3d3882d0ffe1f5401d816307360b241cc834b07820cac251896b127607a40eb82130e462a24095805914f1058e01d83d30b96158c47e890907f62a7c21b85a7013e10443198637087e2c12097c3d30b96158c34c889f03ca0f0207cc029018a005c0af812f02c603e40ea86fb0bf2178c4af41d582be005c0ea81990d3e05d428289490447265c230890e83ab1a7c284836f0ef200fc4af41998d3e22d40cc88a681f31a7c035816501f2257a0b1c15f002e026c0b1823704461b0c27886fb097e178c0ea890e847b0e6c21e8998846f005c34f89b1116e0dbc2c94235913e243c1b785e30381082634f8997118622bc2f185090dad058e34f816501f226c2097c15f018a00a400b812f02c61bec2fc896082c7005c0b18209044726642308910841322dc3bc896082c7057c34f801700d62582097c5a102be0314014809b08120f4c202812f16661ffc0b189110732266436184f103ab0f4c59987a701ae1a644ee85af0f4203dc3fc84d508ee232a0b1c02907a6026c0af80c5025e2ccc3ff80d709c61a7c00b86c506ca2acc4cc84370e16058a097c15f0d3e005c45b850906de2acc48289988053057c062869f002e026c014813d025e14042fa89e70df6075444e88dd11da04040e3c4e3038d075634f89e70a022f544fd883309b6230c45a890f0202071e0d180d10fe62a1a09ec69f027a239447981998a0a252209ec36b1066059c4af412f91ea005c41989b080531a640af80c50d3e005c04d848f0b4204bc09e85f50df6101c01481c7033223940dac50508da21dc180841f0d0201fc017419989be1a7c4f38bd513f6141434089010202068c068812d0eb61d744f489d700422bec0798523175900a60af8017027a17d437d869f13ce138c01488dd11da0e643ff89d701a22a1a014c3d30b96138c00b869f13ce158c34c809b13f61a040cc847914a20e2c07988fb0dd20754481886f11fa068c0688029153e1e6c54388450c2e1fec0da86ff0f921cac29183bb033a14a20eac2d10f2d06660af801713f61a041b583d30b96138c2fa86fb0d3e279c2b18699013625ac49d89090736066407986e905a203843d3875d065a0cac108821303460344014813300b22a220ccc38b05aa1c043818451102e18842968018827b057c34f8017027a2acc1b588f4827b005c0af813d11ea06644b041c791da25640ccc36b02cf17e44f9413d827a005c04d899911ea0dac488810107322d4440381cd0f5e0b5401080f2827b057c34f801700d6258434f801706ca1b1436d84db0db217242b1899907f623d409e870b0e122f4c21b413d88f20f4c36285630d32058c09e80c3103e28545c5412f8ac61a640af80c50d3e005c04d812f0412071c55981670a02))) (q (q (ReplayFast.packedGroup 6 0xeec07b82030336067c0648271041e0a6438c80cb0156040c3a8899b0d8e13cc031814e819703dc4be894b112622e406581cd03ce09a438f806f028e1d544b1814f04de0422065c28d051e01ec03c86190e461c7c3f18755024903260cf81cf0eae1ddc060cbf7042e06dc3b9400185a2013c1bf827104e609d40ad815902ba00041dd81a5039e05ac51d87770e46186c08681e705221ca43d5400185a2013c13982710f861f1c4f48021021a1dd43bd871f010a036c03c81e707ba0004398403d802e26cc0af89b70d5607141c5892d124a25f44a588931172026c11982b70276244c16880990ba615bc3128c01003e165c1e68aef039a2b1418280ab007a013c1bf827104e6055c06087a713d2275c3e183bb0336073c0b4816d02d61c8c39384950092294a060c021017a03dc10180c10d0a1a2c2458bfb09d100f615b87b90f6a1ea43e18021017a0eec07b819b033e06940a5803d0092036c03c873081330b4400b82b7136625f44a588930136123c58389ad01321ee43de87b50f6e1ea401180810f86217c01080bd07420eec0cf81a5039e1d3c0428757102a20fc5fb87730aca150438c80cb02b60324081812f04a2149423340cb97ee00f408480db07ba12f424c4099802e26b40ee848f160e0b4415b897d1296224c0af809b009e0dfc138827304ea056c0ac815d01c619bc04c81a5039e05a40b6816b14761c8c1ed861b1022126a04cc1dd056e08cc4be894b112626dc1dd87c30f8a1f1c4f4876b0f1e1e0c05e813f12c61774236814301320ae430b8655019619320a1c03d060628ea09fc1d1126a0be2071c2d106fe05640ad804f04e6005c4d681dd091e2c1c15b897d1296224c0af809b01c60eec0d2817281c70b444a5889311721f0c3e289e90756008423b847917ee03dc4cd875509e6038c38f893512c504ee35581c50716225416d814280eb005c4dd88b902be026c03a8a1906be04ec48940758b42005c4dd815f136e1aac0e2838b125a24944be894b112a224c45c809b091e01d448982d1027623640098153160e26b44b185630b960f4c07087a7004202f41098211027e1ee452087730b0a30c423d847d03ce186c54a413f81c21f1404d804f06fe056c0ac813f077606940e7829b03ce1c8a09fc56305760a0c3a78c310eb2207c5fb83aa827726dc35581c5071624b416885a1124a25f44a58893117208cc15b8a650af21e9c3d5819f034a1edc4eb8739009e0dfc138827304ea056c0ae816902da073c51d87d10e460f6c0ed8935092a29844b184e5135a24cc25d840680eb168400b89bb0d5626dc0af848f05b601d446c82af109e004c4cd8a05160e26b426e83fb0ac60f4c07389d704ee315402b40e7905a1ffc2d3871112a101d62d08017136e057c247823301ce2c1c00b815f136e1aac0e2848f0b4208cc07389ad03ba17342b182b705b60e2c496897d12962254449809b027616145c083d312c611b4283813f097201d414e8b2b01220b5c16c854b0a1e072203ac48f0b4208cc07389ad0b9a2e040ee8563124a25f44a5889300ea1ee43c18773048211ec23e8207039104ee15b881f105206844ed40e785b61aac0e2838b027501d611982db0b421aac0e2838b125a24944be894b1126123c027837f04e609d40ab815b02ba07244d680e700ea0c5c0d58ac5021e0304342841a8393158c2e681dd0b0a078c4e941a1936e1aac0e2838b125a0adc0e487b504661684492897d1296224c247819b033e069403a89ad0ac617340ee81730ce60b5c16c81a080eb0b6c35581c50716039c18b8ac5021e114c03a429b8ac605ca0e4c271041618dc14d41a183ba1cd439180db07ba01e40f18a45104e186c30c87f9034228ea0b9c04f06fe09c4139827502b605740b5874b0e3e28ec1ed861b148903e63be884081eb0e6c1ca892d01ea005c47b88b9122603e44dd40f5873605cc07a88dd12260db41964173872a24b41c882e302e6227447b883b06ce07220b9c395125a0b8c35b86b3072205cc1af81c916ae0c4c19441738d6e0e544968391117205cc1b08328865f17242f48b150b4d0cb635980f511ba244c2d1833712221a9427b85db0db90ca617186b3067a267408b88ba86430d743648c4881730d7405c42e5869e0cbc05442ab87220e5449682ab070903ce1c8839505ca03ca18fc391073623ec1c282dd0de20e2c16a8bb5070600cc05b882e85cb0e2c37882db070a0b941c143198a121782189c4570bc10c4627885e0860f2b542dc4285965622ac1424173917205cc44e410d85a21ba408680bc860701e429380db02f909460cf81cf0fa209444938a3b08f61d22128c3030e5e20641288a3a860711ec29e870709360f4c272425188ce0f6423c849a81c31a64070406386d2018a05dc25101750b9635282e485c307b417042cd88b20b32163c5cb058d0106358804084f31a6c13c42438d92090a11ec367047905162e683fc81c3172c070406393f6051201cc03900c50c0635f8ba685e71a6c48b42f18d363012177c6bf0f2d02ee11280ba85cb0b6c1ef42e185ca0e020a3c369028d0b7e34d83c0859f028c50542cd87861112163c6990c010b1635483f0845f141c117422986c608a2157c35f123d0aae1c583a881bf1a6406f400389d6000a020c3690081023e35d808e85430f0c5be429f8d92299a145c6cb0fc1) (ReplayFast.packedGroup 6 0x28440cd832281b31a6c0f0876f0f32028c351888512ea27343e3879f0e720b2c5b282b7064609240cd80d91722257a071c2cb0d3607843b787990f6a0dfc05189e90f3e1ce45b28979122226c40ea81f504be02c40c189611102036406dc2b70491036602a82f8818f078405182310d46031c0bd8885136a25d44a2890f0de202341cd82c9064e273c4cb87990f3e185c4f4872903ea0ae415b8105052201e418040c783c226e44bc8947122226c429986f107360b24193825f139e0b143cc879f12c2220430b848113d21ca44ef899903ea0ae45ff810507ae0c02060c04100d200f405580a304621a8c042856313ee030446b88db117e14cc0638a0d0a661a0437686ef04ce1b843e081411749035634d82cf08ee0bc2063c5330d361bc457889cf1576185c31486210f3e1f044ef848317da161a060ca630ac6028c11886a3010a07842e680c701aa17340f085630d36032c48a80c10a6624b417886e908ee0b3a06ac91101970c9c42e82a4818f1a8c1cd88fb1222030648a86f10a66273c17886290c42120c59840ab810a23c4025823111f214cc055836f02ce27d405ec6850d020b12055c8f9010a2f6c025823113ee298c45e88dd073614cc3518085041a23d40bd808d11da02ac46f80bd0f56203c12a88e5158217cc508846d0292109a055c6f10636273a046c6c3143628a409c8a2280971ad435c883b11e608f446e403d808201a401e80a30462005c0468991009617bc0e0404b80962632046c0a3002e02140468907046226244c880ab0736028c00b83270f3227a4152898b11122632046c0a3002e08c436283670632264201ec041007a23aa042c4f70a1220ec118406980822274042889b00d222ec04688b10bde028c00b88ad0d4614cc36b868116e222da046c041117601a4042889b113a028c00b88ad011a26f445980c1116a178c35186c10dad030645885630d36028c00b88ad011a227c351853301821b5c3428681146212bc37f80c3079a185c4ee879f13be08da060c5f5116d02662408a290d861bec25f84ce811b1b141b285e0810b22741198069117602341b8808517c222da042c0a3002e22b40428533116102160518017115a1a8c04288b50d821b6a046c08d1161021645985cd0146005c45686a30109023636280a3002e22b435186d70b92023451988b6811b028c00b88ad0d4614cc04288b5111222da042c8b30d3608cc58583531152228c431856305e21a2c37f86170f0a20a43e487a30f2a0bd406382b705720a445a4816f077501a644e80a3002e1102020c2ed007a0104034898f117203ac1af83691226026435c8231136e26ec03ac5ad0a66304c13389ce80d30bb4614836d115a22c41b688bb06d6226c1b0889f068a13ec2998069061628c41338685158e01d43b388b280eb0e6c0fd88b50bb622da034c703000a1a2c49e844f095d0106176803d00d201d4020898f12261ac407586b9046213f404289ba808301d4034808d0182010411886b90b46061c45f40418a0603ac06588db14f61de43438040818301d4046850305da00f461480690466030417e83bf066d030607580c11372032e18c86851461032618f80d48183140c07581510dc22b04343868517310236176803d00ea01a448386b904620234055c8cd0a022632046c9070d7208c41cd834d13220c6434086c1131626340a881fb131101d603482ed007a22b445c8075113611d456588b680eb22ec03a88b50a2222da03ac8bb113e0d341cd86b1116e11d436d86df0d02179c0fd88b280d30bb401e806900ea02344c788d907fe13b427e8b570471023603a806905da00f4614808d0a060ffc5df88da811b1b144668991060e0c644c586b5047101d603488b911361b144fd88b680d30b6c176803d046628b40348075131e22544dd80eb062e2ed404680451366026406c8b57046214cc50384b110da2b1401b81550512064c1d682ad0b8e16fc20c8402813313b427e8b5705f9023607586b5046213f4042c5330b5a099c4db8c130dfd01d6034823305da00f43628075010a0c6417e808d0a062efa046c98b149a13dc330408585da00f403489f7132101d651686b502ca08c2034c2ed007a22b445c88bb1162018e27d8bbe808b1b1409e403d807a1ad435c804511ee22e45ab89b31226036427989a4808b00f435c86b70d6a01d4022889d11ea237447983670a21011604286b3065a0114031851100d101d647c803d0d7201d4042c36d06c2227a03ac03d0d721adc35a86b3065a011403189c500d31acc5128a4309ee29a2031c2db116e26644d8811709ee2be41428b22807b03d40af8017136e23dc45c89bb124a1aac0e2838b125a01d44d9803d14320d7c1848913151a026201ec01700ea26cc4dd815f136e1aac0e2838b125a24944be894b112a224c45c809b091e00f446c85df011a2c1c0d8891305a2018c15882bb07720acc05587b90f52008405e80f704060994135830f0ea201a4042817f020a025c4cd863f0d8e13cc329840b0a9e053a042c74f010a1d643bd80c081570b44027837f04e609d4140815b02b20574042873514761dec3918527021a036c3d3876b02f9018e00b815f136e1aac0e2838b125a22e44d988d90362244c168808d135a123c58385df124a25f44a588951126026c00087b90f761ed43db87a90e521f0c42f8021017a)) (q (ReplayFast.packedGroup 6 0x1e843fc80090d4e25f4449894b072a24b4378844d16e20adc4d98b970a460374124824100aa016c1038b490e4611f430f8ae6801300f44db804111ee028c45c8231112a012c4d9800911b2177c02f80610a0e11b4026864d0ca6304c2f2852d03522842030c03d008223dc4d681e5007a22e402088f7014608c44c789b70096002446c806112260e6c4d6896307a6017c4d985df00161e9444a81130f321e844f4885b0ff20754101806500f21584334866f010a1b1c5fd85bf0c6218fc026871903fe11ac29d856b0a5a1562042c9631336100c26e85c10b86124c02686770d02148c32286fe80f30194020803d11ee22e40518231131e1e9400589b700be044c3cc89e90096002446c80611226086c07b839b03aa080c3cf89df0f421fe442d82c9135a258c1e989b30bbe22542c3861700f2266c3638bfb010a0eac37180dd0936148c37f867b0cfa16fc42c804d0a8625da042c89508ee19ac42c853b0a86151438c856b0bca18c42254079807a22e402088f7014608c44c789b70096002446c8061122626b44b1800b02c50196020803d11ee028c4c7800b117208c44db804b001223640308913135a258c2798163133501864d985df112a0114114822f044a196420e8065022e043c20181991069017e01e89ba801300f402589b3135a263c4db804111ee028c00587a5117208c444a897d1126252c0f089bb02261e643cf89cd0e721ca43e3800912c6141c23685dd056e01343268617182614b450885570522066c0ff854307760a4c4cd870d057201e423c8b4907360182026c8950c7618fc0ff89710abd002601e804111ee028c4c787a5001626b40f08113139a1f1c3cf89df0e721e843fc879913d225f4449894b0ba20f4c2c181710cde15940048913073607540f5821a801300f44d6804111ee22e40518231131e1e9400589b70ba207841e981710ace159433781130f3e01344e687c70e721e843fc879910b6012c44a897d11260c74004805f022e0f4c2e882b703a20904024805b010a0eec0cd814d0186126c291855f0ab211cc29d8545012e1c64149854101f20862042c39d1479017e4cd80dd00ad002645c85d103c20f4c0b885670cde19c4089879f13be160c4e687c70f421fe43cc82010146224c4a584db09e6096424c849301be266c00482cd0eb2151c05682b7030a06041dd404b807a26b44db804111ee028c3d288b9046222542d08563009626ec02f8913011a021403785f708da2ec41e681e515761e643cf89e913be086c2c380f70c2e193443a84330c7a0fdc0ff83eb0299021601e804111ee22e4051898f0b42158c0258085046102360518231131e141c042c963140a0f4c042405f807a26dc02088f7014622e411889bb135a012c2d0889506c6017c046806f0bee08ac43b83eb080e0b9c10a408d80be00f445c804b06c608cc2d08041131e23dc05182311126252c4b18405140a0f4c1e4899b176e13741fd808d03d2075c3e987f110122e0c38d405f807a22e402582330ac6168402087a5131e23dc05182311126252c26d850709e6258c4cd8a0507a60fec04687d30fe2207c209809f17062d7c2c2805f03ae1c6a046c3fb0ac6028c0f7408583ca0b7a025c041007a23dc46c804b12260e6c065404b807a22e402088f7014608c44c787a511b2078402585cd0ac616844db800b02261e643cf89cd10561ce44ef87c703c61e142c283cd07a6258c23682f3010a00f445c81170d96010447b80a3046226dc4b1846d0c2e002c4be8893015619f454783f9065e18c438986370ca20ac40468248815700f44db804111ee028c45c82311376002c0e2897d11260e3415b82e304920904101820b06860e44046c3bb034a10bc0e74085808200f447b80a3117208c44c789b708da002c20384210092036a034c6e9059d012e2e6856312fa224c4a584db0a0e13cc4b1899b07f60f4c23c8a930b0a0b1c0ca881f104e14f429f882b0fb600942d38411013e082c3198434807b01040348085015600f41b785ef0dbd00f6055803d008201a4046804b014608c43518085020a22144da80b18a6602c2082c0850da226c2081cb1f0b7a2e5406cc609164d02360208069007a02ac02580a304621a8c04285a101b214cc4fb80e3080a023405880f591ae03ae051891112c226641cd820d054a173c1fd87a70f562724407824715d1038e2998b5b0d0a1b4a06cc04100d200f4055804b01461a8c042895511b627dc48a839b0592083415287a70f5626e44e4880f1466062c34281d905ea0bdc061865b096a0f9c5568964818f12bc2c6869481830fb4257404b809608c4351808511f214cc47a80b194661a045b840ab807a010403480850156028c11880b1135e0304469836f01790306058804100d226bc04280c1135222244d540c1808201a401e80ab0162028c11889af13ee2434164842b054e021415289ab0f4e27243db80c1125a1ba41bf82a50f4e272416481d913da05a417a40c18de2273c31081d915da0bd406185ac81630104034803d0156028c118808501620dbc05e80a3046214044dc40bd8a66059c05e85e081630104034803d0156021406089f70162236c46a888911ad02c6531808503c21a6c05182310d46031c49688fb0dd20b2c3b78799139a27a43da87c706fe038c44289b5121e14cc0ea81f50162060c06c87e50476) (ReplayFast.packedGroup 6 0xb8c02a8b1d0b62101206ec69b146d0096378839b0d3e04843878017004a255c480895b12c21b1427d8533139e1b5c16286490906020c2ab80870a9503564c481e101a9009638780d9004a005c1d983b5018a1bc457880d501d2017406e84e101f3033c06f40e991a2235c27d8533139e0b1431486210f39037e55582f481bb01744ca869b153a074206ac8cd06f603544c24025802e0e6c46e88bd11e2239c43588ed11d623bc47a86c505c6009402f88f281b30e6c34f80f30716049a06ac05d17b103161c88121068a0d5404f86c501e60b8c44588ef0b52001c1888c4b0dc213640628c3c81270fec4d9400b801626ea037c6f310ad010e3588a210ec900fe4db823300120d141aa809b11ee1ad45ab82db13660c8411285df007e046415f875104c900fe1ae8233064208942ef811900861d4460e4025873a0e7c1c883fb09c201742e88359004a1d6c3bf87d3082610541e8803f057a069c5a7403f8e7a1fac22a402587220fec2b18201105600942d382030e2e024c1a1400b934e02d44c884fb0f9a002c06a80b513220024201899d007e01bc4da403f8bde13ec35086c10ade017c01f8adb163e16f412680d880df1a8405a899109f617bc22e891502022594270839b185a1c841fd806f0f3218e447c82c903ea1eb440284c50cba0bea06ac0b5132213ec005800901aa1f3448a88db12ca100c4ce8351136a1b042ea856f00be040a06ac0b5132213ec00586a10d8a28cc4dc40b5802e26e408e8a6c808f1b14240804705c61a842028b9f14462ef43e580b50a321bd449484b30d2a15cc1e240418082256a056c95b1326242c1a889a0815712044128857047d01be08089e9040201ba04fc34f0469025e00b86b9122101e6475883b002d002e4d3809711b601e44d7800b001213ec34d809f122a0e6c1aa80cf04b6040443e409f8d8a0d94370409780f226bc4b2800b134e13ec43e800900ba078434d8bd8811b158c06a4079801601e427587cc80f323e4005807911b60dac4d384fb159626e203cc0090016023448a89a712ca26741a88079136902364d388f906c21b14370800a80f3017c4dc406f97d22aba032c4b316d1017e35184fb1109015635184eb09022ef43e584310a322ea2020c4e11325002e4dc800b0d6e062a01ec6a5007a168c19b84f1110900f63528361138a2acc521400b802e2642004c041007a23dc45c80a30462002400589b700be0134299805480b714ac298404d91ee07944d6400b807a22e402088f7014608c400484fd112a017c3548533140e016c005804d00ca01bc41a89b700ea29240d481410109002e01e805b00be010447b80a3117208c4004853309fa1aa4503800a80b700f445c8009008223dc051823100be14cc27e805b11b201e448982c9137e0e6c4db80751492030c0cd82b70f1501565b886f100a902162fb85e51381002e005883503da20344db407980be016c01e88b90012010447b80a3046214cc27e86a9140e019441a8895136e01d40e28a4903fe050409a822706720e9c1c6406581d20fa202ac6a900a9016e01e88b90012010447b80a30462017c354805b007a22e4004804111ee028c118805f0a660134378806196e226da005c3ef0015013601e8041001223dc05188b90462017c354804d00b726dc02ac38d0389013602f803d0012010447b80a3117208c427e86f1136e012e29982c5139e120c609400b81d212c2004c041007a23dc05188b9046226dc00489bb0016073440681d911b1002e01e89bb0012263c4db804111ee028c45c82310c4a0d04353800b0f4a22544be889302261e643d0885b01021fe402584090a0e17a423685950caa19341e682a30c6207fc508855d0a4614ec06e849b092a19ac23c871909ca0ed41cf839d101605f403b872e809700f44dd8009136e010447b80a3117208c43128341009617ac40687d715c6246c1f9843308d6195432688750496013402d8ada809700f402088f71172028c118898f001626dc4dd81130f3227a4004862506821a9c46c804b00aa244c15289b30ba6093c550844d08d61a043268b95009a016e279840280ab012c01e8963008223dc45c80a30462263c3d2800b136e26ec089879910b608043da80090c4a1a9c2be897d12960c7402a86710cd2018429186ff0d161bb437786f100b615ac496899b08760dfc1be84dd0a2618140dc87e30eae15b40ca83fb0a7e2bac0ad810680c319bc33489630f3e1ce43d087f90f32216c353898f014601844cd805b0d1611344d98405172e208c29d80dd0e32126c24b85a5081a0912030c66f0f421fe43cc820112fa224c26e850b09260f341e783d5180226cc0ca853d0ad10156025803d008223dc45c80a30462263c3d2800b136e26ec089879910b6002431286a700aa148c37f868b0dc61bc402d892d133611e40344055809600f44b1804111ee22e40518231131e002c4db89bb02261e6442d80090d4e01544cd84f300c22a3c02d84050dc61132030c03d12c6010447b80a3131e1e9400589b71376044c3cf87390f421fe400486a708ee1a2c2268b9701ba0adc24d8497081a092202dc4f3022e1b2c3128a8f09a6101429d85d3049e1c642358b8480ab00f402088f70146263c3d2800b02261e843fc847909ba037424b404b807a258c02088f70146263c3d2800b136e26ec089879f0e72)))) (q (q (ReplayFast.packedGroup 6 0x235c35a86b911aa271445f40118d3e13c400e88bd0146005c00888cc803b13c436183110d3e00141b088cd117e1ae400b400f801a002c0048121001e0074010806909d6286c4448371080a0152034c021003a00f202fc8eb0146034a01ec987002e028c4774021803a002c007800d0012048401084eb143622241b080aa804300740078987002e1ad435c89a1138a242a00ec00b001e0034012869f001213c437d88890b920074045801700420046008805e804300241ac802500160dec010805d007a24b4374898911d621fc4b3898b03c203e4165856304f201a43cc879f0f6a1ce44ef804f06fe09142c28603016614540d98a3e8117028c35a8bda807b01741ac869f007a028c00b808b131100f647881bb11d5008647289570146005a00ec00b001a1bec2e4800f09e2222436183110d3e0024090803d000a0d8400b895701e2262c483805d125a0adc336400f93460034005869f001213c400e8021001e017e2408bab0a6612bc2278b54804313c436183110d3e0d8404b898d000b12045148bab0a6612bc185844f00090076090801d0206003e22388f4801b002c004800d00be24b400788cf0d6e005c466802111a2018e34f80628043235c007c403004220ec00b800f01a6268c05685e70d822224600887b094a0fb43778b70815b18942f3869f015a1b145f880b10dfe06d425287de81631a2437686ef0312270a007c0210d3e003c00d869f09f614cc03f89cf0c461b442be88f513622bb407584830d8a12bc2c786d680ff1a2c37686ef01810086010807f0bce27c4046c99312160adc3c8407f9346008634f8021001f003c031c4fb0161008600d806312c20d64010405f80be233c46886b7002e2334378853316e2235a02fc05f018e02344ad808d00820d6402e81a300fe23ba046c6f10a662dc44b0835900ba23d44cc84e1034601fe06781d901bd017e378838b179a268c1ac869f00de04dc38184510e0214b43118848801b0094005869f0012003449686e90192222c41d801700fe231c472895d12ae07844ad896109f614cc02f895f0fea023203fc0c91076005c06d807f119a234427d853301d21bb4377810d0f8101fe064805d00fe0104477899f03c20372069c0fd11d501fe06d80c91116068c34f86e91076005c06984fb0a66017c07a84e100ba043c16580471352173c1fd807f018629e4099865b0cba1d6c100882b0322130203fc53309f61a7c52382670b5a01fc4e786210ccd011e02e8046821f011c478410d88d621cc55440d380ba23ac4c4898512ce24dc16581e10ba203e427087990f421e7c3da87630e720df41248245052a0af41dc81b301a62e8409840f983c22d8a07ac99511da265c0f085d10119036e46b80c91116017444088f5135628bc34d876f0f3e1ce406d40c9819203d4463895912b60adc0318791120103d607a88d106b201740d18047133d03d6064806309f614cc04f802101ea03a434086ed0dde099c37087c106160c5207ac05d034603d407c82b713d503e6023890c81eb011c4ca402191ae2664488805d09c204040d18acf0041032606a80c901e7208406cc017130d035650e801712ad032600d803d002e23344c480c586b20174045c1a3008f0adc15a81d08037136400b898c801b011c006801112b6011c00680110346010444588d111de267c02e81e101f10046378869f024213ec29989cf0b02121424180c50c52188421c808b0022006c42340c591ae23d44d5869b0346033c399400d808e1bc434f838b001a1c04381862103690036378838b008e1a7c22887010e0614bc006406f8d3e2f3a023c0471076005c46688eb01aa255a023c121008e0cdc00b89870d3e0484078898c808f0b741c586c506c22c840fe81be804b002c004812107220e541cd892d018a009403785ef0192036436181090df612040238be5080a15bc1748a13163a0bac1e340d99076005c06c80f301ea242a082c7a305e903d6378853316e22442079c83b002e03cc2f786f10d3e0484362836505c629dc558845d067a068c26d80f7023e033c09683890eba09ec4e481d3039a0bd206ccbd7120d01be004800b072a24b4012812100de1b0c06c80c709d6011c1b8831117c602ae2028be4808f120427586c30de20b8c58e856f080a011c29980aa818f1bc434f810501461ad4479844d11e901be004800b072a24b41cd806f12160024090800b072a24b406c806f06e20e6c012883b020a031c27d8be10da203d4487406f804a036441d81050de21a7c09086c505c604344d185e7146618945b885370a5e129424f85990b2a01bc0e18982821b1a7c27d8533139e1b5c31586230b161d9c507808a818f1bc446e86c505c623bc34f84fb0a66273c36b8b3d0906031a082c01711d603f4007898c804b1bc41cd80250192041408484eb090216040018365121504263618109014603f400b831106ca241a084c8dd06ca2c4c47a410587360094064883b002e1bc434f81070212041448541098d3e13ec2c080bd0d0a0d9436b85f51221041e48389e7131903ce07988ea820b279c4d140f391ba1b141b286e111dd03261b580f301910096090802501b2041447280a3002e040c4ab41058242009406c80c50e1e0ecc081801711d6262446681e10ba201741248781019e272417a41038de213ac24085810d861a7c50d86d706e2) (q (ReplayFast.packedGroup 6 0x1c4b18121135a003c02388d9000214cc24084e714522eac2578ba5000a0c3c219846b089e28ac0418089058209b416986508003000c00489630016063c1c5892d034626b4007804711b226dc374800712fa224c4a58121131e2c1c27183d301a2000415982bb003a006c29184950fe21fec3da872b13c60b5c56f401d8d561acc35a86b91366244c112835d022211fa000c0d107a6138c0d180470dd20eec3e187c50f8e1ed44eb875f093202a4099867300a60dfc070837d02b20004139810a803726b44c783d3160e0e2c49686e9031e1aac158801b0dfe185c6098621090e150c2908157003a244c168837f0f721ef40118a41010212640bb866f050e161a00ec6ab05b60d74365847f0d2a0444112821d0af5006e1c5892d0dd2063c34686ed0dde1bdc2b5846b0caa19442e485df0c6226cc321808901220ab40d680830ab614ec265871901721e341688912802b002c1c586ab000e000c44a8009068a0d3c1ac891311b200fc16d86cb05c2263c23f827f0a66139c03f400f80160e2c35580070976000c44a800902420d141a783591226236401f86cb131e2c6c23f853309ce0c3c032821d053e077c0188689009617ea003c0030016001c35389a5001a0054007838c802b000c4d28015001e24b41ca800b000e1a9c00189630012266c27081a3136e189400988d900ba0adc1dd87c70ebe2d74099898f018614cc4e7868b0dda250a00ac00b000e1a9c0018b5700120d141a7835906aa026c48988d911ee263c0f982db062e03b407288350ae62f0c4db400f80062694001800f11ee2d5c00a800b0de2001c35389630012266c27081a3019e006c4db862516e2273c291898f0f4a113423c88830e6626cc56688d907f619c450280e68037000c00788f70012002c06786f1000e1a9c4b1899b09c22d5c38a89b70c4a2dc44e78523131e1e9422680930245003e001800b000e1a9c00740158006002c004834f06b20d5404d891311b223dc4c7838b0049001e00189a5000626b400388f70012266c4b1800b002a24b400d898f0d52003400380150719006e23c894d17dd005600189ad1336001c47b8015131e002c378869b00120d54001896309c207940d180cf146e0bd43d0879f0ec6277c096810112260b8c4db89cf0c2e304c17f8483008a2c742b0840f0b0d005600483550006258c23c82091195001e00189a50016001c00189630012266c270897d1126252c090801b125a0e54374801d004e068c00a8913069e0b4408089eb155e0acc15d87a90f5a1ee43b1804f06fe04c4096827302b202bc5dc40158a661aac44a82db06ba00542a48317096e07c41fa862915b211ac05d833b0326179430583ac802b0d7416d86ab038a03b4072830f106a005410e86830d02072c03989cf0c1a192c13e872504c5009e00189b6804b0b6c1ae8042803b002c0038003135a258c004899b09c22d5c4c7809b01a2071c02b80f70202275c48982db064226cc502856307f6039a00dc00b0d56000c007c38b001b07144db4007800626940018963001223644d68007125a0e540624007800626b44b188d9001201744cd84e1000e23dc01380dc800f002c378800316ae001c29986a91759001e00188d9135a258c449894b00160024090898f160e057c48e89b711ee1aac07881f91259000e005800902421a7c006800f000e13ac00d800306ca2f940348404803713ac34f8ab306ca0262003c007001a0094005869f00120074020801a803b003401d8007001e0094005800917ae018c00e403b800e0034012800b001200ec020869f0037268c4f388ef1326006c485403b800e003c006802500161a7c00484fb017a0d141b28069007624b401e85f50dae1a143408580807713ec34f86f1007616042fa86850dad01a636085e30dad00f63748999135623d448889b102021a6c164856304b60bbc0618477146100ee27d80bd06ca00764888961133223d4270801b82020072003c00f001a002c1b5801900060034254800900160034007801900820dac012869f0242006c5ea800713ce27ec2888681007624b44ad83371326267c48589a105a204042b185cb07f62abc3d587ad101e20142d38711098d00ee1c58bb5094e1c0a00dc00b001a003c4d1801986d600ec27d80bc801f0034005800f0032042435c801701a61bec2fa898c8033003c006800b080620ec00b80d30032006c48d87d70c4a20345898037068209341f98adb031100760d180cf0409006641d801711d600244c2869f06f6033c083801182021baa007c00d0952003400780110d8627ec4c38017012e1ad426689b08023003400481210a1a2f5400d400f801a0dac012800b0d3e0024559883301aa290c00b89851312262c27085630b960fec007892d020e0d3c1688101155e1eac3d6880f100a169c388808e801f1bc41c582dd05aa2ed438184510e02206c29680b7003218341c3400d801600340078011003a233401e88d0803b005c00e80a311790046007800d0d86002c34f801109d628cc4d1803d89d61a7c37d8533125201fc3324011801e0034005801100d20d5c01e4069934613c402ac98d0043022c00b40118012003c00686c30016004401085e70c4a2f345a989f106122c9c2d180d880430024005800d001e268c008c35906ae04dc4c6400f801a00240058025001e0044468401d802e) (ReplayFast.packedGroup 6 0xeec00ec2b1056e19542fb88d880371ad45ab8005136500664eb876b01a225f44a5853b0aae148c29a852d15f606740bc817d0ad6057403d85ff0859003e001898f000e002400788f7009a1ff40048001000600344c789b700220e441ca892d001e23dc05180cd01ae11b402682e30e2a1c4c1d981a3000e2c1c4d6889512fa224c4a5840902421e843cf87630e72277c00d84df1336001400c89b301ee046c2b181450252236402485f70bca10a432a83cd0c2e161a00dc7a10ff21d8c3cc8201009a263c47b80d701462c1c0908a370152012407b801913360c944a883cd07f2108200cc6cb000a0cf41a1837504ae088412981148023000c4c78007160e26b400084db134a13bc4cd8b570022005447b804d002f11e400487fd0f421fe43a083dd01ae27343e38763000625f40008409034628dc05483bb01fe027439982b30ea5005600189b7000211b4003800d00121aac16d8925038a0e2c49681a3002a23641ae85f70069005600480d1034611e4001897d1126252c0008409056e0eec3e187c50f8e275c14b875f0932110c28b80a9168a014407d8ba1077a0a8413886190c6a1d32008c003131e00044d284ef133611e45ab89b708da136c003800902420e441da83b30e2a003c47b804d01ae1ff406f84ab0f321e843cf804901ee08043fc873912a21d041fc83cd084617242fb88d906ea25b2007c395125a000c4d289b7001a002409086ab055603c2006c0031375002e27c868f0ae2016c42a4007800600241ac803f11b100162008b8d0bba066420f8427106a0f940174003800200142fc8003000e1a8c0d74007800a000c361800109ea2b242fc800700421bec02f40078006006400040038002000c12f80068007000400180070016006c351800d0d0215340da8702801b000427f86a3001a0012005c9a70002001c27f8407000a17e400585d7001e292c12e86de801f13fc351800d8bf21b5a005c007000213fc20380050bf226e42368ac110ee107c13083e10caa194c304862e800f0034079869f00160cdc00b89070012261408080010242001452c85f9000614140b3836b0dae001c340821b0e06114438087a70a5a21244e480cf0c460dec4ee400b800200143628365164a17e4588800c800b0004007800b0022000400e84ff00120484002801506e2147c00589a2802b002c000801d0d8a24bc4d140058002007427f800b001e23440028889134500160048121000200742038015000613fc002809f0016003c4d18761133e2684485821f125d005627f85ed00290016362836116420b6c0df8b23166e001404a401d80160004007801101e6002e007869f0006000400481210a0a058400d800b061a015200dc5050d3e14cc037868b0dda1bbc25984af07c225fa007c001001e006627a87cc801f003c4d3401587ce109420f80a500e200b40158b9a801f00040048121001a1a8c0b089b8800b0d8436282db166e02441548b35142d000e001800f00020014008c69f0e8a06ba002c00f000600040048121002a296400d8019002223bc00289931216267c1cd8101003a21740fa400589fe17e434f8004803b1a6c0f28aba8033000c00d8337002e000400a898709fe2f544d14015801e1a7c00080090242005427f80190bda1b5c36f86c51232292a00cc001002a13fc001801b003a23bc00188d1133e242c00c839b01961b044d0401d801e000c004838b125a0234468401b8002005427f86c50033003c34f86d700061d140004015800603ca008c83b01fa01e2007c003134d00364c88a6d002d001612f83e70dbe1b5c203842504ba292a001c0010012048400180a3002e003434f80050bda038c55f898d08da05843128175101900160008505001a1a7c4a480030146005c00285f900d61bec36b84070d0a00542998a31018600040048121001e26ac48889990d360042007c46d001d0056282869f129217e437d840702562632002c0010a0a003434f89490006028c00b800906aa0bb4090816113fa28bc46b898d135626c4299856305e21a2c4e786170f0a20a406781048007000428280090242000c351800d0a66001447a846d02c205ec007c06d010500160018001001a097c2828009024200645df838b000a24b44d888d71222068c2bc400d871e00240908001000a26e2001c0010a0a00240908007000a000c5df800b812e2632003c00100120484475801711ea1ad435c883b158223cc46e836501dd00163528ac106d60582001c0b51321000600189a50006002c00086a9000a0032000c003000223dc05180fd0016263c4db800912c600140e286a7135a24743d2897d1126252c007400580020e3400189a5000e000c00586f1000a14cc03040078006002c3788005000e26dc4d284e700950016000838d0006001446c800b000223dc05180fd131e26dc3d2896312fa224c4a580090de2003c4d686a70fae1b54406400f8346035c2718355014607941e98a3705ea2ccc02980590f421e7c3ae885f0ff2277c46584950072116c335866f08f6149c2e585870c322cbc3c582b300fa00a438c40058006000447b8009131e258c27187a500ba065a000c003134a002c3558003001a002c35580070006258c004818f034626dc00080150c4a004c46c82b707761f1c3af8b5d131e14cc273807f139d000600189b70012002c0d1818f0d56))) (q (q (ReplayFast.packedGroup 5 0x40068005001e26941f386a90a6625ec27c800b10aa12c43498685090a120c60a859d16062b140198375106a06f459b400f8006269400481a3000626b400680050d52225400081210a6613e400389b700ea11b40e280c3139e292404185570022185c609818d0112120c25784b3079a2e8c00788f7009a0e3434d8ab70f3e277c2c385610ac6011458e400f8012048459a800d000a1aa4001889500020c2c187818f0716019405f83ad0486236419c89b306b20adc0ee82030b9a27941dd400789f214cc354868b0ee2167a002c00d000600042048009131e26dc002857d0c4a17a40038913069e0e6c35c815f08da0d0432a864d04460ac415181cd03460eec3e187c513d227243fe88f7002a007c009865f11b208b455789ed09ad001e00189a50006263c00480d10346001c00089b7000a17a400686250d4e225423681c506821954326822307c6165415881cd006e2e8c00788f7071a1ff437887a1139a2dc404087c70a4614b41dd81790ad60e440ab8c4c801f003400286a70002000c4c789b70bd218941a08595079a088c01b81c508da195432682a30562002406881a3000e063c00f801307160c241dd82c30f8a021c05389d7075a0a2c4cd81f709be2a6a002c003131e2c1c0028003136e000448986b902be00341cd8009069e04840d180d1002a23dc1b9804d05922aec3c5800f0f3227a4195820308da0484399801d11b2304c52f852d0105005600481a3000626dc00086b902be11b4006839b069e1aac49281c5071624b4168800f0032204c4cd8011003a0eec3e1885b0e3218c432685f70bba23642bc89b28023304c37e89d8801f136c27782e50202266a002c0090006263c00a88f7000e028c00680cd136e0004236804d0ffa27343e3879f13be1e843b180d7001e004458389ad03460eec00b899b0d9600144d98563004204a407b846d0e66007400d88d9182618a431080670a861762010c5630092006e399801d11b2185c2fb8ae4802f002426f8016802b000c4d28003131e002406881a3001a1aac0078011000e2c1c4db897d1126252c000812108da24940e2838b125a006c00c801509be266c00289b30042148c29a852d0dfa15ac00e85ff07761f0c3e2885b0ed61c640bc817d033a18dc0ae8077170d00560048001000600344c789b7160e001c008800f0d5607141c5892d003211b400d892501a2068c4d6897d024200544cd80051366008429185350a5a1bf42b585ff003a0eec3e187c50f8e216c3b589d70ebe1c640be819d0a2e18dc03b807b165100862ab855f0106150c04480a71826194437f86ed0c85006623681a30a7600642ab87c50dfa) (ReplayFast.packedGroup 2 0x3400286a90002002427c8007019e1bac08086ff136e266c2368010801f000c002800d001e004e29989a4801f000c4d28009000600340d1838b125a002c48980050d522254000812109f2001c37f89b700ea11b452480e501da0c2c2ab8011010606340508835133602144f582b711b1002e00180090242)) (q (ReplayFast.packedGroup 1 0x344d2800700c100260028003001a004c00189a5001a002400286a90002000c00387028013000c002800d0026000c4d28003001e23dc34d800b1226) (ReplayFast.packedGroup 0 0xa000c0068013000a00040018009135a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830397 : (runProg 6 (evenMask 217) (s830397,get4 s830397 0) p830397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h32 h63 h64
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s830397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z916 u86 86),Z1799,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z305 7),Z3922,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u22 Z1079 22),(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,Z1315,Z2264,(R Z3206 u128 128)⟩,⟨⟨(R u7 Z710 7),(R Z4128 u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1475,Z2563,Z3509⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,Z948,Z1866,Z2781⟩,⟨⟨(R u71 Z365 71),Z3944,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2147,(R u121 Z2974 121)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,Z1349,Z2325,Z3320⟩,⟨⟨(R u32 Z764 32),(R Z4148 u48 48),(R u32 Z764 32),(R u32 Z764 32)⟩,Z1564,Z2594,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z992,(R u37 Z1909 37),(R Z2856 u127 127)⟩,⟨⟨Z436,Z3983,Z436,Z436⟩,Z1227,Z2191,(R u121 Z3027 121)⟩,⟨⟨Z584,(R Z4090 u48 48),Z584,Z584⟩,Z1392,(R Z2404 u48 48),Z3341⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1677 1) 37),Z2643,Z3613⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,Z1013,(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,(R u121 Z1271 121),Z2232,(R Z3104 u128 128)⟩,⟨⟨Z638,(R Z4110 u56 56),Z638,Z638⟩,Z1424,Z2488,Z3436⟩,⟨Z879,Z1749,Z2681,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3727,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,Z1818,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),(R Z3926 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u22 Z1092 22),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,Z1325,Z2268,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R u71 Z736 71),Z4134,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1499,Z2567,Z3515⟩⟩,⟨⟨⟨Z61,Z3783,Z61,Z61⟩,Z958,Z1870,Z2793⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,(R u71 Z1172 71),Z2158,(R u121 Z2978 121)⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,Z1362,(R (R Z2350 u48 48) u62 62),Z3324⟩,⟨⟨Z791,Z4153,Z791,Z791⟩,(R (R Z1601 u96 96) u127 127),Z2616,Z3575⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,Z996,(R u101 Z1933 101),Z2897⟩,⟨⟨(R u14 Z447 14),Z3988,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u57 Z1239 57),Z2200,(R u121 Z3040 121)⟩,⟨⟨Z589,(R Z4096 u56 56),Z589,Z589⟩,Z1396,(R Z2432 u127 127),Z3382⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1703 65) 101),Z2647,Z3619⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,Z1020,Z2048,(R u57 Z2923 57)⟩,⟨⟨Z481,Z4024,Z481,Z481⟩,(R u121 Z1279 121),Z2251,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u14 Z653 14),Z4115,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1434,(R u57 Z2499 57),Z3446⟩,⟨Z884,Z1753,Z2685,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,Z1839,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z330 71),(R Z3932 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u22 Z1102 22) u30 30),Z2126,(R u121 Z2943 121)⟩,⟨⟨Z523,(R Z4046 u56 56),Z523,Z523⟩,Z1335,(R u37 Z2278 37),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u71 Z745 71),(R Z4138 u62 62),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1553,Z2580,Z3530⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u101 Z1891 101),Z2806⟩,⟨⟨(R u1 Z398 1),(R Z3953 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2165,(R u121 Z2982 121)⟩,⟨⟨Z571,Z4079,Z571,Z571⟩,Z1366,Z2366,Z3330⟩,⟨⟨Z811,(R Z4158 u56 56),Z811,Z811⟩,(R u64 (R u32 Z1613 32) 64),Z2623,Z3581⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,Z1000,(R u101 Z1939 101),(R Z2909 u128 128)⟩,⟨⟨(R u14 Z453 14),(R Z3992 u48 48),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1248 57),Z2218,Z3088⟩,⟨⟨Z596,(R Z4100 u62 62),Z596,Z596⟩,Z1402,Z2472,Z3388⟩,⟨Z868,Z1724,Z2663,Z3645⟩⟩,⟨⟨⟨Z188,Z3906,Z188,Z188⟩,(R u22 Z1025 22),Z2056,(R u57 Z2927 57)⟩,⟨⟨(R Z488 u78 78),Z4028,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1291,Z2255,(R u121 Z3138 121)⟩,⟨⟨(R u14 Z665 14),(R Z4119 u48 48),(R u14 Z665 14),(R u14 Z665 14)⟩,(R Z1441 u96 96),(R u121 Z2519 121),Z3458⟩,⟨Z904,Z1759,Z2689,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,Z1847,(R u22 Z2760 22)⟩,⟨⟨Z334,(R Z3936 u62 62),Z334,Z334⟩,(R u7 Z1148 7),Z2141,(R u57 Z2954 57)⟩,⟨⟨Z535,Z4052,Z535,Z535⟩,Z1339,(R u101 Z2304 101),(R u63 Z3237 63)⟩,⟨⟨Z754,(R Z4143 u56 56),Z754,Z754⟩,(R u32 Z1559 32),Z2590,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z421 65),(R Z3957 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u22 Z1194 22),Z2169,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z575,Z4086,Z575,Z575⟩,Z1388,(R Z2377 u78 78),Z3335⟩,⟨⟨(R u1 Z830 1),(R (R Z4163 u56 56) u62 62),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u64 (R u32 Z1626 32) 64),Z2636,Z3593⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,Z1007,(R u37 (R u7 Z1973 7) 37),(R u57 Z2915 57)⟩,⟨⟨(R u14 Z457 14),(R Z3996 u60 60),(R u14 Z457 14),(R u14 Z457 14)⟩,(R u57 Z1254 57),Z2222,(R Z3100 u128 128)⟩,⟨⟨(R u14 Z602 14),Z4106,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u32 Z1411 32),(R Z2484 u128 128),Z3427⟩,⟨(R u22 Z875 22),Z1729,Z2677,Z3656⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3915,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,Z1062,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨Z496,(R Z4032 u62 62),Z496,Z496⟩,(R Z1311 u30 30),Z2260,Z3194⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4124 u56 56),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1461,(R u121 Z2532 121),Z3503⟩,⟨(R Z911 u86 86),Z1765,Z2693,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,Z917,Z1813,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z306 7),Z3923,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u22 Z1080 22),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z509,Z4039,Z509,Z509⟩,Z1317,Z2265,(R Z3207 u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4129 u62 62),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1495,Z2564,Z3510⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,Z950,Z1867,Z2784⟩,⟨⟨(R u71 Z366 71),Z3946,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2150,(R u121 Z2975 121)⟩,⟨⟨Z548,Z4057,Z548,Z548⟩,Z1355,Z2329,Z3321⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z4149 u48 48) u56 56),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,Z1565,Z2601,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z993,(R u37 Z1910 37),(R Z2858 u127 127)⟩,⟨⟨Z440,Z3985,Z440,Z440⟩,(R (R Z1229 u86 86) u96 96),Z2193,(R u121 Z3028 121)⟩,⟨⟨Z585,Z4092,Z585,Z585⟩,Z1393,Z2409,Z3351⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1678 1) 37),Z2644,Z3614⟩⟩,⟨⟨⟨Z164,Z3895,Z164,Z164⟩,Z1017,(R u101 (R u71 Z2000 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z470,Z4021,Z470,Z470⟩,(R u121 Z1274 121),Z2238,Z3105⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4111 u60 60),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1428,(R u57 Z2490 57),Z3437⟩,⟨Z880,Z1750,Z2682,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,Z1822,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z322 71),Z3928,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u22 Z1095 22),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z519,(R Z4043 u48 48),Z519,Z519⟩,Z1326,Z2269,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1533,Z2568,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u37 Z1885 37),Z2796⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,(R u71 Z1174 71),Z2161,(R u121 Z2979 121)⟩,⟨⟨Z568,(R Z4061 u56 56),Z568,Z568⟩,Z1363,Z2356,Z3326⟩,⟨⟨Z802,(R Z4154 u56 56),Z802,Z802⟩,(R (R Z1602 u96 96) u127 127),Z2618,Z3577⟩⟩,⟨⟨⟨Z152,Z3839,Z152,Z152⟩,Z997,(R u101 Z1934 101),Z2898⟩,⟨⟨Z450,Z3989,Z450,Z450⟩,(R u57 Z1242 57),Z2203,(R u121 Z3041 121)⟩,⟨⟨Z593,(R Z4097 u60 60),Z593,Z593⟩,Z1397,(R Z2434 u127 127),Z3384⟩,⟨Z859,(R u101 (R u65 Z1704 65) 101),Z2650,Z3620⟩⟩,⟨⟨⟨Z185,Z3903,Z185,Z185⟩,Z1021,Z2051,(R u57 Z2924 57)⟩,⟨⟨Z482,Z4025,Z482,Z482⟩,(R u121 Z1280 121),Z2252,(R u57 Z3124 57)⟩,⟨⟨(R u14 Z654 14),Z4116,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1435,(R u57 Z2503 57),Z3452⟩,⟨Z892,Z1754,Z2686,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1842,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z331 71),(R Z3933 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,Z2138,(R u121 Z2944 121)⟩,⟨⟨Z525,(R Z4047 u60 60),Z525,Z525⟩,Z1336,(R u37 Z2285 37),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u71 Z748 71),(R Z4140 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u32 Z1554 32),Z2583,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u101 Z1892 101),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z405 1),Z3954,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u32 (R u22 Z1184 22) 32),Z2166,Z2999⟩,⟨⟨Z572,Z4080,Z572,Z572⟩,Z1367,Z2367,Z3331⟩,⟨⟨(R u1 Z823 1),(R Z4159 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u64 (R u32 Z1615 32) 64),Z2624,Z3585⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z1001,(R u101 Z1940 101),(R Z2910 u128 128)⟩,⟨⟨Z454,Z3993,Z454,Z454⟩,(R u57 Z1250 57),Z2219,Z3093⟩,⟨⟨Z597,Z4103,Z597,Z597⟩,(R u32 Z1405 32),Z2476,Z3390⟩,⟨(R u22 Z869 22),Z1726,Z2674,Z3652⟩⟩,⟨⟨⟨Z189,Z3907,Z189,Z189⟩,(R u22 Z1028 22),Z2057,(R u57 Z2928 57)⟩,⟨⟨Z490,Z4029,Z490,Z490⟩,Z1302,Z2256,(R u121 Z3149 121)⟩,⟨⟨(R u14 Z667 14),Z4121,(R u14 Z667 14),(R u14 Z667 14)⟩,(R Z1443 u96 96),(R u121 Z2523 121),Z3477⟩,⟨Z905,Z1760,Z2690,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,Z944,Z1853,(R u22 Z2772 22)⟩,⟨⟨(R u7 Z339 7),Z3940,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1151,Z2142,(R u57 Z2955 57)⟩,⟨⟨Z538,Z4053,Z538,Z538⟩,Z1340,(R u101 Z2310 101),Z3317⟩,⟨⟨Z758,(R Z4144 u60 60),Z758,Z758⟩,(R u63 (R u32 Z1560 32) 63),Z2591,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z977,Z1905,Z2833⟩,⟨⟨(R u65 Z422 65),(R Z3958 u62 62),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 (R u22 Z1196 22) 32),Z2170,(R u57 Z3013 57)⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,Z1389,Z2382,Z3337⟩,⟨⟨Z833,(R (R Z4165 u60 60) u62 62),Z833,Z833⟩,(R u32 (R Z1627 u30 30) 32),Z2638,Z3594⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,Z1008,(R u37 (R u7 Z1974 7) 37),(R u57 Z2916 57)⟩,⟨⟨(R u14 Z458 14),(R Z3997 u62 62),(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1265 121),Z2223,(R Z3101 u128 128)⟩,⟨⟨(R u14 Z605 14),(R Z4107 u48 48),(R u14 Z605 14),(R u14 Z605 14)⟩,(R Z1418 u60 60),(R Z2485 u128 128),Z3432⟩,⟨(R u22 Z876 22),Z1730,Z2678,Z3658⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z3916,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R (R Z1072 u69 69) u86 86),(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,Z1312,Z2261,Z3202⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4125 u56 56),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,Z1467,Z2537,Z3505⟩,⟨(R Z912 u86 86),Z1773,Z2694,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,Z919,Z1814,(R u37 Z2719 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3924,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u22 Z1083 22),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1319,Z2266,(R Z3208 u128 128)⟩,⟨⟨(R u7 Z722 7),Z4132,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1496,Z2565,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,Z952,Z1868,Z2790⟩,⟨⟨(R u71 Z367 71),Z3947,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2154,(R u121 Z2976 121)⟩,⟨⟨Z549,(R Z4058 u48 48),Z549,Z549⟩,Z1358,(R u14 Z2336 14),Z3322⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z4150 u48 48) u60 60),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,(R u63 Z1566 63),Z2607,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z994,(R u37 Z1913 37),Z2888⟩,⟨⟨Z444,Z3986,Z444,Z444⟩,(R (R Z1232 u86 86) u96 96),Z2194,(R u121 Z3029 121)⟩,⟨⟨Z586,Z4093,Z586,Z586⟩,Z1394,Z2415,Z3352⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),Z2645,Z3615⟩⟩,⟨⟨⟨Z181,Z3896,Z181,Z181⟩,Z1018,Z2011,(R u57 Z2921 57)⟩,⟨⟨Z476,Z4022,Z476,Z476⟩,(R u121 Z1276 121),(R (R Z2248 u48 48) u60 60),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4112 u62 62),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1429,(R u57 Z2493 57),Z3439⟩,⟨(R u22 Z882 22),Z1751,Z2683,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,Z1833,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z3929,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R u22 Z1097 22) u30 30),Z2112,(R u121 Z2941 121)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,Z1328,Z2271,(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨(R u71 Z740 71),(R Z4136 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),Z2570,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,(R u37 (R Z1888 u5 5) 37),(R Z2802 u86 86)⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),Z2163,(R u121 Z2980 121)⟩,⟨⟨Z569,(R Z4062 u60 60),Z569,Z569⟩,Z1364,Z2358,Z3327⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4155 u60 60),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R (R Z1603 u96 96) u127 127),Z2619,Z3578⟩⟩,⟨⟨⟨Z153,Z3840,Z153,Z153⟩,Z998,(R u101 Z1936 101),(R Z2906 u128 128)⟩,⟨⟨(R u14 Z451 14),Z3990,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1244 57),Z2205,Z3086⟩,⟨⟨Z594,(R Z4098 u60 60),Z594,Z594⟩,(R u32 Z1399 32),Z2463,Z3385⟩,⟨Z864,Z1712,Z2651,Z3632⟩⟩,⟨⟨⟨Z186,Z3904,Z186,Z186⟩,Z1022,Z2054,(R u57 Z2925 57)⟩,⟨⟨Z486,Z4026,Z486,Z486⟩,Z1288,Z2253,(R u121 Z3136 121)⟩,⟨⟨(R u14 Z656 14),Z4117,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1436,Z2511,Z3454⟩,⟨Z894,Z1755,Z2687,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,Z1843,Z2748⟩,⟨⟨(R u71 Z332 71),(R Z3934 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1132 7),Z2139,(R u121 Z2945 121)⟩,⟨⟨Z526,(R Z4048 u62 62),Z526,Z526⟩,Z1337,(R u37 Z2294 37),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u71 Z749 71),Z4141,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u63 (R u32 Z1557 32) 63),Z2588,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R u101 Z1895 101),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z415 65),Z3955,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1187 32),Z2167,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z573,Z4084,Z573,Z573⟩,Z1370,Z2369,Z3332⟩,⟨⟨(R u1 Z825 1),(R Z4160 u62 62),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u64 (R u32 Z1616 32) 64),Z2630,Z3589⟩⟩,⟨⟨⟨Z157,Z3866,Z157,Z157⟩,Z1002,(R u37 (R u7 Z1962 7) 37),(R Z2911 u128 128)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,(R u57 Z1251 57),Z2220,Z3098⟩,⟨⟨Z598,Z4104,Z598,Z598⟩,(R u32 Z1406 32),Z2479,Z3424⟩,⟨(R u22 Z871 22),Z1727,Z2675,Z3653⟩⟩,⟨⟨⟨Z190,Z3908,Z190,Z190⟩,(R u22 Z1032 22),Z2059,(R u57 Z2929 57)⟩,⟨⟨(R Z491 u78 78),(R Z4030 u56 56),(R Z491 u78 78),(R Z491 u78 78)⟩,(R Z1309 u30 30),Z2257,(R u121 Z3150 121)⟩,⟨⟨(R u14 Z670 14),Z4122,(R u14 Z670 14),(R u14 Z670 14)⟩,(R Z1446 u96 96),(R u121 Z2525 121),Z3500⟩,⟨Z906,Z1761,Z2691,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3769,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,Z1854,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u7 Z340 7),Z3942,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),Z2143,(R u57 Z2956 57)⟩,⟨⟨Z540,Z4054,Z540,Z540⟩,Z1341,(R u101 Z2311 101),Z3318⟩,⟨⟨(R u14 Z759 14),(R Z4145 u62 62),(R u14 Z759 14),(R u14 Z759 14)⟩,(R u63 (R u32 Z1562 32) 63),Z2592,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,(R u37 Z1907 37),Z2836⟩,⟨⟨(R u65 Z424 65),Z3981,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1199 32),Z2177,(R u57 Z3014 57)⟩,⟨⟨Z581,Z4088,Z581,Z581⟩,Z1390,(R u63 Z2394 63),Z3338⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),Z2641,Z3595⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,Z1010,(R u101 (R u71 Z1988 71) 101),(R u57 Z2917 57)⟩,⟨⟨(R u14 Z459 14),Z4017,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u121 Z1268 121),Z2225,Z3102⟩,⟨⟨(R u14 Z609 14),Z4108,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1422,(R Z2486 u128 128),Z3433⟩,⟨(R u22 Z877 22),Z1732,Z2679,Z3660⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3920,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R (R Z1073 u69 69) u86 86),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨⟨Z499,Z4036,Z499,Z499⟩,(R Z1313 u30 30),Z2262,Z3204⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4126 u60 60),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,(R Z1469 u30 30),Z2541,Z3506⟩,⟨(R Z913 u86 86),Z1787,Z2696,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R u1 Z7 1),(R u1 Z7 1)⟩,Z921,Z1817,Z2722⟩,⟨⟨(R u71 Z320 71),(R Z3925 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u22 Z1088 22),(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z514,Z4041,Z514,Z514⟩,Z1320,Z2267,(R Z3210 u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4133 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1498,Z2566,Z3514⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,Z1869,Z2791⟩,⟨⟨(R u71 Z368 71),Z3948,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2156,(R u121 Z2977 121)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,Z1361,(R u14 Z2347 14),Z3323⟩,⟨⟨(R u32 Z775 32),(R (R Z4151 u48 48) u62 62),(R u32 Z775 32),(R u32 Z775 32)⟩,Z1590,Z2615,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z995,(R u101 Z1932 101),Z2889⟩,⟨⟨(R u14 Z446 14),Z3987,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1235,Z2195,(R u121 Z3039 121)⟩,⟨⟨Z587,(R Z4095 u56 56),Z587,Z587⟩,(R u32 Z1395 32),(R Z2429 u127 127),Z3353⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1698 65) 101),Z2646,Z3616⟩⟩,⟨⟨⟨Z183,Z3899,Z183,Z183⟩,Z1019,(R (R Z2035 u48 48) u56 56),(R u57 Z2922 57)⟩,⟨⟨Z480,Z4023,Z480,Z480⟩,(R u121 Z1277 121),Z2250,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4114,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,Z1430,(R u57 Z2497 57),Z3443⟩,⟨(R u22 Z883 22),Z1752,Z2684,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,Z1834,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z328 71),(R Z3931 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u22 Z1098 22) u30 30),Z2117,(R u121 Z2942 121)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1331,Z2276,(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨(R u71 Z742 71),(R Z4137 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2579,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u101 Z1889 101),(R Z2804 u86 86)⟩,⟨⟨(R u1 Z392 1),Z3952,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1177,Z2164,(R u121 Z2981 121)⟩,⟨⟨Z570,(R Z4063 u62 62),Z570,Z570⟩,Z1365,Z2361,Z3328⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4156 u62 62),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R (R Z1604 u96 96) u127 127),Z2620,Z3579⟩⟩,⟨⟨⟨Z154,Z3841,Z154,Z154⟩,Z999,(R u101 Z1937 101),(R Z2907 u128 128)⟩,⟨⟨(R u14 Z452 14),Z3991,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1245 57),Z2217,Z3087⟩,⟨⟨Z595,(R Z4099 u62 62),Z595,Z595⟩,(R u32 Z1400 32),Z2470,Z3386⟩,⟨Z866,Z1723,Z2657,Z3635⟩⟩,⟨⟨⟨Z187,Z3905,Z187,Z187⟩,Z1023,Z2055,(R u57 Z2926 57)⟩,⟨⟨(R Z487 u78 78),(R Z4027 u48 48),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1290,Z2254,(R u121 Z3137 121)⟩,⟨⟨(R u14 Z663 14),(R Z4118 u48 48),(R u14 Z663 14),(R u14 Z663 14)⟩,Z1440,(R u121 Z2516 121),Z3456⟩,⟨Z899,Z1758,Z2688,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,Z1844,Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3935 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),Z2140,Z2946⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,Z1338,Z2299,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z751 71),Z4142,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u32 Z1558 32),Z2589,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,(R u101 Z1896 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z418 65),(R Z3956 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 (R u22 Z1193 22) 32),Z2168,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,Z1375,Z2372,Z3333⟩,⟨⟨(R u1 Z827 1),(R (R Z4162 u56 56) u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u64 (R u32 Z1624 32) 64),Z2633,Z3591⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,Z1005,(R u37 (R u7 Z1971 7) 37),(R u57 Z2914 57)⟩,⟨⟨Z456,(R Z3995 u56 56),Z456,Z456⟩,(R u57 Z1253 57),Z2221,(R Z3099 u128 128)⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,Z1408,(R Z2482 u128 128),Z3425⟩,⟨Z873,Z1728,Z2676,Z3654⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z3914,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R Z1049 u5 5),Z2064,(R u121 Z2930 121)⟩,⟨⟨Z493,(R Z4031 u60 60),Z493,Z493⟩,(R Z1310 u30 30),Z2259,Z3193⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4123,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1447,(R u121 Z2529 121),Z3501⟩,⟨Z910,Z1763,Z2692,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3775,Z35,Z35⟩,Z947,Z1865,Z2780⟩,⟨⟨(R u7 Z341 7),Z3943,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),Z2144,(R u121 Z2973 121)⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,Z1343,(R u101 Z2316 101),Z3319⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R Z4147 u48 48),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,(R u63 (R u32 Z1563 32) 63),Z2593,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z991,(R u37 Z1908 37),Z2839⟩,⟨⟨(R u65 Z428 65),Z3982,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1215,Z2183,(R u57 Z3015 57)⟩,⟨⟨Z583,(R Z4089 u48 48),Z583,Z583⟩,Z1391,(R u63 Z2401 63),Z3339⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),Z2642,Z3596⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,Z1011,(R u101 (R u71 Z1997 71) 101),(R u57 Z2918 57)⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,(R u121 Z1270 121),Z2227,(R Z3103 u128 128)⟩,⟨⟨(R Z625 u5 5),Z4109,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1423,(R Z2487 u128 128),Z3434⟩,⟨Z878,Z1735,Z2680,Z3661⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3921,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1074 u69 69) u86 86),(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨⟨Z500,Z4037,Z500,Z500⟩,(R Z1314 u30 30),Z2263,(R Z3205 u128 128)⟩,⟨⟨Z705,(R Z4127 u60 60),Z705,Z705⟩,(R Z1470 u30 30),Z2562,Z3508⟩,⟨(R Z915 u86 86),Z1788,Z2700,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p830397 ok830397)
