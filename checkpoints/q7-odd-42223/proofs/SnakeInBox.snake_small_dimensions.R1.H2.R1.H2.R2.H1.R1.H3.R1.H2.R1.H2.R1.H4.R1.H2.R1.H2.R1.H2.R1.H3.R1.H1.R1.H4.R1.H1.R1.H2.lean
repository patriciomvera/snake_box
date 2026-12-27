import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2039369 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 137451705696426) (lf 136904835915945) (lf 17047486560)) (node (lf 29138736029701) (lf 117111747322053) (lf 827477) (lf 29138736029701)) (node (lf 53330676293661) (lf 121510599237829) (lf 141303956250817) (lf 53330676293661)) (node (lf 128104447402121) (lf 123709890928797) (lf 3539313) (lf 128104447402121))) (node (node (lf 11074117765) (lf 16980123837) (lf 62129722712109) (lf 11074117765)) (node (lf 117110136283269) (lf 99135754527527676485877768) (lf 140754200477928) (lf 117110136283269)) (node (lf 8265006124671624773776) (lf 53332287348821) (lf 3195157) (lf 8265006124671624773776)) (node (lf 8707709974640019669132) (lf 106390194929471083827036192) (lf 1695879) (lf 8707709974640019669132))) (node (node (lf 110511187435657) (lf 1564735) (lf 139104396091597) (lf 110511187435657)) (node (lf 118757994471560) (lf 5167947789) (lf 1153060609606910140) (lf 118757994471560)) (node (lf 55528894341157) (lf 136903762043081) (lf 3277119) (lf 55528894341157)) (node (lf 62126769446953) (lf 13134568226422339960868) (lf 17047027752) (lf 62126769446953))) (node (node (lf 10805715085) (lf 96718788228421268288176160) (lf 132507057856721) (lf 10805715085)) (node (lf 8117414157133615939724) (lf 62128917192777) (lf 70926621089857) (lf 8117414157133615939724)) (node (lf 1368103) (lf 14967070931) (lf 3195211) (lf 1368103)) (node (lf 1556646) (lf 66528037642343) (lf 138551351017536) (lf 1556646)))) (node (node (node (lf 1335443) (lf 35738221977645) (lf 136904835899561) (lf 138554572243056)) (node (lf 117108257235091) (lf 125908377247941) (lf 16712130791) (lf 117108257235091)) (node (lf 106113677910173) (lf 990910679573217428) (lf 3195139) (lf 106113677910173)) (node (lf 58827026571307) (lf 139103053717661) (lf 3473785) (lf 58827026571307))) (node (node (lf 73735) (lf 12684992669) (lf 68727060930605) (lf 73735)) (node (lf 47830433718291) (lf 128106595131529) (lf 16980599019) (lf 47830433718291)) (node (lf 11208532131) (lf 53332287332425) (lf 3473689) (lf 11208532131)) (node (lf 11745452199) (lf 8302034753247350751392) (lf 2080903) (lf 11745452199))) (node (node (lf 7379454313395251101828) (lf 12953575583) (lf 139104127590573) (lf 7379454313395251101828)) (node (lf 14698127515) (lf 14832738501) (lf 140203773386943) (lf 14698127515)) (node (lf 99517413499043) (lf 136904298930389) (lf 3440961) (lf 99517413499043)) (node (lf 97318390276241) (lf 130307497435301) (lf 17047060524) (lf 97318390276241))) (node (node (lf 11879587985) (lf 1153027620231151776) (lf 2023635) (lf 11879587985)) (node (lf 6375596059) (lf 14430150867) (lf 141304359002353) (lf 6375596059)) (node (lf 11745419427) (lf 53332555816989) (lf 3440993) (lf 11745419427)) (node (lf 35737953542185) (lf 62129454227529) (lf 2080835) (lf 35737953542185)))) (node (node (node (lf 872488965) (lf 68723839311917) (lf 136904835670185) (lf 872488965)) (node (lf 99516339658901) (lf 56630687899719) (lf 16577781975) (lf 99516339658901)) (node (lf 88521223381137) (lf 1761367) (lf 3482023) (lf 88521223381137)) (node (lf 15772000427) (lf 1826911) (lf 3219847) (lf 15772000427))) (node (node (lf 1630343) (lf 106115557138589) (lf 139104396091627) (lf 1630343)) (node (lf 84628054252200188107210772) (lf 12175328519692063703106) (lf 2056427) (lf 84628054252200188107210772)) (node (lf 1017906985415508131) (lf 66526426865689) (lf 3391773) (lf 1017906985415508131)) (node (lf 16040452263) (lf 15772459235) (lf 125354526933016) (lf 16040452263))) (node (node (lf 112711552966797) (lf 140200686117023) (lf 62129856929839) (lf 112711552966797)) (node (lf 85837127663781805736280084) (lf 14832738445) (lf 2105473) (lf 85837127663781805736280084)) (node (lf 125905692598437) (lf 136903762026649) (lf 3547567) (lf 125905692598437)) (node (lf 33538661720085) (lf 1062975421309026468) (lf 138550545711156) (lf 33538661720085))) (node (node (lf 1543675923) (lf 1630403) (lf 137455464104146) (lf 1543675923)) (node (lf 12819112095) (lf 14430134419) (lf 141304358969537) (lf 12819112095)) (node (lf 1384489) (lf 53332555702301) (lf 3391845) (lf 1384489)) (node (lf 35737953443865) (lf 66528037642313) (lf 16913129596) (lf 35737953443865)))) (node (node (node (lf 9463472261) (lf 68723570745373) (lf 1630363545496281130) (lf 9463472261)) (node (lf 117110136316053) (lf 8486466157489704943750) (lf 13872528070709319761976) (lf 117110136316053)) (node (lf 123705863905425) (lf 1108007568621101266) (lf 3195149) (lf 123705863905425)) (node (lf 90673421238059478307602444) (lf 9371950412022486253726) (lf 10201653272) (lf 90673421238059478307602444))) (node (node (lf 40134926082057) (lf 103915996946589) (lf 139104127639725) (lf 40134926082057)) (node (lf 87971199090824) (lf 1794243) (lf 141304224653533) (lf 87971199090824)) (node (lf 24741763391493) (lf 66526426767385) (lf 3326251) (lf 24741763391493)) (node (lf 62125695688745) (lf 15772442787) (lf 13087604776) (lf 62125695688745))) (node (node (lf 1433745) (lf 1581121) (lf 1974385) (lf 1433745)) (node (lf 103914654638235) (lf 1695943) (lf 70926889525345) (lf 103914654638235)) (node (lf 125906229502117) (lf 9150593986187843240136) (lf 3342661) (lf 125906229502117)) (node (lf 12617949348) (lf 9076843046387410583718) (lf 123158187999296) (lf 12617949348))) (node (node (lf 1220629) (lf 55531042054213) (lf 991285) (lf 1220629)) (node (lf 1318945) (lf 51132995510293) (lf 141304224686305) (lf 1318945)) (node (lf 89464347826477860678582280) (lf 121510733455517) (lf 3441009) (lf 89464347826477860678582280)) (node (lf 12819341483) (lf 136904835916005) (lf 138552693194836) (lf 12819341483))))) (node (node (node (node (lf 1335429) (lf 137451705696410) (lf 136905372803301) (lf 138553766936676)) (node (lf 46732801155093) (lf 125907840344261) (lf 827445) (lf 46732801155093)) (node (lf 53330676293657) (lf 121510599237781) (lf 141303956119745) (lf 53330676293657)) (node (lf 128104447385737) (lf 139103322218653) (lf 3252619) (lf 128104447385737))) (node (node (lf 11074183301) (lf 12685058221) (lf 59930565189677) (lf 11074183301)) (node (lf 6641530511650192507012) (lf 99135754527527676485861384) (lf 140754200477912) (lf 6641530511650192507012)) (node (lf 8265006124671490523280) (lf 53332287348809) (lf 3211543) (lf 8265006124671490523280)) (node (lf 8707709976289488437388) (lf 106390194929469984315408416) (lf 14228185172) (lf 8707709976289488437388))) (node (node (lf 110512261243017) (lf 174826577051678) (lf 139104396091565) (lf 110512261243017)) (node (lf 1270064574955216914) (lf 14027432133) (lf 1153060609606779068) (lf 1270064574955216914)) (node (lf 95119098552483) (lf 119311441666201) (lf 3350935) (lf 95119098552483)) (node (lf 62126769446929) (lf 130307766132933) (lf 105564659515436) (lf 62126769446929))) (node (node (lf 10805715081) (lf 96718788228421268019740704) (lf 8892402629997261095088) (lf 10805715081)) (node (lf 8117414155484147122316) (lf 53331750363153) (lf 70926620958785) (lf 8117414155484147122316)) (node (lf 11342766243) (lf 14698569883) (lf 3244363) (lf 11342766243)) (node (lf 16510337190) (lf 62129454243913) (lf 17047224384) (lf 16510337190)))) (node (node (node (lf 1597587) (lf 35738221977629) (lf 128108474212521) (lf 17047617648)) (node (lf 99516339626131) (lf 125908377182341) (lf 16712130775) (lf 99516339626131)) (node (lf 106113677910169) (lf 972894631594852500) (lf 3227907) (lf 106113677910169)) (node (lf 1342130966160039970) (lf 139103053652125) (lf 3506553) (lf 1342130966160039970))) (node (node (lf 188423) (lf 16980091053) (lf 62129722466349) (lf 188423)) (node (lf 47830836387863) (lf 128107668906121) (lf 16980599003) (lf 47830836387863)) (node (lf 11476967587) (lf 66526963769429) (lf 3490073) (lf 11476967587)) (node (lf 12819226795) (lf 9445746397716005191840) (lf 94568200896536) (lf 12819226795))) (node (node (lf 9887797121270329483268) (lf 12953575599) (lf 130307497500845) (lf 9887797121270329483268)) (node (lf 981871590655615122) (lf 15906480325) (lf 9445881521099734106302) (lf 981871590655615122)) (node (lf 125905692565667) (lf 123709622493337) (lf 3473729) (lf 125905692565667)) (node (lf 106114751766673) (lf 1062977070778040516) (lf 105565196386356) (lf 106114751766673))) (node (node (lf 14027071633) (lf 1153027620096835744) (lf 2056419) (lf 14027071633)) (node (lf 4228112407) (lf 14698586323) (lf 141304359002305) (lf 4228112407)) (node (lf 15503515811) (lf 53332555767885) (lf 3490145) (lf 15503515811)) (node (lf 35737953542169) (lf 62129454227497) (lf 2080963) (lf 35737953542169)))) (node (node (node (lf 2483101701) (lf 68723839311901) (lf 8855486620552901755048) (lf 2483101701)) (node (lf 117108525703317) (lf 127008023060679) (lf 2023655) (lf 117108525703317)) (node (lf 106113677893777) (lf 52232641372183) (lf 3547567) (lf 106113677893777)) (node (lf 1053937981860438178) (lf 53332690034775) (lf 3391869) (lf 1053937981860438178))) (node (node (lf 1122313) (lf 139101174472885) (lf 132507057873069) (lf 1122313)) (node (lf 84628054252200188107210760) (lf 1679555) (lf 2056411) (lf 84628054252200188107210760)) (node (lf 1351717) (lf 66526963769417) (lf 3424553) (lf 1351717)) (node (lf 16040583343) (lf 15369789603) (lf 17046896664) (lf 16040583343))) (node (node (lf 918828891648401540) (lf 1564847) (lf 62129856897071) (lf 918828891648401540)) (node (lf 85837127663781805736230924) (lf 778319) (lf 70926889590897) (lf 85837127663781805736230924)) (node (lf 99517145063557) (lf 136904298930377) (lf 3178821) (lf 99517145063557)) (node (lf 11363464596172608667668) (lf 1062977070777794724) (lf 17047126068) (lf 11363464596172608667668))) (node (node (lf 1812127763) (lf 1728707) (lf 1024121) (lf 1812127763)) (node (lf 14966595743) (lf 14698569875) (lf 141304224751857) (lf 14966595743)) (node (lf 89462576903014139050622984) (lf 68725987057693) (lf 3359083) (lf 89462576903014139050622984)) (node (lf 66524816023593) (lf 66528037642281) (lf 2080847) (lf 66524816023593)))) (node (node (node (lf 10000343173) (lf 12953559221) (lf 16040960235) (lf 10000343173)) (node (lf 99516339626117) (lf 1646665) (lf 141303956299993) (lf 99516339626117)) (node (lf 123708011454609) (lf 1108004270019068102) (lf 3162383) (lf 123708011454609)) (node (lf 97318390292621) (lf 1843297) (lf 11275395112) (lf 97318390292621))) (node (node (lf 79791760605864921497911300) (lf 139100905971885) (lf 139104396091621) (lf 79791760605864921497911300)) (node (lf 972865490711117960) (lf 1925315) (lf 141304224653501) (lf 972865490711117960)) (node (lf 55528357437477) (lf 119311441764553) (lf 3391789) (lf 55528357437477)) (node (lf 35737416605737) (lf 8634112179769926238370) (lf 109962437656616) (lf 35737416605737))) (node (node (lf 1433759) (lf 96716463925156082222497824) (lf 111225898279995991999184944) (lf 1433759)) (node (lf 121506572230805) (lf 1827023) (lf 70926889525313) (lf 121506572230805)) (node (lf 125906229436549) (lf 8265118743802991411352) (lf 3424585) (lf 125906229436549)) (node (lf 12617949332) (lf 9076870067985174806694) (lf 125357211287616) (lf 12617949332))) (node (node (lf 15944596496403) (lf 97926090784102505085681668) (lf 1024101) (lf 15944596496403)) (node (lf 35736342749209) (lf 12544200349672429617172) (lf 141304224686273) (lf 35736342749209)) (node (lf 89464347826477860678565896) (lf 139103053766813) (lf 3457393) (lf 89464347826477860678565896)) (node (lf 16845889725) (lf 128108608659657) (lf 17047388244) (lf 16845889725))))) (node (node (node (node (lf 1597573) (lf 137451571331226) (lf 132506789388489) (lf 17047519332)) (node (lf 83418980840616371454885892) (lf 125908377215173) (lf 696373) (lf 83418980840616371454885892)) (node (lf 53330676293649) (lf 121510330671253) (lf 9482770506746634698944) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 139103053717709) (lf 3424633) (lf 1044931881915957412))) (node (node (lf 13221666949) (lf 12685058205) (lf 68727060930661) (lf 13221666949)) (node (lf 7822122132367603810436) (lf 110514274869385) (lf 136905708339416) (lf 7822122132367603810436)) (node (lf 1335331) (lf 66526963769431) (lf 3408153) (lf 1335331)) (node (lf 7449468967) (lf 123709890961569) (lf 16912539772) (lf 7449468967))) (node (node (lf 6198790635083801870468) (lf 1581247) (lf 132507057627309) (lf 6198790635083801870468)) (node (lf 10671595675) (lf 14832771277) (lf 1139548160517701820) (lf 10671595675)) (node (lf 99517145063587) (lf 136903762043033) (lf 3375425) (lf 99517145063587)) (node (lf 106114751783085) (lf 130307766132901) (lf 116559775957036) (lf 106114751783085))) (node (node (lf 11879456905) (lf 96718788228420168508112928) (lf 2056439) (lf 11879456905)) (node (lf 8117414157133615890572) (lf 62128917192721) (lf 70926084087873) (lf 8117414157133615890572)) (node (lf 11745435815) (lf 9224371956933029675162) (lf 3391829) (lf 11745435815)) (node (lf 2015422) (lf 62129454243881) (lf 14228676692) (lf 2015422)))) (node (node (node (lf 1597603) (lf 68723839311925) (lf 136905372803273) (lf 17047683192)) (node (lf 117108525670547) (lf 7822338331541218279556) (lf 2040055) (lf 117108525670547)) (node (lf 123705863954585) (lf 990909030104334484) (lf 3252619) (lf 123705863954585)) (node (lf 11745468587) (lf 8265136760400524181660) (lf 3539321) (lf 11745468587))) (node (node (lf 1122439) (lf 16980091037) (lf 59930162339885) (lf 1122439)) (node (lf 10256777031044682629126) (lf 7969930299079227113608) (lf 2072827) (lf 10256777031044682629126)) (node (lf 15235063971) (lf 53332287332377) (lf 3522841) (lf 15235063971)) (node (lf 16040452267) (lf 9445746396616225063072) (lf 13087473688) (lf 16040452267))) (node (node (lf 95118293082253) (lf 12953575583) (lf 139104127393965) (lf 95118293082253)) (node (lf 33537319477269) (lf 13758931085) (lf 9445881521099733975230) (lf 33537319477269)) (node (lf 125906229436579) (lf 136903762026697) (lf 3506497) (lf 125906229436579)) (node (lf 132503030833297) (lf 1062977070778040484) (lf 116560312827956) (lf 132503030833297))) (node (node (lf 14027202705) (lf 565315) (lf 2056403) (lf 14027202705)) (node (lf 6375596055) (lf 14295916691) (lf 141304358969585) (lf 6375596055)) (node (lf 15503581351) (lf 68725987057749) (lf 3514795) (lf 15503581351)) (node (lf 31339638497305) (lf 66527500738601) (lf 126457259802696) (lf 31339638497305)))) (node (node (node (lf 4630683653) (lf 33538661785629) (lf 7449976939) (lf 4630683653)) (node (lf 99516071190661) (lf 7896134315035445444742) (lf 2023639) (lf 99516071190661)) (node (lf 123708011454621) (lf 9076798002144061571270) (lf 3178761) (lf 123708011454621)) (node (lf 1417261) (lf 53332690001951) (lf 3416479) (lf 1417261))) (node (node (lf 22541666164741) (lf 139101174472877) (lf 139104127639781) (lf 22541666164741)) (node (lf 84628054252200188107194376) (lf 1794253) (lf 2072701) (lf 84628054252200188107194376)) (node (lf 24741763391523) (lf 53332287234073) (lf 3457321) (lf 24741763391523)) (node (lf 1450033) (lf 15772475619) (lf 116558702215196) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 1564831) (lf 9372026984762365821102) (lf 9961593105864873607174)) (node (lf 88521223397525) (lf 909391) (lf 70926889590881) (lf 88521223397525)) (node (lf 125906229469349) (lf 136904298930329) (lf 3195205) (lf 125906229469349)) (node (lf 103915996881045) (lf 1892455) (lf 13087801408) (lf 103915996881045))) (node (node (lf 10403094675) (lf 1859779) (lf 991333) (lf 10403094675)) (node (lf 12819095707) (lf 8043744303020015894674) (lf 141304224751841) (lf 12819095707)) (node (lf 89464347826477860678582308) (lf 123709890978005) (lf 3285391) (lf 89464347826477860678582308)) (node (lf 66524816023577) (lf 62129453998121) (lf 2080975) (lf 66524816023577)))) (node (node (node (lf 11074084997) (lf 12953559213) (lf 15906726059) (lf 11074084997)) (node (lf 117108525670533) (lf 99135754527527676485877828) (lf 141303956185305) (lf 117108525670533)) (node (lf 7084274890716363292816) (lf 1108007568621101254) (lf 3211535) (lf 7084274890716363292816)) (node (lf 6936768500368374268044) (lf 106390194929471084095537184) (lf 12886007872) (lf 6936768500368374268044))) (node (node (lf 92919001325701) (lf 139100905971869) (lf 132507057823949) (lf 92919001325701)) (node (lf 118757994471572) (lf 1925339) (lf 141304224522429) (lf 118757994471572)) (node (lf 55528894308389) (lf 136903762043093) (lf 3391797) (lf 55528894308389)) (node (lf 62125695672361) (lf 1876069) (lf 116559507521576) (lf 62125695672361))) (node (node (lf 927837191354318982) (lf 96718788228421268288241712) (lf 111225898279995991730552880) (lf 927837191354318982)) (node (lf 121508719763613) (lf 1958095) (lf 70926889394241) (lf 121508719763613)) (node (lf 8412490009117514285188) (lf 6376104027) (lf 3490121) (lf 8412490009117514285188)) (node (lf 12148048020) (lf 1908841) (lf 131954281152576) (lf 12148048020))) (node (node (lf 29139004497941) (lf 97926681079912863791333380) (lf 1024085) (lf 29139004497941)) (node (lf 35736342732825) (lf 121510330785989) (lf 141304224555201) (lf 35736342732825)) (node (lf 97318121824421) (lf 123709890928845) (lf 3482023) (lf 97318121824421)) (node (lf 16845889691) (lf 136905372803303) (lf 17047404630) (lf 16845889691))))) (node (node (node (node (lf 1335431) (lf 1548349) (lf 136904835899593) (lf 17047535718)) (node (lf 99516071190675) (lf 125907571875973) (lf 17114800375) (lf 99516071190675)) (node (lf 88521357631641) (lf 990910679573217476) (lf 9482770504547611443392) (lf 88521357631641)) (node (lf 1044928033423917192) (lf 121510330736797) (lf 3449251) (lf 1044928033423917192))) (node (node (lf 13221798021) (lf 16980091061) (lf 62129722662957) (lf 13221798021)) (node (lf 7822230220957683957892) (lf 114912455598217) (lf 17114833147) (lf 7822230220957683957892)) (node (lf 2886000675) (lf 66526426882073) (lf 3424537) (lf 2886000675)) (node (lf 12819243183) (lf 9445746397716005191888) (lf 2080775) (lf 12819243183))) (node (node (lf 7379382255801213173892) (lf 12953575599) (lf 139104127590605) (lf 7379382255801213173892)) (node (lf 10537361555) (lf 15906513101) (lf 140204310388959) (lf 10537361555)) (node (lf 125905424130211) (lf 123709622493385) (lf 3408193) (lf 125905424130211)) (node (lf 132503030849709) (lf 128108474179749) (lf 138550008840236) (lf 132503030849709))) (node (node (lf 14026940553) (lf 1153027620231151792) (lf 2023651) (lf 14026940553)) (node (lf 4228128799) (lf 8855378520966094717072) (lf 141304359002361) (lf 4228128799)) (node (lf 15503532199) (lf 1810525) (lf 3408225) (lf 15503532199)) (node (lf 2015398) (lf 66527500754985) (lf 16913031292) (lf 2015398)))) (node (node (node (lf 873787397950718084) (lf 35738221912093) (lf 136905372803241) (lf 17047715964)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 2089207) (lf 117110136283283)) (node (lf 123708011454623) (lf 990910679573102740) (lf 3449251) (lf 123708011454623)) (node (lf 11611234467) (lf 9298167940976811278492) (lf 3187075) (lf 11611234467))) (node (node (lf 1368199) (lf 106115557138605) (lf 132507057873125) (lf 1368199)) (node (lf 1253401) (lf 8560262142083443753096) (lf 2089211) (lf 1253401)) (node (lf 11476983971) (lf 48933972287513) (lf 3162395) (lf 11476983971)) (node (lf 12819226791) (lf 15504023779) (lf 116558433779736) (lf 12819226791))) (node (node (lf 95118293049477) (lf 140200686117039) (lf 8855504637150434525356) (lf 95118293049477)) (node (lf 51131384569877) (lf 15906611405) (lf 9408965512754617893054) (lf 51131384569877)) (node (lf 99517413531813) (lf 119311307448473) (lf 3522881) (lf 99517413531813)) (node (lf 1482805) (lf 1044961022799544484) (lf 125356405981236) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 1614019) (lf 1859795) (lf 7674638256168252833928)) (node (lf 10805829787) (lf 14698602707) (lf 141304358969569) (lf 10805829787)) (node (lf 8486285992611741450374) (lf 53332555767837) (lf 3539297) (lf 8486285992611741450374)) (node (lf 66524279119897) (lf 57731139051561) (lf 17047289928) (lf 66524279119897)))) (node (node (node (lf 4630814725) (lf 68723570810925) (lf 7449960491) (lf 4630814725)) (node (lf 117108257235077) (lf 8486430125394151096454) (lf 2039929) (lf 117108257235077)) (node (lf 106113677861009) (lf 999917878962176198) (lf 3211529) (lf 106113677861009)) (node (lf 90673421238059478307651620) (lf 9371954918371161129118) (lf 3383707) (lf 90673421238059478307651620))) (node (node (lf 40134926016521) (lf 139101174472861) (lf 130307900350637) (lf 40134926016521)) (node (lf 88520954912905) (lf 1925325) (lf 14020102025498287898684) (lf 88520954912905)) (node (lf 29140078370853) (lf 66526963769369) (lf 3522857) (lf 29140078370853)) (node (lf 35737416622121) (lf 15504007331) (lf 17046929436) (lf 35737416622121))) (node (node (lf 1302673) (lf 2089151) (lf 9372022478413690945710) (lf 1302673)) (node (lf 88521223397517) (lf 1712335) (lf 70926889590849) (lf 88521223397517)) (node (lf 99517413499013) (lf 136903761928345) (lf 3227973) (lf 99517413499013)) (node (lf 103366241058964) (lf 9076870068535266394310) (lf 116561118134336) (lf 103366241058964))) (node (node (lf 115459056894099) (lf 1613893) (lf 991317) (lf 115459056894099)) (node (lf 14966841503) (lf 1744981) (lf 141304224751809) (lf 14966841503)) (node (lf 89464347826474012186542088) (lf 139103053766869) (lf 3408241) (lf 89464347826474012186542088)) (node (lf 66524279021593) (lf 66527500509225) (lf 125358553464916) (lf 66524279021593)))) (node (node (node (lf 13221568645) (lf 12953559197) (lf 1941613) (lf 13221568645)) (node (lf 117110136348821) (lf 99135754527523827993837576) (lf 1153058410315186392) (lf 117110136348821)) (node (lf 8265006124671624773784) (lf 1777753) (lf 3260687) (lf 8265006124671624773784)) (node (lf 8707709976289488486540) (lf 106390194929471084095471648) (lf 1597575) (lf 8707709976289488486540))) (node (node (lf 92919001391241) (lf 139100905906333) (lf 132507057823917) (lf 92919001391241)) (node (lf 118757524668552) (lf 1053962173398220994) (lf 1153060609606910172) (lf 118757524668552)) (node (lf 55528088969221) (lf 119311441764505) (lf 3473717) (lf 55528088969221)) (node (lf 62126769446957) (lf 59930162274341) (lf 126455112319016) (lf 62126769446957))) (node (node (lf 5435957257) (lf 96718788228421268288241696) (lf 111225898279994892218925104) (lf 5435957257)) (node (lf 8117414157133615939732) (lf 62128917192781) (lf 70926621089889) (lf 8117414157133615939732)) (node (lf 8412526037914533249156) (lf 6376087579) (lf 3539273) (lf 8412526037914533249156)) (node (lf 103366241058964) (lf 66527500755045) (lf 136352327729216) (lf 103366241058964))) (node (node (lf 46731190542357) (lf 97926681115943859833552900) (lf 1024053) (lf 46731190542357)) (node (lf 53328528777241) (lf 117112149942421) (lf 141303956250849) (lf 53328528777241)) (node (lf 92919941079177) (lf 139103322218709) (lf 3506545) (lf 92919941079177)) (node (lf 104466222497946) (lf 136904835915977) (lf 138553498501216) (lf 104466222497946))))))
set_option maxRecDepth 65536 in
private def p2039369 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe72308c285060d 0xe8a309c3690726 0x3a30ac2df06e2 0xaee09581930576) (w 0x185e0a28153001d 0x158a30cc5950a79 0x4158850b0b06 0x15962ca85648c37)) (q (w 0xafa266c2570999 0x153a30ec377070a 0x121c250454f8a26 0x4286850a8c3f) (w 0x14362c385488a17 0x103c25046218b0a 0xeee09683ba8c47 0x128a266c48f0999))) (q (q (w 0x16542c9462586a2 0x18a61b9839c8c4f 0x77a315c04d00b9 0x163c28a462d813e) (w 0x145602a803b0a36 0x149228dc11900b9 0xc5229ec53d0b2a 0xbac238431585d2)) (q (w 0x18c622382be8c5f 0xc62319c3890989 0x56c007463585d2 0x3f41324637829a) (w 0xf4417e84708c73 0x11c230ec61d0762 0x161c2c2463b85da 0x18fe0f882628c7b)))) (q (q (q (w 0xe761b781010739 0x76a320c23303b5 0x89c0ec4643844e 0x191e04781da8c8b) (w 0xc6a324c48d0949 0x16542b3464b85d2 0xd4425245678b26 0x12741e3830a8b27)) (q (w 0x15ae2b6856a878f 0xe24261464d8a9a 0x1946201849e8c9f 0xac428e85910ac1) (w 0xcf4251465380aa 0x2640ed46558916 0x196624684a28caf 0x196e24483f9093d))) (q (q (w 0x1da318c4350c61 0x1794007465d85da 0x74c30c85468bcb 0x198622484c08cbf) (w 0x14ea331c08703b5 0x143c2b4453b8b2a 0x110c260450f8746 0x199e0a281d88ccb)) (q (w 0x14fa2b8c5950ae1 0x92c0f046698a22 0x19ae078805c8497 0x58c0f0466d834e) (w 0x92e0b2824a8cdf 0x79a124c24900b9 0x1194101467182c6 0x1884132467383ca))))) (q (q (q (q (w 0xa4c248831a8c43 0x120c24285f68527 0x19d611d81d88923 0x19de16582c9097d) (w 0x19d2298c5950a61 0xebc1e545958292 0x19ee0a381868cf3 0x173a33ec1ab00b9)) (q (w 0x124624885cd0902 0x1722e6c24503c9 0x130a127c24f04a2 0x127a128c389046e) (w 0x95c0f2467f881a 0x1a0e11684c28d03 0x19f2342c48d03c9 0x19f6101820501e2))) (q (q (w 0x5940f0468781de 0x1a2e12382488d13 0x1a3625684af0c1d 0x792347c18f0409) (w 0x197c1324691891e 0x1a5627384c28d27 0xac234bc2530401 0x12540f245618ac2)) (q (w 0x1a6e14283ca8d33 0x80a34bc18d0d2d 0x1a5c02e80c504aa 0xa7c02f829c8d2f) (w 0x47c02b812280bf 0x6cc0d68200823f 0xf2a091c41b08aa 0x130a0d6c42f0762)))) (q (q (q (w 0xbac18641b38466 0x147c2ba8540853f 0x762121c0550486 0x914101451f8436) (w 0xa7e1bb829e8a83 0x15d61fa82e10541 0x17228dc10d0a35 0x61c0c281a700ca)) (q (w 0x143429346178c2e 0xebc14383ce8d3b 0xfdc30386050bde 0xa1e1ee83e707da) (w 0x2c42c5856d0a55 0x4e40bd452b8932 0x1a8614483d08d3f 0x2d2351c16303c5))) (q (q (w 0xcbe19786a58072 0x1a4a353c407093d 0x3fc35246a98382 0xca413c82fa8d4b) (w 0x1aae1ab84a484f3 0x14a629a857d0a51 0xac2356c0fd04bd 0xb841d142b18ac6)) (q (w 0x143628685328ac7 0xe8a357c4f50c01 0x1fc35246b18c9a 0x1ad60ac81de8d67) (w 0x5ea299c5870a65 0x13dc250450d8a1a 0x188631084988d6f 0x188235cc4e30202)))))) (q (q (q (q (q (w 0x144429a44e189c2 0x1aee02881a08a23 0x76a35ec3ff093d 0x6fc35c46bf813e) (w 0x2d2360c33703ea 0x147402a453d8a7a 0x14760f585e280ab 0x13860df81f509c1)) (q (w 0x149a289c5130a59 0xcd435245278b0e 0x1b0e19a85628d4b 0x1b160e581c500b9) (w 0x7fa363c409079d 0x109430246c9818a 0x109620784090c16 0x79a29ac6690a69))) (q (q (w 0xaa4023466982c2 0x20c05a46cb803e 0x8c40eb46cd83de 0x126428785848d9f) (w 0x2d2287c4df05c2 0x174a2c2c1ef00fa 0x1b4e0ee86d188f2 0x174a36ac46903cd)) (q (w 0x7436946d783ba 0x1b662d48063008e 0xc2a0c1c1830da5 0x10dc0d146d38daa) (w 0x4dc09e85c90c0a 0x5840bc8177036a 0x16342a885370da6 0x180415f84d50932)))) (q (q (q (w 0xe1c1bc80dd0c1e 0x16dc18783890702 0x17d436685850bf6 0x1b5c07c81f70bd6) (w 0x1704022801d0032 0x16cc36c82ab0306 0x18c36583dd0066 0x9240f040dd8b52)) (q (w 0x7d40c085e30496 0x1e400d80b5008a 0x16cc2d485f501ba 0x37603180f90066) (w 0x3c40f0817f0a3d 0x7d42f1824b00ba 0x1e400d80b5008a 0xcc2d985a90bea))) (q (q (w 0x7720bbc06301f2 0x17407881e102fe 0x60e031824b0303 0x11a40ed80d900ed) (w 0x59408e861703ce 0x60c0c0805b0d12 0x16a42f585f500c6 0xc5c152830a81b3)) (q (w 0x364022411d85d2 0x5dc06e80630b52 0x36400e81dc81b3 0x6bc33540d982ee) (w 0xa8206ec1e703ca 0x18c41e8417785c6 0x11bc17682eb0c6e 0xf44233861c8303))))) (q (q (q (q (w 0xddc1b24183897e 0x75432e86368493 0x92431884c10306 0x174c25682850302) (w 0x134430786050bf6 0x11cc23a847708f2 0x16a42f585f50932 0x1ae40dd85c88307)) (q (w 0x178c0ed82070476 0x42c2e085b70c02 0x10c05b81070a36 0x16c2d485f501b2) (w 0x60c2c685510a5a 0x172206cc0f301de 0x178c35c81bb0456 0x42c2e085b70c02))) (q (q (w 0x17d402181070a36 0x756103805b0b52 0x16cc2c2822d0b6d 0x14b407c803303aa) (w 0x3bc0c1858d0aa2 0xce06c85d301e6 0x3c401984ad0405 0x5fc0ec403381de)) (q (w 0x174c2f185c10466 0x3660f781f503ee 0x42c2e081f30bc5 0x78406c85b30086) (w 0x124c30340d981e2 0x10c2e083e703ca 0x74143418381e2 0x1162d485c1008a)))) (q (q (q (w 0x10ec1e6817f03c1 0xf7c1f086050c16 0x79423384930c0e 0x18c0c1804507ba) (w 0xce06c803301e2 0xc942fd811d0bf9 0x2dc28d86010656 0x3cc02d85a90bea)) (q (w 0xc5a022c033063e 0xdfc1748307054a 0xc9c30085fb0bfa 0x1142d983370662) (w 0xce0798033063e 0x1834022c0f10d09 0x1962019c03301b3 0x141208ec35309ea))) (q (q (w 0x5fe25284a3081a 0x1140c1c4730c19 0x17ea019c0330c1e 0x146c300404588fa) (w 0x17d419c83330b66 0x60418641d58b52 0x18142fd85d306fe 0x17d423a847708f2)) (q (w 0x11cc30785a90bd6 0x434023801f0036 0x43601980630b52 0x1a320f7c20d0bc5) (w 0x16a42fa868708e6 0x75a124c20700c6 0x7423c85d30436 0x16a408580470036))))))) (q (q (q (q (q (q (w 0xc32125c03300c6 0x18142fd81810712 0x11cc23a84770c1e 0x1b442d485eb0bea) (w 0x11c08f801b003e 0x92c01980630b52 0x8ac0d1411f821a 0x1724239860f0886)) (q (w 0x6d40e081bb0c16 0x17040f983f70d72 0x6600e8019007a 0x19bc2348077001d) (w 0x1242d485eb03ca 0x2dc08385b70032 0x92412585e3023e 0x16a40ea810d0c02))) (q (q (w 0x3bc078805b00c6 0x6606c80330bde 0x18d200ec48d0941 0xc8c2fd85fd0916) (w 0xe5a019c31f0652 0x16e18d831d05de 0x132a05bc16703cd 0x160c2ab40d984ae)) (q (w 0x44401f80b8820f 0x50c0c7819c807f 0x43625784cc8173 0xf2a08fc2450d21) (w 0xb8422f4167880a 0x6d610f82028303 0x75618b84690639 0x178a10fc15107a5)))) (q (q (q (w 0x1a442f1424984ae 0x134c30542498492 0xb3c168819e8497 0xa861228268850f) (w 0x802152c4b10401 0x71c02e42ab831e 0x123c34041c7839a 0x1a6034866c839b)) (q (w 0x133a000c5090001 0xa5a168c48f095e 0xb7422b429784e2 0xa56138829485c7) (w 0xe6214cc2710531 0x9d41dd42ef85b6 0xc6e16e8454862f 0xbd2147c26f051d))) (q (q (w 0xbc0b742f584e6 0xb5e16b82e682df 0x122023c02d008d 0x9bc1464049805a) (w 0xb4612b82d0851b 0xea015c02b0159 0x9b413d403b8052 0x9ee136827e815b)) (q (w 0x6d213ec26d04f9 0xa428a41b5848a 0x48e16e81228053 0x143a13fc20f0d81) (w 0xca435942e787e2 0x165c2b98418863b 0xcc62be857a8657 0x156a1b2c56d0ab9))))) (q (q (q (q (w 0x154429b43978b0e 0xeee2c7852e8733 0x14821e9c5910a31 0x16442aa43e18b22) (w 0x62c8800087e3 0x14e2202c5910ac1 0x9d400744198a86 0x9be137800e84eb)) (q (w 0x3a159c2b3001d 0x9c4007427384e6 0xae615c800e84e3 0x3a22ac5b9001d) (w 0x175400744578bd6 0x11a62d6800e88cf 0xafa007c5e7001d 0x1415f400b8016))) (q (q (w 0x3600682be800b 0xa5a15fc59f057d 0xb6414a429785b2 0xa6616c8298852b) (w 0xafa138c03104e1 0x166c22a42bf8b42 0x11562d4845685b3 0x119a22bc5a30bc9)) (q (w 0x166423444678b3a 0x3e2d2800e88d3 0x1a5a173c33305cd 0x140af44cb8452) (w 0x674219843f001a 0x11b4185415f833e 0x1a2c364805c8867 0x71610e81c50396)))) (q (q (q (w 0x10fe12b84af0401 0x1336062825503fd 0x133e16782cb0619 0x6d606484b30369) (w 0x17ba269c3b108e1 0x17f219cc5b30672 0x32192c601064a 0xc22152c18f054a)) (q (w 0x1340ce450988da 0x4ec0bd450f8452 0x13cc1fe849e8a2b 0x1a7405a45198912) (w 0xf34165828c8a37 0x6fc22f43cf879e 0xe419a85748a43 0xa8c17c83a28a5b))) (q (q (w 0xe41fa82e1065e 0x76a17cc103065a 0x5240ec452f8116 0x14e61a0849e8a6f) (w 0x150e27b84e70bc5 0x154601c83f502f5 0xf5c1ec81b10635 0x149c0f882f88363)) (q (w 0x15342b58549072e 0x2400180a485f3 0xebc1fc83cc8637 0x5be0d7816e8aab) (w 0x5e22abc08b08cd 0x159413c41798cd2 0x1fc1b7831d0a4a 0xc7609b869284f3)))))) (q (q (q (q (q (w 0x9ac134824d0d89 0x149611e84c2849b 0x156e25484350989 0x12920b3c28302cd) (w 0x992141c4070682 0x7040f8810305f2 0xd0611a824c85f3 0x2c22aec15703ad)) (q (w 0x1312076c0fb01da 0x13ec30540fb8892 0x13a42ee456189d6 0x11c22b0c5610bc6) (w 0x18022b6c27304ea 0xac227ec4eb09fa 0x4285805508a2 0x15621d84be8003))) (q (q (w 0x34002800b001d 0x4fc0bd450b8be2 0xd434f413f806a 0xbec01a827c8ae7) (w 0x115a01ac32f016a 0x93a2bac09b0116 0x72e134826b0396 0x76c01181490aad)) (q (w 0x13c430f426983b2 0x155e0e0863884d7 0xa4a134c23904d1 0x122c141429385e2) (w 0x72e11781ca8507 0x7c403f80fd065d 0xcbe11881da85e3 0x5860b0813302e5)))) (q (q (q (w 0x76c0ec81490ae9 0x149c2b441738472 0x15ee237830a8aeb 0x10ce21982c90a11) (w 0x79a284c025051d 0x12342e6457d891a 0x53c11181d88b07 0x6a409781928b0b)) (q (w 0x994009851a825f 0xc52009c0810d26 0x170a040c48b067a 0xcc42a5419384d2) (w 0x1292134c45f0353 0x44405343158822 0x1ae2053c0c1017e 0x12b402a41118666))) (q (q (w 0x1436286826480ab 0x146e0f881c10aa1 0xe40bd85290165 0x152412d452987de) (w 0x163e0b786848b0f 0x1542079c0f305dd 0x122c29c45358a6a 0x14e6081863e8917)) (q (w 0x1646244834d0d79 0x11722cbc42708b5 0xa322ccc2e107ea 0x10342454027804e) (w 0x122e120825a851b 0x11c22cdc01f017d 0xba418343b5876a 0x167e11e81da8b3b))))) (q (q (q (q (w 0x9e2aa80270795 0x1a622d0c14f0ce9 0x16e0ea805b01ee 0x149c05a81d102f5) (w 0x15a42a782650a66 0xb841d0417b8ade 0x75604c81dc83a3 0x772121c3950485)) (q (w 0xd34252456982b2 0x11722d2c4110b47 0x12822d6c3e508a6 0x102425045b98806) (w 0xd3433f45d5891a 0x179624686228bbb 0x194a2f3c48d0c49 0x12921c9c3950726))) (q (q (w 0x12921cac48907f2 0x13b431145eb8812 0x24c18745f1890e 0x40c26e82648c2f) (w 0xba419e830889bb 0x187e19e84a48c3b 0x11e0ee801b008d 0x44e089810900b9)) (q (w 0x11061c584410989 0xe8a312c4ad0985 0x192a066c0cd019e 0xc32067c495067e) (w 0x8e4316463188da 0x2c00280a28c6b 0x18de0a681d88147 0x6ae0d581af0261)))) (q (q (q (w 0x142e25684b30a15 0x18e601c83350169 0x6160c28065030d 0x18fe049834f061d) (w 0x192e08181f10c71 0x1412329c23903ad 0x197625284a106a6 0x128228ec51d0ba5)) (q (w 0x11ec2e7466989ce 0x123405b45cf88fe 0x19b623d86048cd7 0x19d62e384e70b91) (w 0x19d40df85430bc1 0x1824273860a8cff 0x13cc2f8860e8c13 0x169402246878c12))) (q (q (w 0x17c634385f1091a 0x182c343c2570d09 0x17c6208801d0be2 0x1812344c15303ad) (w 0x1a460aa868d8902 0x123432e822703b2 0x9642f884590822 0x1a5e11281da8cbb)) (q (w 0x171232ec6870cb9 0x1a04282417382e6 0xd4c12c8459096a 0xc5620884a1062a) (w 0xc542fc84e70bf5 0x123420885a50942 0x1a2218ac5f10cba 0x54c22a45c58136)))))))) (q (q (q (q (q (q (q (w 0x197632385f1828a 0x116208826b0089 0x1784334c4870cd1 0x11f42eb46818bc6) (w 0x11430746818d02 0x16942a1868104d6 0x104418a848d003a 0x9ae12b81e2808b)) (q (w 0x147218ac6870b65 0xc5402286870b06 0xe8c2b384b6808b 0x79a2b3c0ff06e6) (w 0xb241474681805e 0x9ca344c30b0612 0xbb40ee814502a6 0xb8426c85668d3f))) (q (q (w 0x12bc06c4567866a 0x1ace28085e481b3 0x772023c047030d 0x38a0c3c1530142) (w 0x11a35ec229018e 0x11e0a28163030a 0x1a1c0c2c47d0c1d 0x187c2fd85e509e6)) (q (w 0x187e246840f0d0e 0xc32360c08f08a9 0xacc15c8273071e 0xb8c23142b384de) (w 0x7ec0f1816502fa 0xb140bec31708e2 0x18ba0f1c2b7099e 0x7ee15e84b3062e)))) (q (q (q (w 0x5f20f1c1e3071d 0xa3c15b82cb0586 0xbb40fd81e3061a 0x1a0420780b70566) (w 0x76c0aa8225091a 0x13fc27986c103ba 0x1924023835b030e 0x13fc2078687008a)) (q (w 0x1a1c28e861f0bca 0xa52023c3150d66 0x106c013417d8062 0xebc1eb81b1056e) (w 0x61e21a84c0804f 0x11520f1c1f10aad 0x7ee29786670b8a 0x17d4006800b08a9))) (q (q (w 0xace0a48454852b 0x12da161c4030c09 0x6409042c589b2 0x4862a184c28033) (w 0x122171c1910409 0x13cc332431580c6 0x17d40028294862f 0x13c0638454852b)) (q (w 0xe3e11480e501be 0xa6214bc031052d 0x12c428540318062 0x118e24a81e68533) (w 0x16b20b3c43d02cd 0x18c00c41b98372 0x37634080dc8033 0x72a17cc4e505f1))))) (q (q (q (q (w 0x7ac00941cb89e2 0xe4e16983928027 0x79a121c2d30485 0xb5400042d38926) (w 0x2de24980b68003 0x12fa013c489004d 0x15ea16ac4ad06ee 0x10f634d8285069e)) (q (w 0x127a267c57b0795 0x11bc1e5450b891a 0x155e06480e28797 0x3a1f7c3ef0a29) (w 0x161a007c14902ae 0x10342d145158a66 0x161e04886968af7 0x16b625980c90405))) (q (q (w 0x8122e2c18d0339 0xe0c31245e58962 0x7fe12381fe8707 0x1a3a123c34d0c21) (w 0x187e11480c90966 0x8fc22484ab0989 0x38c03080528957 0xdc0bb405381be)) (q (w 0x178c27785d8806f 0x130416784c280c3 0xb3e27384a702ef 0x17661a2835702f9) (w 0x189603e80fd0d25 0xa061408387060d 0x173c2e884830c05 0xe1c04f83070512)))) (q (q (q (w 0xaac15284ad0866 0x11c2219c61f0452 0x3840fe8603891a 0x1aec0cf812d00d2) (w 0xa3c16582c9059a 0x63c11480070006 0x36c2f2800c8593 0x1a241648307070e)) (q (w 0x63c001861f0452 0x10dc00640db8866 0x52c18383d1070e 0x3d431542c98766) (w 0x3421b85e50342 0xecc0d582c90512 0x8a421980db0296 0x36e0c780070c3e))) (q (q (w 0x341dc84b10c05 0xa0630f80db0502 0x18d2164c44b0019 0x11140af42cb8292) (w 0x143c02e415f833e 0x13340f382530252 0x94e0c78229000e 0xb3622684390019)) (q (w 0x8a42568389098a 0x3d402e44338c3e 0x341dc85e50356 0x50c05c850f00a2) (w 0x63c003861f0452 0x3425884ca8773 0x1c30f8051009a 0xf6c174817c888b)))))) (q (q (q (q (q (w 0x15f2091c4710246 0x8a40ce83db8252 0xb22265c445031e 0xe1c00642c9886e) (w 0x187c11480e10bca 0xcf414044cd831e 0x5ac091450f85d2 0x104c25045e5876e)) (q (w 0xb2421f85050bca 0x10cc246861f0452 0x7240fe818f038a 0x3d40e381a700ba) (w 0x1c2228069099a 0xf6c0d041fd8996 0x8a4222818f03fa 0x52c22586a083fb))) (q (q (w 0x7f60fe868487b7 0x187c0e383b902bd 0x81407a8445000e 0x57e0c782290402) (w 0x71e1a484130949 0x67c0ce81290245 0x1b402e4123831e 0x48c03481a70752)) (q (w 0x81407a800705de 0x682091c18f0402 0x71a0a5c14b0592 0x143c24682570246) (w 0xb2c0af846f0702 0x11b410084450296 0x63c0fe834901b6 0x172091c2290c3e)))) (q (q (q (w 0x50c05c81c90356 0x81422280f50246 0x36c237846d0402 0x8a400381fd0692) (w 0xbf407240b9831e 0xffc01840db85fe 0x1b406d82af055a 0x1a40d3805d00ca)) (q (w 0x12341294031869a 0x143c10280f50062 0x11b41008445000e 0x2e41a68281031e) (w 0x11fc2e940078452 0x196256864e8063 0xb2c12b85cf0c1d 0x63c222814b0866))) (q (q (w 0x1832034c2290c3e 0x1c11482ab095e 0x11e42e8400780d2 0x10cc16580070b9e) (w 0x11ac30f82a507b6 0x1e11480690556 0x11140d082cd0c1d 0x1a6114861f031e)) (q (w 0x52c03481490921 0x8a430f818f088a 0x8a40c7843f000e 0x1a626d85e2800f) (w 0x182a036c16b05a5 0x52c336406980d2 0x63c21f80070c3e 0x15f2003c229088a))))) (q (q (q (q (w 0xb442fa40b982c6 0x7206dc2db05ba 0x4a40f341238a02 0x52e0dd84dc8287) (w 0x9ca0afc13703a5 0x5340ad81a185da 0x2642c981dd078e 0xe40bd81d0834f)) (q (w 0x40c0e081ed07ea 0x6ae10981e282f7 0x18420e3c22b0989 0x19dc28441c98676) (w 0xc220fec3070612 0x192012c307004a 0x7bc3074253845a 0xa1c01180e483df))) (q (q (w 0x183a0cec051033a 0xbac14a4217842e 0x17606d805c8503 0x19f2143c0db0d15) (w 0x36c06e42a581b6 0x93e06d824e81bb 0x712006c0db0019 0x36c36241c581b6)) (q (w 0x2e06d800a8557 0xd02002c0db0009 0x36c0e542ad81b6 0x93606d824c8397) (w 0x16a089c0db0225 0x36c051405b81b6 0x1e06d80068147 0x91a06dc2e90391)))) (q (q (q (w 0x9920e4c2850796 0xabe0df810309ca 0xb2627384ef0bfd 0xb2616486af0c1d) (w 0xb3628184f10c01 0x2ca168c2410d09 0xb3403040eb81d6 0xb4e272856280c3)) (q (w 0xb6e2f784110b81 0x11c216ec3f30c41 0x70416e42fd895e 0x946275825085bb) (w 0xafc005800d04dd 0xa52144c28b0512 0xddc14a41b5836a 0xf421a0c3850677))) (q (q (w 0x10402e43a9886a 0xee632682648083 0x19ea1e3c4d30511 0x5ac1ec43cb82c6) (w 0xf661c4861682d7 0x1721edc22b0981 0xf42085c1170216 0x8d43304117886e)) (q (w 0x23c050856c87a3 0xff4279801c87ff 0x5ae1db816a87fb 0x11521dac4a90769) (w 0xc720a4c14902ae 0x13cc250431d8376 0x9e1fc80268823 0x17ea219c47f0c1d))))))) (q (q (q (q (q (q (w 0x10fe1a88437890a 0x9c222c68d0bf5 0x9e1ab85d906a2 0xff41a881850bf5) (w 0x1b44013c60d004e 0x112e0dd811086af 0x3ea235c4770bf5 0x8fc032422b8456)) (q (w 0x1246239860e88df 0x76c04380950ad9 0x132e3408227095a 0x9c248849300da) (w 0x6ec12e402786ae 0xb4020425d8412 0xd5e1c582948083 0x18321edc4ad07b5))) (q (q (w 0x792266c6d1087e 0x174a0b7c1e702de 0x4a426544cd899a 0x134e11381d903ce) (w 0x172226dc4770c19 0x161c11d85b70896 0x90a225c20703e6 0x444314825f036e)) (q (w 0x183c2c385b70202 0x81c14880370896 0x2640ed85fd0bde 0x136c2fd833f069e) (w 0x162c2a783650ad6 0x7cc1f384990b1a 0x133418f860d09c6 0x17042f186010b4e)))) (q (q (q (w 0x134a013c0270c0e 0x4462fd8185091a 0x9e266802706a2 0x774043809508ad) (w 0x17dc20581550796 0x6de021847708ea 0xd1419f846b0c19 0xd1623c860c8487)) (q (w 0x554205c4750c09 0x18341ac809903ba 0xd641a781b686b3 0x90c30683450ba6) (w 0x103c20841b7804e 0xd3e33884548487 0xd442fd869103b9 0xd3a1acc43f0ba6))) (q (q (w 0x174c1ac8087012a 0x9c0db848d087e 0x6de14c82a4804f 0x37214cc4ad08e1) (w 0x18e05f80bd00c6 0x191405342a5892a 0x4a412a805d0082 0xa5c004800302d2)) (q (w 0x1a040b781e703ca 0x57a053c49500b6 0x1b413841698412 0x972036c49300b6) (w 0x7a410481370cbe 0x8141b182f482df 0x4ac036825588e2 0x7640048003076e))))) (q (q (q (q (w 0x124c2658227095a 0x16e246805a8007 0xe241ec83c30989 0x952036c4ad045a) (w 0x240ec812d0256 0x132c11384ad014e 0xe72001c48d0006 0x26432140098642)) (q (w 0x2f401f80dc814f 0x7e4098403f8126 0x4ae0b186a30766 0x1a22096c099017d) (w 0x7740a281550342 0x10c01e802d0132 0x9c05f402d825a 0x4b624285d2807b))) (q (q (w 0x134425141318bf6 0x12041618504828b 0x4c425186490006 0x17ec01384db091a) (w 0x686203868c8007 0x101c0fcc4830c09 0x97623d860e84ab 0x17ac34642718c0a)) (q (w 0x17ec26d848d0006 0x24c01e4003804e 0x1b4209403d8006 0x12342c985e709e6) (w 0xd1401380030866 0xaa41ec406d8ba6 0x9c01e806d02fe 0xd1424680030b26)))) (q (q (q (w 0x10541c9403d8ba6 0x117c0dc81d10c2a 0xcc42b580370b32 0x15242a5854d072e) (w 0x4040e082e104ca 0x2f201bc2910646 0x9c200cc0bf0032 0xdc305840309e6)) (q (w 0x17bc14b805b0bfa 0x179c0f485e90b4e 0x164c1ee8027028a 0x1804303848d0006) (w 0x9542f185b70416 0xc2c985c1007a 0xde2e98345091a 0xd1401b839503f1))) (q (q (w 0x172201bc0270ba6 0x81c35c81bb0446 0xa04185403d83e6 0xebc1428167085e) (w 0x17bc3038605087a 0xf741fb83e707da 0x40416e860b007a 0x7cc19285870b6e)) (q (w 0x81c152860109c6 0x9c201ec09903b6 0x12342f381a7014e 0x170401b803d0c1a) (w 0xc2f185a9004e 0xf61a285d2806f 0x9c0018037005a 0x64246803e805b)))))) (q (q (q (q (q (w 0x9c0018037005a 0x22404b834e8033 0xdc016848d0032 0x53416c40038006) (w 0xf14260401982b6 0xb60ac81d8804f 0xde06382e30015 0x157201fc4f30ca1)) (q (w 0x3d4065405b812a 0x22619482d280db 0xa6204bc4070d35 0x1b410240cb876e) (w 0x10d41e6406d8402 0xb8429040f58762 0x119a0a2c3e9084e 0x81c0ed4167800e))) (q (q (w 0x69e1d883a882ff 0xf020dcc08703b9 0x24432941f38266 0x8143318148840b) (w 0x113426241498472 0xb7c1d142058716 0x12b4341425586d6 0x3d620480f484e3)) (q (w 0x87a140c4470989 0xfba10fc4090892 0x1ac413142998376 0xa020e1c1c305ca) (w 0xbcc01b42638716 0x1af403b805108da 0x88c2d54077818e 0x198c0aa80188503)))) (q (q (q (w 0x2a00cc2270c8a 0x5e201bc0370962 0xf6a0bcc5490a66 0x13d42ea42a58886) (w 0x3f403f80b08553 0x5ae249816a8587 0x12aa135c48f04d5 0x123c17e42d986f6)) (q (w 0x72620381c885bb 0xb201bc229006d 0x8fc102402d8446 0xb7e003838e840b) (w 0xc72171c20b0c49 0x13940bd42f38412 0x70e27281c282f7 0xb8a128c4a704a1))) (q (q (w 0x7a417941eb83d6 0x5ee19a817a85c7 0x4aa082c1050385 0x63c036412b828e) (w 0x51e20f84c480db 0x404130864d0111 0x342b6418f86de 0x4bc0f041c3800a)) (q (w 0x2540ad81dc825f 0xe1c1bc803684c3 0xd54001403780ee 0x8ae256822a80ef) (w 0x1afa0e3c4ad038d 0x23413742f3844a 0x171a17ac307004a 0x274072400f801e))))) (q (q (q (q (w 0xbd617a830881cb 0xbf61f183e50b75 0xbf42df83f50bd9 0xc2e259828885fb) (w 0x74a112c2250c59 0x1f4171431d8a7a 0xc7603e831c8643 0xc960dd851507dd)) (q (w 0xca62448401093d 0xd3e25d84bd0391 0x6da1acc3b307fd 0x38c06f8051009a) (w 0x38e0e685b681bf 0x17ca0dbc09b0ab9 0x7c40a54363839a 0x13fc2dc868c8297))) (q (q (w 0x3461b780d086d7 0x5d61f5813b02e9 0xe0a0e1c00b0385 0x8ec3304383847a) (w 0x81415f81c28717 0xe3e0e684da8387 0xe3a0fdc23d03f5 0x53c0ec42d185a2)) (q (w 0x96c34e82f0829f 0x96e07e82d10382 0xbba178c48d06d5 0x73417842ef86c2) (w 0x1234121818485e3 0xaca121c1cd0c1a 0x6de0ec81b70a5e 0xc942db85c90472)))) (q (q (q (w 0x17bc302803904f2 0x1234168828d0b72 0x73417886010206 0xa36279818484f3) (w 0x170409681cd04f2 0x90e0e6860d0486 0x7432c840d06b5 0xbc417b80af051a)) (q (w 0x7343068243039a 0x183c154868c803b 0x90e0e6860d08fa 0x16dc12d811d0bdd) (w 0x11f430782c90706 0x182c30682430b82 0x4b40e6839b003a 0x1094250411d839a))) (q (q (w 0x12d41b68505058a 0x1804305848d04b2 0x11441954243839a 0x12c13e84230312) (w 0x145c1e983f1080a 0xd7c008803b0052 0x3b4082808905f6 0x344069839d016a)) (q (w 0x17a42f9807f06de 0x15942988545039a 0x9542a485270a8e 0xb4412f854d0ad6) (w 0x46196810309ca 0x442db81fb0259 0x18340b882430c1e 0xb4412f85470c4e))))))))) (q (q (q (q (q (q (q (q (w 0x40c00e860b09ca 0x460e6811d0c02 0x15b2014c2830d19 0x76c2be81290046) (w 0xee11e852f03b2 0xd42a983bb0185 0x184c07480730902 0xdbc06880090586)) (q (w 0x17f401d85b700fe 0x11f430784ad0052 0x14c4306848d0b52 0x152429385470aca) (w 0x97c2a6856b04aa 0xcb408184e505a2 0x442e082f90bde 0x474300801d0c16))) (q (q (w 0x11dc0e6812d039a 0x460e681848013 0x175430084d1031d 0x7ec2db85ef0552) (w 0x16842e481bf0d1a 0x11c022860b0022 0x7d428e85c10c1a 0x2bc0e6800903e2)) (q (w 0x15b2004c2d104b2 0x6dc2e44011891e 0x24103860f0422 0x12b401d401d839a) (w 0x16a4306848d003a 0x22c22a401d839a 0x11dc00e40298136 0x1724016868c803b)))) (q (q (q (w 0x742db8009041e 0x260e6812d039a 0x6fc15783e304d1 0xde42ab401d85c2) (w 0xd61148036805b 0x1b201bc3590ad1 0x89404783ff0c5e 0x88c0ac8569006e)) (q (w 0xee0a880f4806f 0xa022c0e701d5 0x9ca023c1190216 0x1a22025c15b029a) (w 0xd2036c3510b4a 0x6f40ba4035811a 0x1fe19e859c80e7 0x482044c41f038d))) (q (q (w 0x242d940b5895a 0x163c0f340c38bf6 0x101c35540d1891a 0x404107826481a7) (w 0x44c0c681fe81cf 0x4cc0ee40e98452 0x3b6258830a81d7 0x183207ac0750405)) (q (w 0x7342fd85fd0caa 0xb041e041058012 0xc1a085c42d0332 0x14005826f04e6) (w 0x156208cc2bf001a 0x1a5208ec18b0832 0x32406f4121894e 0x4d409c861a81bf))))) (q (q (q (q (w 0x4d607f831c8253 0x1209cc1cd0c0d 0x5462ad828b053e 0x13dc27a81210005) (w 0xa141c4863e82eb 0x8a407480e08313 0x13e02780e48317 0x396080820b04c9)) (q (w 0x53c0a980750575 0x1d610d851f03b6 0x14a0a7c0a103ad 0xad401680c90042) (w 0xb620181228043 0x3a40c680d7033d 0x13dc26141238226 0x3a20c7c4ad0442))) (q (q (w 0xd0c06040d581aa 0x3ec14486308183 0x14a0ccc55b05b2 0x392029c1510192) (w 0x10e431940e58382 0xb4a0cfc23f0386 0x8020dbc4e50772 0xd3425141c3848a)) (q (w 0x1aac17e41c7891a 0x9ac2d441fb87ba 0xec408b402f805e 0xf5414b411782b2) (w 0x8061d7813883ff 0x4e2112c3d70271 0xfe409c422987f6 0x9561db81388487)))) (q (q (q (w 0x4e20b6c16d0271 0x146409c425b8cb6 0x9a62aa813884bf 0x4e2135c2930271) (w 0x164409c426f872a 0x6c60d8813884f3 0x4e205bc0b70271 0x5ac09c427d8cd6)) (q (w 0xa0e33c813882d7 0x4e2146c3b50271 0x32c09c429387fa 0x4e619481388197) (w 0x7ea068c3d501a1 0xb7422a41fb87aa 0x9d6017827304ea 0x57a008c02f0021))) (q (q (w 0xbc02e415f842a 0x856017828680bb 0x712127c02f049d 0xbc13941c5805e) (w 0xa1e01782b884e7 0xab214bc02f0555 0xbc0e542a9805e 0x936017824c8397)) (q (w 0x1a7a089c02f0225 0xbc17a42ab805e 0xde0178036855b 0x37a074c02f01d1) (w 0xbc02540df805e 0x11e01780468097 0x1d20c5c02f0315 0xbc0914075805e)))))) (q (q (q (q (q (w 0xbe01780d48247 0x180206ac1cd0c15 0xec404b42b3839a 0x8541014097886a) (w 0x85611686328407 0x14a06cc48f01b1 0x1382029c377056a 0x50c0ae42b9841e)) (q (w 0x8cc0ec86410046 0x66c062818a8287 0x19ca0aec1c5052e 0xa5c2e240ef81de) (w 0x42610e81090226 0x70a089c41f04d1 0x9720c8c1910962 0x7040f585b704a6))) (q (q (w 0x139416d8605027a 0xd34305850b0d4e 0x1834246829b0bba 0x130c21c833a8337) (w 0x16da0bbc3db02ee 0x81c10581ef00ca 0x107c272801c80cb 0x172402a84bf0c16)) (q (w 0x76256846f0712 0x139417185d50b81 0x71603e81030c1a 0xddc18081ad0529) (w 0xfc02a8403070a 0xec2e0403f891a 0xe140db82950382 0x112416a84bf06ce)))) (q (q (q (w 0xfc30581c50b92 0x40c256801d0b6e 0x19421983350c1a 0x66c2f784830c0a) (w 0x30c2d981cf0a3a 0xacc2f184790006 0xa241bb822a803b 0x120c302803b043e)) (q (w 0x183406181c10b82 0xcc4044845e8077 0x6dc13283670a96 0x134408186750076) (w 0xacc17085b3066a 0x183c279860b07c6 0x17c1c9403b8c1a 0x41c2fe827b0522))) (q (q (w 0xe441ae82b10102 0x744215842108a6 0x15ac241845f08ba 0x152c2a683970662) (w 0xabc0db80130a92 0xb841f1803b037e 0x11fc30784f30c16 0x17cc14d833503fe)) (q (w 0x17a42d381cf0a3a 0x40c06182f70c1a 0x178c00184790b66 0x4e00e84d10566) (w 0x18cc1c283770145 0x101c1a681c9099e 0x46201dc097050a 0x12e4223824705d6))))) (q (q (q (q (w 0xd341a780970076 0x141425681f90077 0x17bc00e81cf08b2 0x183400180c30026) (w 0x182a01fc4790bc6 0x30c246803f0af6 0x183400985ef0006 0x37a009c4790bc6)) (q (w 0x10e414a8455013a 0xe241028007006a 0x19d42db84ad042a 0x82410581ef006b) (w 0x740098207041a 0xc2f180c30c1a 0xd4032401388f2 0x834104820b03de))) (q (q (w 0x178c061860d040e 0x32a00ec4790006 0x181201ac60d091a 0x170409981410d8e) (w 0x172433f82e30d26 0xd417582ff033e 0x274046845504aa 0x73c28e8079095a)) (q (w 0x182c268848d0206 0xfe307860d09e6 0xec121817d02d5 0x183c0e781f900ab) (w 0x183c1c4861d095a 0xa3c10081b080bf 0x7e2032c2b5057a 0x12740be8065078e)))) (q (q (q (w 0xbb41868309069a 0x13cc246805f04ea 0x183c1c4861d095a 0xa0a02fc0c30c1a) (w 0x5f411281b10836 0xec12182010516 0x17c0fc803b89e6 0xe2401f861d095a)) (q (w 0x30c2d981cf0566 0x74009848d0006 0x11e42f1860f0c1a 0x170409e86a8807f) (w 0x17e2db807d016e 0x15401d863b04e9 0x183424680c3039e 0x17c30284ad0402))) (q (q (w 0x182c26885b30206 0xa5201dc60d09e6 0x941c28377051a 0x15619e826a804b) (w 0xe440bd827d0b81 0x9d402a85ef0632 0xba419e8035004a 0x13cc305803f0076)) (q (w 0xacc2d981cf0a3a 0x183424680030186 0x178c307801d0026 0x4f4286402588f2) (w 0xee1888104806b 0x13940e080390069 0x182c1ee85c10c0a 0x97c285813904b6))))))) (q (q (q (q (q (q (w 0xc0414140358206 0x8040d88435097e 0x116424186050486 0x17bc01a84ad091a) (w 0xa4c305403584f2 0x9e401d817d006a 0x73c28e860f004a 0xc06182b30b66)) (q (w 0x4c23c85e30c1a 0x4e23f8003803a 0x1adc25084f50005 0xd4c15940038cd2) (w 0x13a427c8012803b 0x961a382b28027 0xaca01ac4ef0565 0x454159403b89ea))) (q (q (w 0x1561a482b2807f 0xaca02fc4f90565 0xdfc159406586aa 0x2261a582b28103) (w 0xaca046c4ff0565 0xdf4159409d8702 0x32e1d282b28147 0xaca06fc3750565)) (q (w 0x46c1594105821e 0x4561d682b2821f 0xaca08cc3a70565 0xe6c283411b8756) (w 0x4e61cd838c8267 0x4a0a0c39b0a09 0x164023401389f6 0x16607880ee808f)))) (q (q (q (w 0x512001c4b50005 0x8440a540ef89ca 0x5161c4819881e3 0x82072c1e901c9) (w 0x514029402186f2 0x51604084c280a7 0x1ae08d806b0231 0x6e208dc0550cb1)) (q (w 0x242e1414b82aa 0x1c234416b8b56 0x5ac045809b0012 0x2440b581670122) (w 0x57a045c08b0136 0x7b40de81370a6a 0x26e11981d88123 0x4a20afc3630561))) (q (q (w 0x13940c0412986c6 0x41e083815e82cf 0x12b42ad82630015 0x5ae24085fa82bf) (w 0x5ee302847b0591 0xc3c13b81f303b9 0x195c04c8351097a 0x15dc2b884810bf6)) (q (w 0x109c0bd814101de 0x17bc12c860b07d2 0x13cc12e41418c0a 0x506302814102f7) (w 0xa52048c07d0121 0x18cc22184310042 0x27c0ef84ad0882 0x11dc2fd860b047a))))) (q (q (q (q (w 0x8630684790ba6 0x11e426082330ba5 0x182c2b084ad0876 0x37c14a417d8bc6) (w 0x37c30840a38146 0x12b41c540df85d6 0x132426381e48333 0x17206cc5fb01b2)) (q (w 0x4320cdc105021e 0x84c35640d981b2 0x99c02c8296821b 0x1661228223049a) (w 0x99a06cc0d90bf5 0x4140878297049e 0x17ec08f85d6820b 0x47e04084be821f))) (q (q (w 0x5600b801503a5 0x183a00bc0430795 0x18340b884730032 0x5c1e740198812) (w 0x55413084550766 0x5e00c82f70296 0x55400b81d50bf5 0x1b200cc40b002f)) (q (w 0x54c00c860d091a 0x5c04c82ab03aa 0x6400b84448033 0x6623185fc802f) (w 0x10e060804701b9 0x11e113865d0c89 0x199c2f8814f08a9 0x59403a406d8c8e)))) (q (q (q (w 0x86c2a081c303c2 0x11942e64075848a 0x2da03ac5e300ea 0x2de31e849907be) (w 0x152408682410cdd 0x2de26b81f5016e 0x16dc05b83270031 0x23c13a8163013e)) (q (w 0x242fd81dd0142 0x6603a80170b66 0x9d400c80b90c19 0x17ec0ee80a1011e) (w 0x1d400b85b30012 0x4ac24681828033 0x23c13a80190c0a 0x17ec03681dd0142))) (q (q (w 0x5c2d980750012 0x640aa866c8033 0x64023860e8033 0x16cc03a80090bf6) (w 0x8842f14017802e 0x11e1bd83568033 0x14942e9801304e2 0x1302009c047095a)) (q (w 0x4c21884ad045a 0x4c27980208027 0x5840f3401388b2 0x1b603c802183ba) (w 0x152429385330c96 0x7c401c848d01ce 0x1d600b85c10376 0x9942a485330041)))))) (q (q (q (q (q (w 0x5c2e081f1091a 0x1d42db809f02fe 0x17040dd80390206 0xc1435a4021802e) (w 0x8ec2628341022e 0x115203ac4ad0892 0xb2c02782ad05da 0x16da027c23900aa)) (q (w 0x40c08085b30292 0x16c29b8454816f 0x2e6111805b8cc6 0x3f42db809d009d) (w 0x2dc05c85b30186 0x12b40bb404f81f2 0x17ec0d086b6816f 0x2e6307848d038e))) (q (q (w 0x3061c383790529 0x3042fd80470309 0x37621985d28183 0x115414a8157089a) (w 0x35c06380c90212 0x87416f80e90246 0x35e060815d000e 0x634163806f00b9)) (q (w 0x8c0ce801b0346 0x38406380c508aa 0x80a003c00700a2 0x12cc064818b009a) (w 0x35c0178007052a 0x64410e80c102ba 0x11d43064007843a 0x148c1f080848037)))) (q (q (q (w 0x1b3a011c0710056 0x14bc014845502b6 0x13640c040298c6e 0xbac17480f28057) (w 0x2040fe81150232 0xbbc035402f80aa 0xb1c17482d700ae 0x20401784bf03fa)) (q (w 0xb24256816b00aa 0x136307829b077a 0x17ec01081410b65 0xef411d85c90902) (w 0x174c2a184d10536 0x146c2d940218906 0x17ec2c086570732 0x14624080ef0276))) (q (q (w 0x11406683130045 0x2cc09f852d0742 0x15ac29c82650c96 0x153c2898399072e) (w 0xfa42c085790afe 0xcd401c81c105c2 0x1e4075402383e2 0x144c1cc864b0a36)) (q (w 0x14a418985fc808b 0x9dc1df836700fe 0x14b415186c30742 0x117c022855f0ade) (w 0xe419a81f10046 0xfa417b86570b66 0x172402781c105c2 0x30a011c5d300a2))))) (q (q (q (q (w 0x1442e4802300b6 0x134424180210ba6 0x86279860b0a86 0x5c011c4830ba5) (w 0xa010c0210b82 0x118425f4045893a 0xec017804d0a16 0x12b4040829b077a)) (q (w 0xb22017c0550c1e 0x542010c60f0042 0x137c306404d8142 0x92c307404f8c16) (w 0x13dc25140518c1a 0x1760e685d280af 0x123404c835100c5 0x1ae26d80638222))) (q (q (w 0x1ac2fd80a70921 0x102035c0630c1a 0x118c02181af01ee 0xba40ff83190d32) (w 0x10619f80cf092a 0x128a021c1cd0b91 0x9c04d406f80aa 0x168a038c4ad0466)) (q (w 0x10d410a407f880e 0x9406f40858962 0xa141148282804b 0x11624d80448133) (w 0x9ca04dc389031d 0xa7c186815f001a 0x2861c481510ab6 0x27c05083c90c59)))) (q (q (q (w 0x286256863304c6 0x61a053c2510c19 0x26c12440b38952 0x29c2ef409b821e) (w 0x4ba04dc10f0136 0xadc25681c3048a 0xbcc23c85ca814f 0x26e04d810f014e)) (q (w 0xe242ad82510369 0x113c20e81c2814f 0x29c25684fb0c66 0x94c124809b021e) (w 0x2fa04dc22d021e 0x82053c0bd062a 0xe8205ec60909da 0x51205fc3a306ba))) (q (q (w 0x41c13d40c1844e 0x8c30240c584da 0x32611a8042818f 0x6da066c2a90085) (w 0xcd40f881030382 0x35e00485b0819f 0x10a06fc34d0689 0x3ec02140e18b0a)) (q (w 0x3ae08b804281d3 0x16ca079c5950085 0x56402140f7839a 0x3ee01d865881f3) (w 0x10a083c1bd0b2d 0x6f402141098476 0x43620f844908b6 0xa9c033801f0091)))))))) (q (q (q (q (q (q (q (w 0x24c08a830f0176 0x29a00fc089013a 0x12b41e840498b36 0x2260b6819a80cf) (w 0x10a053c2230085 0x55c02140bb845e 0x4462248042821f 0x10a08ac23f0085)) (q (w 0x93402141178396 0x48e23780428233 0x10a095c3170085 0x14dc0214037806e) (w 0x5060ca8142825f 0x10a03ac0750085 0xa94021405980b2 0x2de05b80428287))) (q (q (w 0x10a02dc05b0085 0x1c02141458332 0x4160828042800f 0x10a04dc1950135) (w 0x3ac051404380ce 0x11ec30280ed060e 0x19e23685fb00aa 0x27404f80550611)) (q (w 0x19c01b866c813b 0x123401d860f0bf6 0xbdc02d80c2806f 0xb342f180a7006e) (w 0x128c03280c2806f 0x79a033c48d00de 0x4bc08c80d10112 0x5c24685e30176)))) (q (q (q (w 0x178a01bc03700ce 0x41408b408980ce 0x28e01b80350176 0x3e424080d70bb5) (w 0x128c06c806503b2 0xdc01a848700de 0x4ba01ac0a70146 0x1413a4037814e)) (q (w 0x43c13a40058016 0x29c0ec812f0c8e 0x1b0c2ba86388017 0x42423e85e08147) (w 0x35e05381da8177 0x115a053c0a703b1 0x254005803708fa 0x29a01bc0d7010e))) (q (q (w 0x21c01b800f801e 0x139c031403781ae 0x3d40524037806e 0x76408784af04ae) (w 0x2c2eb81930176 0x34408940a581ae 0x17dc31380f9096e 0x84c0d5847b0a8e)) (q (w 0x5cc18d85b506e6 0xd400485f90b7a 0x4205dc0d70016 0x12bc12b810f01ea) (w 0x22c18d8281014e 0x38405280bb0b5e 0x13c427384ed01aa 0xdc26880d70016))))) (q (q (q (q (w 0x2962c185e28023 0x2c01b80110186 0x4423e80d88023 0x2407b40378016) (w 0x29e005801101b2 0xb3c09082870271 0x2c01a810901e6 0x16c06b8087012a)) (q (w 0x29c043800f0212 0x36406b808b006e 0x2e124800b0022 0x2e005801100b1) (w 0x48a007c4d901a9 0x12008c2f70136 0x8240954005801a 0x179c2fd400d840e))) (q (q (w 0x7340bd4035839a 0xdc3468034806f 0x129201ac1cd0c0a 0xb401a403780ee) (w 0xb42468036805b 0xb60e680350806 0x149c299806d0c71 0xe407881bb0a92)) (q (w 0x123400b85c103e2 0x11fc02e40358206 0x30c2bd85ef006a 0x23420184110c1e) (w 0xb42d9848d0b72 0x2c06e4035839a 0x12342018411006a 0x173c05e4035839a)))) (q (q (q (w 0x17bc22c8623002e 0x123401680c30af6 0xde0e680350c0a 0x11fc30780210285) (w 0xe414c800b00ba 0x14cc01b85c103e2 0x15ec2f785b30a92 0x1814246802d0186)) (q (w 0x4d2010c1cd006a 0x16cc0f8813d001a 0x73400985b7005a 0x6ec107848a801b) (w 0x3402e800b0d0a 0x4c08183350b6e 0x7c4307802f095a 0xd430285b30072))) (q (q (w 0xb4061857b0bde 0x181423d81cd091a 0x3601081cd006a 0x73400680370b81) (w 0x342e68248801b 0x4c307400d891a 0x74c09b80068043 0xb60068344800f)) (q (w 0xbe2fd800d09b5 0xbc02f84ad0181 0x1834248802d0ba6 0x1ec058402f801a) (w 0x3400d40358152 0xfdc04c85ee8037 0x83c0dd86b907ce 0x5f421d85b70bf6)))))) (q (q (q (q (q (w 0x7dc22c801308ee 0xbc19b80170b82 0x6c302800d0c1a 0x4a2009c02d0ba6) (w 0x4c248401b80f6 0x102a009c00d0c1a 0x174c009860f00ea 0x11cc006860d005a)) (q (w 0x11dc006860d0bf6 0xa8a009c00d0c1a 0x38a016c2e10666 0x27c0b5402f865e) (w 0x8c40148605005e 0x13dc12e402981c6 0x120418180d8805f 0x11ec3078233016a))) (q (q (w 0x964246802f0946 0x1c4250402f8c1a 0x8642b34037891a 0x17bc01b860f0852) (w 0x2c24684a1080e 0x17ea01bc00d0c16 0x17bc203847d0b46 0x16621482190ace)) (q (w 0x181401b84f70c1e 0x182c005848d005e 0xbe014860d001a 0x182c005848d00b1) (w 0x9c0eb4037801a 0x8cc2a186b7095a 0x96424680370c1e 0x11ec0a0860e804f)))) (q (q (q (w 0xa401780270c0a 0x18340058017091a 0x49c20b811c804f 0x41c0cb80ad034a) (w 0x4fc08583c100e6 0x4ec1f5842701de 0x15c429d820f0012 0xcc42a485330a8e)) (q (w 0x7c427280e70a96 0x108400d4029837a 0x1a9428d80bf06e2 0xb84067833502ce) (w 0x181403f85ef07ea 0x14cc198856b0052 0x15242a5854d0a4e 0x17a42d3820f01ce))) (q (q (w 0x139400581bd091a 0x30c306800d0c16 0x5c2e081f1015e 0x6e01385e30206) (w 0xaa014c23d0141 0x183c21480f10352 0x1fc2f783f50052 0x3430581bd091a)) (q (w 0xae00580170b82 0x181423d859f0c1d 0x6c071809f0056 0x183401385e30186) (w 0xec037401b815e 0x2bc061825d091a 0x5aa013c60d0036 0x1234013806100de))))) (q (q (q (q (w 0x772013c01b0c1a 0x27c04e82ed0096 0x13440bc81e28057 0x17bc1fa80390cb2) (w 0x3430581bd091a 0x15400b85c103e2 0xac071800b041e 0x294061807f014a)) (q (w 0x2bc00d80270c0a 0x16ca005c60d091a 0x2e306800b00c6 0x2a00dc60508ea) (w 0xd0423540278922 0x12b411981b30166 0x12015c00b0036 0x111c21a8339004a))) (q (q (w 0x9fc07e811f0572 0x242fd802901c6 0x12b40a2802b0bc6 0x4c30583f30036) (w 0x2c00b85c10b66 0xc9c06d85fc804b 0x38c07e82b90672 0x17ec03a80810052)) (q (w 0x125c2f181330012 0x4c30583f30036 0x2c00b85c10b66 0x4940004029804a) (w 0x23c29584550156 0xd4309829f00f2 0x17f4026829505ca 0x36c223810d08be)))) (q (q (q (w 0x169c2ad84c5028e 0xcc428984ad0bd2 0xe640de85730b12 0x15ac07f86150b1a) (w 0x13f419b84990b16 0x5c2e083f303ee 0x182c01284d10016 0x28407185b30026)) (q (w 0xa14014823300ea 0x23c32040018036 0x69c0a6815b08aa 0xa414280010682) (w 0x105406240018036 0x1664016836908be 0x17bc01c82e705c2 0x15cc07f86150002))) (q (q (w 0x1d405081bd01c6 0x8cc00d83bd0bf6 0x15ac1b2858d0732 0x12642c483310b16) (w 0x7dc01484fd066e 0x16cc009860b07e6 0x9426880170b82 0x1ac00584770016)) (q (w 0x2e3688001804e 0x31a00bc0010045 0x4098401b8002 0x9608082e28047) (w 0x12b426180b30681 0xe7c1c88032804f 0x25c2f782e105a6 0x15ac08083670682))))))) (q (q (q (q (q (w 0x3430580e50a9a 0x16ca014c0010ba6 0xa40ba80e90642 0x9c2a182c90202) (w 0x12d400d84ad0046 0x10cc30680010ba6 0x1962013c0010ba6 0x4018402b80c2)) (q (w 0x17bc08881c8805b 0x1f43528169005f 0xc600085d303d2 0xa7420a80150189) (w 0xc8c0fd82e102ce 0x17bc2fe85990522 0x16cc13780d30082 0x149c1cb83310062))) (q (q (w 0x151c2a4854b0c32 0x3ec072837106d2 0x7a4246817105ee 0x182c0e080010ba6) (w 0x8c1de8367001a 0x563068027040e 0x16cc088813703d5 0x540228077097e)) (q (w 0x96400085d3095a 0x1834006860b0382 0x174c30781f906ce 0xc8c2fe40158002) (w 0x17bc0808041036e 0x9bc06982c90046 0x174c0f4848d0946 0x3430581c10002)))) (q (q (q (w 0x81c00b8605002a 0xba011c60d004e 0x3ec01280290146 0x16cc061807d01fa) (w 0x183c006860b0046 0x5400085d303d2 0x8e30680170c0a 0x15406f81b70bdd)) (q (w 0x1dc2d980c301fa 0x70400a8023063e 0x42e9825903d2 0x81c306800d0c16) (w 0x2442f74015804e 0x182c00085d30172 0x5400c4023801a 0x2c013802d0c1e))) (q (q (w 0x174c05283448017 0x409640158002 0x128c11681748033 0x11d4306848d00ee) (w 0x17ec1c4801504b2 0x9600580e30032 0x24c03b804907b1 0x9430283450312)) (q (w 0x42e9825902e2 0x38c00c85fb002a 0x42e984330016 0x9e000803c804b) (w 0x454256838901d1 0x174c00485fb0866 0x174c0fc80e30002 0x9040b740298002))))) (q (q (q (q (w 0x1402985ad00f2 0x21410a822d088e 0x16cc00485fb095a 0x181421980010ba6) (w 0x942d98029002e 0x174c00580e3002a 0x139403340058002 0x11e4306800d0c16)) (q (w 0x2626880010ba6 0x134425a80230689 0x31a005c0010ba6 0x123400ac01d0d4e) (w 0x2c3078051001e 0x4c30580910bde 0x178c26880010ba6 0x194015400b8012))) (q (q (w 0x11643078051001e 0x12340328056802f 0x7600085d3068a 0x5c00e8583009d) (w 0x178c00585b308b2 0x34013400b8012 0x17ea005c00b0c16 0x13440b88019003e)) (q (w 0x38c00485e3007e 0x46c02840178016 0x17ba00cc4d10022 0x14fc2888551002a) (w 0x85c0288007091a 0x174c0f6813709a2 0x4c30581bd0002 0x1c11b82a0800f)))) (q (q (q (w 0x20c2f1803f09a2 0x38c00980190bf6 0x5c2d980090016 0x1812003c0010ba6) (w 0x130c0b58047086a 0x8dc25680110982 0x4c30584d90c1e 0x38c00485e309a2)) (q (w 0x10da004c0070016 0x134400085d30bce 0x82004c0090b66 0x24306804f09aa) (w 0x1e00580e3000e 0x32402180b70889 0x182c30784e50bc6 0x1344013800d001e))) (q (q (w 0x32c2614009800e 0x2240648057019a 0x2400384d1095a 0x17340344007891a) (w 0x3424680070c1e 0x1400085d3068a 0x1e00080dc800b 0xd12001c4090005)) (q (w 0x2600085d3091a 0x174c0048003004d 0x6c00285c10002 0xe2478001800e) (w 0xc0f282570001 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2039369 : (runProg 5 (evenMask 217) (s2039369,get4 s2039369 0) p2039369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h75 h89 h91 h92 h93
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2039369 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u93 (R Z1495 u89 89) 93),Z2682,(R Z4152 u63 63)⟩,⟨Z454,Z1749,(R u58 (R u57 Z2954 57) 58),Z454⟩,⟨Z774,Z2154,Z3308,Z774⟩,⟨Z1006,Z2368,Z3832,Z1006⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1530 93),Z2757,(R u65 Z67 65)⟩,⟨Z486,Z1843,(R (R Z3100 u92 92) u122 122),Z486⟩,⟨Z808,Z2224,Z3413,Z808⟩,⟨Z1127,Z2460,Z3920,Z1127⟩⟩,⟨⟨Z185,Z1553,Z2793,Z185⟩,⟨(R (R Z597 u75 75) u92 92),(R u37 Z1912 37),(R Z3206 u122 122),(R (R Z597 u75 75) u92 92)⟩,⟨Z882,Z2257,Z3610,Z882⟩,⟨Z1200,(R Z2564 u49 49),(R Z3998 u63 63),Z1200⟩⟩,⟨⟨(R u71 Z362 71),Z1630,Z2897,(R u71 Z362 71)⟩,⟨Z702,Z2028,Z3282,Z702⟩,⟨Z917,(R u101 Z2313 101),Z3663,Z917⟩,⟨(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),Z2652,Z4077,(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1511,Z2688,Z4163⟩,⟨Z470,Z1755,(R u121 Z3027 121),Z470⟩,⟨Z787,(R Z2166 u122 122),Z3319,Z787⟩,⟨Z1027,Z2374,Z3862,Z1027⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1534 93),Z2768,(R u7 (R u1 Z89 1) 7)⟩,⟨Z497,Z1860,(R u121 Z3136 121),Z497⟩,⟨(R u65 Z840 65),Z2234,Z3436,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),Z2483,(R Z3938 u63 63),(R u71 Z1167 71)⟩⟩,⟨⟨Z190,(R u93 Z1582 93),Z2797,Z190⟩,⟨(R u93 Z635 93),(R u101 Z1936 101),Z3257,(R u93 Z635 93)⟩,⟨Z895,Z2261,Z3616,Z895⟩,⟨Z1220,Z2586,(R Z4016 u63 63),Z1220⟩⟩,⟨⟨(R u71 Z368 71),(R Z1655 u92 92),(R u121 Z2937 121),(R u71 Z368 71)⟩,⟨(R u7 Z720 7),(R u121 Z2093 121),Z3292,(R u7 Z720 7)⟩,⟨(R u91 Z954 91),Z2333,Z3760,(R u91 Z954 91)⟩,⟨Z1405,Z2659,(R Z4101 u63 63),Z1405⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1515,Z2693,(R u1 Z36 1)⟩,⟨Z478,Z1773,(R u121 Z3039 121),Z478⟩,⟨Z795,Z2170,Z3335,Z795⟩,⟨(R u93 Z1058 93),Z2382,Z3868,(R u93 Z1058 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1538,Z2781,(R u71 (R u65 Z127 65) 71)⟩,⟨Z569,(R u37 (R Z1888 u5 5) 37),(R u121 (R u93 Z3149 93) 121),Z569⟩,⟨(R Z859 u89 89),Z2239,Z3452,(R Z859 u89 89)⟩,⟨(R u71 Z1174 71),(R u121 Z2519 121),Z3954,(R u71 Z1174 71)⟩⟩,⟨⟨Z293,Z1589,Z2810,Z293⟩,⟨Z675,(R u101 Z1940 101),Z3264,Z675⟩,⟨Z903,Z2265,Z3620,Z903⟩,⟨Z1305,(R Z2592 u122 122),Z4032,Z1305⟩⟩,⟨⟨(R u1 Z389 1),(R u101 (R u65 Z1698 65) 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u1 Z389 1)⟩,⟨(R u71 Z739 71),(R u121 Z2106 121),Z3297,(R u71 Z739 71)⟩,⟨Z970,Z2344,Z3776,Z970⟩,⟨Z1411,Z2664,Z4129,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1520,(R (R Z2722 u49 49) u61 61),(R u65 Z62 65)⟩,⟨Z482,Z1817,(R Z3077 u59 59),Z482⟩,⟨Z802,(R Z2219 u75 75),Z3373,Z802⟩,⟨Z1102,Z2434,Z3896,Z1102⟩⟩,⟨⟨Z161,Z1543,Z2788,Z161⟩,⟨(R (R Z593 u75 75) u92 92),(R u101 Z1898 101),Z3198,(R (R Z593 u75 75) u92 92)⟩,⟨Z876,Z2243,Z3525,Z876⟩,⟨Z1189,(R u121 Z2532 121),Z3986,Z1189⟩⟩,⟨⟨(R u71 Z321 71),Z1606,Z2859,(R u71 Z321 71)⟩,⟨Z681,(R u101 (R u71 Z1997 71) 101),Z3278,Z681⟩,⟨Z908,Z2270,Z3641,Z908⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2644,Z4072,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z440,Z1726,(R u58 (R u57 Z2950 57) 58),Z440⟩,⟨Z758,Z2135,Z3304,Z758⟩,⟨Z995,Z2362,Z3828,Z995⟩,⟨(R u93 Z1475 93),Z2675,Z4138,(R u93 Z1475 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u93 (R Z1496 u89 89) 93),Z2684,Z4156⟩,⟨Z456,Z1750,(R u58 (R u57 Z2955 57) 58),Z456⟩,⟨Z777,Z2156,Z3309,Z777⟩,⟨Z1012,Z2371,Z3854,Z1012⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1531 93),Z2760,(R u65 Z69 65)⟩,⟨Z487,Z1844,(R (R Z3101 u92 92) u122 122),Z487⟩,⟨Z810,Z2228,Z3424,Z810⟩,⟨Z1128,Z2461,Z3922,Z1128⟩⟩,⟨⟨Z187,(R (R (R Z1579 u27 27) u29 29) u63 63),Z2794,Z187⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 Z1932 101),(R Z3207 u122 122),(R (R Z625 u5 5) u29 29)⟩,⟨Z891,Z2258,Z3613,Z891⟩,⟨Z1202,Z2579,Z4002,Z1202⟩⟩,⟨⟨(R u71 Z365 71),Z1631,Z2908,(R u71 Z365 71)⟩,⟨Z703,Z2029,Z3283,Z703⟩,⟨(R u91 Z945 91),(R u101 Z2320 101),Z3665,(R u91 Z945 91)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2653,(R Z4078 u63 63),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1512,Z2689,(R Z4164 u63 63)⟩,⟨Z472,Z1758,(R u121 Z3028 121),Z472⟩,⟨Z790,(R Z2167 u122 122),Z3321,Z790⟩,⟨(R (R Z1049 u5 5) u29 29),Z2375,Z3863,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u93 Z1535 93),Z2769,(R u7 (R u1 Z99 1) 7)⟩,⟨Z500,Z1864,(R u121 Z3137 121),Z500⟩,⟨(R u65 Z843 65),Z2235,Z3437,(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),Z2484,Z3941,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1584 91),Z2798,(R Z270 u5 5)⟩,⟨(R Z647 u69 69),(R u101 Z1937 101),Z3259,(R Z647 u69 69)⟩,⟨Z897,Z2262,Z3617,Z897⟩,⟨Z1222,(R Z2588 u122 122),Z4019,Z1222⟩⟩,⟨⟨(R u71 Z369 71),(R Z1658 u92 92),(R u121 Z2939 121),(R u71 Z369 71)⟩,⟨(R u7 Z722 7),(R u121 Z2096 121),Z3294,(R u7 Z722 7)⟩,⟨(R u91 Z958 91),Z2340,Z3762,(R u91 Z958 91)⟩,⟨Z1406,Z2660,(R Z4102 u63 63),Z1406⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1516,Z2696,(R u1 Z38 1)⟩,⟨Z479,Z1799,(R u121 (R u91 Z3040 91) 121),Z479⟩,⟨Z798,Z2188,Z3339,Z798⟩,⟨(R Z1072 u69 69),Z2383,Z3874,(R Z1072 u69 69)⟩⟩,⟨⟨Z141,Z1539,Z2783,Z141⟩,⟨Z571,(R u101 Z1890 101),(R u121 (R u93 Z3150 93) 121),Z571⟩,⟨Z864,Z2240,Z3510,Z864⟩,⟨(R u71 Z1175 71),(R u121 Z2523 121),(R Z3959 u63 63),(R u71 Z1175 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u93 (R u91 Z1590 91) 93),Z2813,(R Z296 u69 69)⟩,⟨Z678,(R u37 (R u7 Z1973 7) 37),Z3275,Z678⟩,⟨Z904,Z2266,Z3632,Z904⟩,⟨(R Z1309 u25 25),(R Z2593 u122 122),(R Z4033 u63 63),(R Z1309 u25 25)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 (R u65 Z1703 65) 101),(R u58 (R u57 Z2947 57) 58),(R u1 Z398 1)⟩,⟨(R u71 Z740 71),(R u121 Z2109 121),Z3301,(R u71 Z740 71)⟩,⟨Z991,Z2345,Z3801,Z991⟩,⟨Z1412,Z2665,(R Z4130 u63 63),Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u93 Z1527 93),(R u101 Z2729 101),(R u65 Z63 65)⟩,⟨Z483,Z1818,Z3084,Z483⟩,⟨Z804,(R Z2220 u75 75),Z3382,Z804⟩,⟨Z1105,Z2435,Z3900,Z1105⟩⟩,⟨⟨Z164,Z1544,Z2790,Z164⟩,⟨(R Z594 u75 75),(R u101 Z1899 101),Z3199,(R Z594 u75 75)⟩,⟨Z877,Z2251,Z3528,Z877⟩,⟨Z1193,Z2537,Z3987,Z1193⟩⟩,⟨⟨(R u71 Z330 71),Z1627,Z2881,(R u71 Z330 71)⟩,⟨Z685,(R u101 (R u71 Z1999 71) 101),Z3279,Z685⟩,⟨Z910,Z2271,Z3654,Z910⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2646,Z4073,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z441,Z1734,(R u58 (R u57 Z2951 57) 58),Z441⟩,⟨Z764,(R Z2139 u41 41),Z3305,Z764⟩,⟨Z996,Z2365,Z3829,Z996⟩,⟨(R u93 Z1477 93),Z2676,(R Z4139 u63 63),(R u93 Z1477 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u93 (R Z1498 u89 89) 93),Z2685,(R Z4157 u63 63)⟩,⟨Z465,Z1752,(R u58 (R u57 Z2956 57) 58),Z465⟩,⟨Z778,Z2161,Z3314,Z778⟩,⟨(R Z1018 u92 92),Z2372,Z3860,(R Z1018 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1532 93),Z2764,(R u65 Z70 65)⟩,⟨Z488,Z1848,(R (R Z3102 u92 92) u122 122),Z488⟩,⟨Z811,Z2229,Z3433,Z811⟩,⟨(R u7 Z1148 7),Z2474,Z3936,(R u7 Z1148 7)⟩⟩,⟨⟨Z188,(R u93 (R u91 Z1580 91) 93),Z2795,Z188⟩,⟨(R u93 Z628 93),(R u101 Z1933 101),(R Z3209 u122 122),(R u93 Z628 93)⟩,⟨Z892,Z2259,Z3614,Z892⟩,⟨Z1210,Z2580,Z4008,Z1210⟩⟩,⟨⟨(R u71 Z366 71),Z1632,(R u121 Z2935 121),(R u71 Z366 71)⟩,⟨Z704,Z2031,Z3284,Z704⟩,⟨(R u91 Z948 91),Z2325,Z3708,(R u91 Z948 91)⟩,⟨(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92),Z2654,Z4086,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1513,Z2690,(R Z4166 u63 63)⟩,⟨Z473,Z1760,(R u121 (R u91 Z3029 91) 121),Z473⟩,⟨Z791,(R Z2168 u122 122),Z3322,Z791⟩,⟨(R u93 Z1051 93),Z2377,Z3864,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u93 Z1536 93),Z2772,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z519 u27 27),Z1866,(R u121 (R u93 Z3138 93) 121),(R Z519 u27 27)⟩,⟨(R u65 Z847 65),Z2236,Z3439,(R u65 Z847 65)⟩,⟨(R u71 Z1171 71),Z2487,Z3947,(R u71 Z1171 71)⟩⟩,⟨⟨Z287,(R u91 Z1585 91),Z2799,Z287⟩,⟨Z664,(R u101 Z1938 101),Z3260,Z664⟩,⟨Z899,Z2263,Z3618,Z899⟩,⟨Z1224,(R Z2589 u122 122),Z4025,Z1224⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),(R u71 Z370 71)⟩,⟨(R u7 Z723 7),(R u121 Z2100 121),Z3295,(R u7 Z723 7)⟩,⟨(R u91 Z961 91),Z2341,Z3763,(R u91 Z961 91)⟩,⟨Z1408,Z2662,Z4109,Z1408⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1517,(R u37 Z2703 37),(R u1 Z44 1)⟩,⟨Z480,Z1813,(R u121 (R u91 Z3041 91) 121),Z480⟩,⟨Z800,Z2217,Z3351,Z800⟩,⟨Z1076,Z2389,Z3875,Z1076⟩⟩,⟨⟨Z155,Z1541,Z2784,Z155⟩,⟨Z572,(R u101 Z1891 101),Z3158,Z572⟩,⟨Z865,Z2241,Z3512,Z865⟩,⟨Z1182,(R u121 Z2525 121),Z3971,Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u93 (R u91 Z1591 91) 93),Z2856,(R u7 (R Z317 u5 5) 7)⟩,⟨Z679,(R u37 (R u7 Z1974 7) 37),Z3276,Z679⟩,⟨Z905,Z2268,Z3633,Z905⟩,⟨Z1331,Z2594,Z4066,Z1331⟩⟩,⟨⟨(R u65 Z418 65),(R u101 (R u65 Z1704 65) 101),(R u58 (R u57 Z2948 57) 58),(R u65 Z418 65)⟩,⟨(R u71 Z745 71),Z2112,Z3302,(R u71 Z745 71)⟩,⟨Z992,Z2356,Z3823,Z992⟩,⟨Z1413,Z2666,(R Z4131 u63 63),Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u93 Z1528 93),(R u101 Z2736 101),(R u65 Z64 65)⟩,⟨Z484,Z1839,Z3095,Z484⟩,⟨Z805,(R Z2221 u75 75),Z3384,Z805⟩,⟨Z1123,Z2458,Z3910,Z1123⟩⟩,⟨⟨Z181,Z1545,Z2791,Z181⟩,⟨(R (R Z595 u75 75) u92 92),(R u101 Z1901 101),Z3200,(R (R Z595 u75 75) u92 92)⟩,⟨Z879,Z2252,Z3564,Z879⟩,⟨Z1195,Z2541,Z3990,Z1195⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1628,Z2884,(R u71 (R Z333 u69 69) 71)⟩,⟨Z694,(R u101 (R u71 Z2000 71) 101),Z3280,Z694⟩,⟨Z913,(R u37 Z2278 37),Z3658,Z913⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2647,Z4075,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z452,Z1735,(R u58 (R u57 Z2952 57) 58),Z452⟩,⟨Z770,Z2148,Z3306,Z770⟩,⟨Z997,Z2366,Z3830,Z997⟩,⟨(R u93 Z1489 93),Z2678,(R Z4146 u63 63),(R u93 Z1489 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1500,Z2687,(R Z4161 u63 63)⟩,⟨Z469,Z1754,(R u121 Z3026 121),Z469⟩,⟨Z785,(R Z2164 u122 122),Z3315,Z785⟩,⟨(R Z1020 u92 92),Z2373,Z3861,(R Z1020 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1533 93),Z2766,(R u65 Z71 65)⟩,⟨Z491,Z1857,(R u121 Z3132 121),Z491⟩,⟨(R u1 Z823 1),Z2233,Z3434,(R u1 Z823 1)⟩,⟨(R u71 Z1163 71),Z2482,(R Z3937 u63 63),(R u71 Z1163 71)⟩⟩,⟨⟨Z189,(R u93 Z1581 93),Z2796,Z189⟩,⟨(R u93 Z631 93),(R u101 Z1934 101),Z3254,(R u93 Z631 93)⟩,⟨Z894,Z2260,Z3615,Z894⟩,⟨Z1212,Z2583,Z4015,Z1212⟩⟩,⟨⟨(R u71 Z367 71),(R Z1654 u92 92),(R u121 Z2936 121),(R u71 Z367 71)⟩,⟨(R u7 Z713 7),Z2060,Z3291,(R u7 Z713 7)⟩,⟨(R u91 Z952 91),Z2329,Z3759,(R u91 Z952 91)⟩,⟨(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92),Z2656,Z4100,(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1514,Z2691,(R Z4167 u63 63)⟩,⟨Z476,Z1761,(R u121 (R u91 Z3038 91) 121),Z476⟩,⟨Z794,(R Z2169 u122 122),Z3333,Z794⟩,⟨(R u93 Z1054 93),Z2379,Z3866,(R u93 Z1054 93)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1537,Z2780,(R u71 (R u65 Z126 65) 71)⟩,⟨Z546,Z1870,(R u121 (R u93 Z3144 93) 121),Z546⟩,⟨(R u65 Z849 65),Z2238,Z3441,(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),(R u121 Z2516 121),Z3951,(R u71 Z1172 71)⟩⟩,⟨⟨Z290,Z1588,Z2802,Z290⟩,⟨Z671,(R u101 Z1939 101),Z3263,Z671⟩,⟨Z901,Z2264,Z3619,Z901⟩,⟨Z1288,(R Z2591 u122 122),Z4028,Z1288⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z386⟩,⟨(R u71 Z733 71),(R u121 Z2102 121),Z3296,(R u71 Z733 71)⟩,⟨Z966,Z2342,Z3764,Z966⟩,⟨Z1410,Z2663,(R Z4113 u63 63),Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1518,(R u37 Z2716 37),(R u1 Z45 1)⟩,⟨Z481,Z1814,Z3052,Z481⟩,⟨Z801,(R Z2218 u75 75),Z3352,Z801⟩,⟨Z1098,Z2432,Z3881,Z1098⟩⟩,⟨⟨Z160,Z1542,Z2786,Z160⟩,⟨Z583,(R u101 Z1892 101),(R Z3182 u61 61),Z583⟩,⟨Z875,Z2242,Z3515,Z875⟩,⟨Z1187,(R u121 Z2529 121),(R Z3979 u63 63),Z1187⟩⟩,⟨⟨(R u71 Z320 71),(R u93 (R u91 Z1592 91) 93),Z2858,(R u71 Z320 71)⟩,⟨Z680,(R u101 (R u71 Z1988 71) 101),Z3277,Z680⟩,⟨Z907,Z2269,Z3635,Z907⟩,⟨(R (R Z1335 u89 89) u92 92),Z2641,Z4070,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z1712,(R u58 (R u57 Z2949 57) 58),(R (R Z436 u75 75) u89 89)⟩,⟨(R u71 Z751 71),Z2117,Z3303,(R u71 Z751 71)⟩,⟨Z994,Z2361,Z3827,Z994⟩,⟨Z1414,Z2667,Z4134,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u93 Z1529 93),Z2753,(R u65 Z65 65)⟩,⟨Z485,Z1842,(R Z3099 u122 122),Z485⟩,⟨Z807,Z2223,Z3386,Z807⟩,⟨Z1126,Z2459,Z3914,Z1126⟩⟩,⟨⟨Z184,Z1546,Z2792,Z184⟩,⟨(R (R Z596 u75 75) u92 92),(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122),(R (R Z596 u75 75) u92 92)⟩,⟨Z880,Z2253,Z3568,Z880⟩,⟨Z1197,Z2560,Z3994,Z1197⟩⟩,⟨⟨(R u7 Z341 7),Z1629,Z2885,(R u7 Z341 7)⟩,⟨Z701,Z2025,Z3281,Z701⟩,⟨Z914,(R u37 Z2291 37),Z3660,Z914⟩,⟨(R (R Z1339 u89 89) u122 122),Z2649,Z4076,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z453,Z1737,(R u58 (R u57 Z2953 57) 58),Z453⟩,⟨Z771,Z2152,Z3307,Z771⟩,⟨Z999,Z2367,Z3831,Z999⟩,⟨(R u93 (R Z1494 u89 89) 93),Z2681,Z4151,(R u93 (R Z1494 u89 89) 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2039369 ok2039369)
