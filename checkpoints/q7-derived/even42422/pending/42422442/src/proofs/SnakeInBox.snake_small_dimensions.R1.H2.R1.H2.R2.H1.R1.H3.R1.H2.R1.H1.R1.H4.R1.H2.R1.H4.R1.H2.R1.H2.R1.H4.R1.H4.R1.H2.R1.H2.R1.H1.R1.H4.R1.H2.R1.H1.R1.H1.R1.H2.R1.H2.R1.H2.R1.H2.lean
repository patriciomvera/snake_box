import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s24748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7895981166252251250712) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 85222083526676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839069209) (lf 140746883858444) (lf 5839069209) (lf 5839069209)) (node (lf 17249050849) (lf 1108015262517346412) (lf 17249050849) (lf 17249050849))) (node (node (lf 109961364447366) (lf 9372080982320913285148) (lf 109961364447366) (lf 109961364447366)) (node (lf 1107989974220062870) (lf 1130533259848810532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321697) (lf 96766955618324) (lf 6510321697) (lf 6510321697)) (lf 3457357)) (node (node (lf 117110136348821) (lf 7379517379178834346028) (lf 117110136348821) (lf 117110136348821)) (node (lf 614467) (lf 1130534361507938372) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 140748494503968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1135014318682636312)) (node (node (lf 8117414155484147122316) (lf 1130493675550572552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12249124504285601103884) (lf 891787497707929608) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443547861) (lf 96768029556772) (lf 16443547861) (lf 16443547861)) (lf 1135014320024813612))) (node (node (node (lf 1597579) (lf 7822338305145354944536) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 96767426347030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827037) (lf 140751448145932) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 140753461166136) (lf 3457297) (lf 3457297))) (node (node (lf 112710479093893) (lf 117659421818926) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056381) (lf 1130531060959739942) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 891809493175287828) (lf 1876163) (lf 1876163)) (lf 3375457)) (node (node (lf 100615582834823) (lf 8264961095818015064110) (lf 100615582834823) (lf 100615582834823)) (node (lf 7822338331541218279556) (lf 138004682899566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 134152230699040) (lf 68726792233005) (lf 68726792233005)) (lf 1134996726765027356)) (node (node (lf 810742502000967812) (lf 1130533257969762312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1504262754990112838) (lf 747672308692598792) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 17114783927) (lf 140748494667812) (lf 17114783927) (lf 17114783927)) (lf 963882483530252364))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 10402332704) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321749) (lf 1107963581577822222) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 1153051260267364422) (lf 3457321) (lf 3457321))) (node (node (lf 1006739465) (lf 123157516910646) (lf 1006739465) (lf 1006739465)) (node (lf 8389107757) (lf 127555161251944) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 82467130441750) (lf 7315693637) (lf 7315693637)) (lf 3342711)) (node (node (lf 2214797335) (lf 7822338320538517733428) (lf 2214797335) (lf 2214797335)) (node (lf 7047028807) (lf 140754334613612) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 1098986069003108384) (lf 8523735087) (lf 8523735087)) (lf 13423370312)) (node (node (lf 2617548809) (lf 891797947766325260) (lf 2617548809) (lf 2617548809)) (node (lf 7852433477) (lf 8560172030501967134728) (lf 7852433477) (lf 7852433477)) (node (lf 1040507) (lf 9076861023945032040484) (lf 1040507) (lf 1040507)) (lf 1008923977362178134))) (node (node (node (lf 10134610055) (lf 7896026204447548293148) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 135250333057056) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 936856484162600974) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564855) (lf 138004279394360) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1153029266813255702) (lf 7047274567) (lf 7047274567)) (lf 3539327)) (node (node (lf 10268868744) (lf 8265096220299510841420) (lf 10268868744) (lf 10268868744)) (node (lf 128107132035209) (lf 1152999579059339272) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990771) (lf 140753058463776) (lf 1990771) (lf 1990771)) (lf 16913031292)) (node (node (lf 11745452171) (lf 96767426281486) (lf 11745452171) (lf 11745452171)) (node (lf 5839052823) (lf 1153052355618258952) (lf 5839052823) (lf 5839052823)) (node (lf 2089087) (lf 8707908129171172032550) (lf 2089087) (lf 2089087)) (lf 94568200896536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822203197156533583896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 138000521658388) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510157849) (lf 8707601870102859120652) (lf 6510157849) (lf 6510157849)) (node (lf 3195139) (lf 114362497417272) (lf 3195139) (lf 3195139))) (node (node (lf 13624254603) (lf 109962706092076) (lf 13624254603) (lf 13624254603)) (node (lf 3825639449) (lf 140754334023716) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564942032) (lf 1098959680723746836) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457359)) (node (node (lf 7822230220957885309074) (lf 7896107278036934131756) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1663171) (lf 138002669551686) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 891803990382395424) (lf 15638241481) (lf 15638241481)) (lf 13087506460)) (node (node (lf 6509830169) (lf 138000521560072) (lf 6509830169) (lf 6509830169)) (node (lf 114912724033677) (lf 1071931485487104008) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664330421) (lf 1044931881579905060) (lf 139104664330421) (lf 139104664330421)) (lf 1008913530592428078))) (node (node (node (lf 1089541) (lf 9371900836136794882072) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 1130531059885998102) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 9076870017950147264524) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 1153030369411907652) (lf 3277079) (lf 3277079))) (node (node (lf 918828891447050372) (lf 100067638165556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056383) (lf 1130534359494672422) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 1044916484390191124) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 118209782145159) (lf 8265096203806836424750) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630279) (lf 1062977065811017832) (lf 1630279) (lf 1630279)) (node (lf 139104127590605) (lf 108856349229088) (lf 139104127590605) (lf 139104127590605)) (lf 1144021518205829148)) (node (node (lf 8412526040113556504708) (lf 1107970729612066824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15034097868) (lf 1153012773199069192) (lf 15034097868) (lf 15034097868)) (node (lf 9372058511608756486326) (lf 1153029267752779812) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1135019264605519939))) (node (node (node (lf 1105927) (lf 6641602571436743295004) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 138001863180320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820749) (lf 8707601871202370748430) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 1099008065410072684) (lf 3457325) (lf 3457325))) (node (node (lf 149535728975880) (lf 116561655005256) (lf 149535728975880) (lf 149535728975880)) (node (lf 1548445) (lf 138004548419692) (lf 1548445) (lf 1548445)) (node (lf 15906709733) (lf 140747554947094) (lf 15906709733) (lf 15906709733)) (lf 3375485)) (node (node (lf 31338296188949) (lf 8265096207105371308084) (lf 31338296188949) (lf 31338296188949)) (node (lf 4899512329) (lf 140753864188020) (lf 4899512329) (lf 4899512329)) (node (lf 140203773452463) (lf 1044943972181000224) (lf 140203773452463) (lf 140203773452463)) (lf 14228414548)) (node (node (lf 7046750217) (lf 1130531059214909452) (lf 7046750217) (lf 7046750217)) (node (lf 117112149942421) (lf 8560181037701221892104) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 1062946280223637542) (lf 2056427) (lf 2056427)) (lf 1144037463741677664))) (node (node (node (lf 13355901063) (lf 7822338307344378200092) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 96768030367780) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 8781541969884674048014) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 83418980840616371656237060) (lf 139652339056726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17114325175) (lf 138004682096696) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 1153049058022850582) (lf 7986798631) (lf 7986798631)) (lf 10201096216)) (node (node (lf 1269899) (lf 9298167936022699835476) (lf 1269899) (lf 1269899)) (node (lf 1044949476249747592) (lf 9002677715489687502856) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662515) (lf 1108016358136594464) (lf 16443662515) (lf 16443662515)) (lf 783720904101576748)) (node (node (lf 11068532865973856059428) (lf 891797947900542990) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 135804653068487) (lf 666609712812425228) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544365527102) (lf 1153051258119880742) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 109961363914776)))) (node (node (node (node (lf 1335429) (lf 8264952076524132401176) (lf 1335429) (lf 1335429)) (node (lf 97318524510375) (lf 1062934734143586324) (lf 97318524510375) (lf 97318524510375)) (node (lf 1549291054145536024) (lf 1062946278478807052) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293443) (lf 129756331606072) (lf 3293443) (lf 3293443))) (node (node (lf 3020136461) (lf 123156845821996) (lf 3020136461) (lf 3020136461)) (node (lf 516139) (lf 137999849816102) (lf 516139) (lf 516139)) (node (lf 140752589668560) (lf 738671706507608084) (lf 140752589668560) (lf 140752589668560)) (lf 3211609)) (node (node (lf 1237015) (lf 7896161321232462676012) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1130533262130511942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 1071947978161569824) (lf 15906726059) (lf 15906726059)) (lf 810737553593761820)) (node (node (lf 1368227) (lf 1130511267736879112) (lf 1368227) (lf 1368227)) (node (lf 130306960629901) (lf 792723703497785352) (lf 130306960629901) (lf 130306960629901)) (node (lf 13798732086116386258998) (lf 1107982276363206692) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 1008913530995081268))) (node (node (node (lf 4630683653) (lf 9372080980121890029592) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 140747891458070) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 8781325797102559870990) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 9076861041537218084932) (lf 3440925) (lf 3440925))) (node (node (lf 1171471) (lf 117659824472116) (lf 1171471) (lf 1171471)) (node (lf 1400987) (lf 11812429880) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 8707754996888236507156) (lf 1925283) (lf 1925283)) (lf 3408241)) (node (node (lf 7896026202252887867526) (lf 9372080992216517935150) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1035945575462789314) (lf 1130538761970434152) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135037413930598604) (lf 130849266139168) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 11678277678)) (node (node (lf 100617059360903) (lf 698136016963354636) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430150867) (lf 1062946278210371592) (lf 14430150867) (lf 14430150867)) (node (lf 17248985321) (lf 1044949473765949476) (lf 17248985321) (lf 17248985321)) (lf 963886874261880899))) (node (node (node (lf 4764852231) (lf 8264916049926136627228) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573461) (lf 16846028832) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 96766553161742) (lf 6241755165) (lf 6241755165)) (node (lf 3440943) (lf 9076861061328427384936) (lf 3440943) (lf 3440943))) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 138005219508342) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 9076536757075279380502) (lf 16443613413) (lf 16443613413)) (lf 3473789)) (node (node (lf 2214797321) (lf 9371954894725486215220) (lf 2214797321) (lf 2214797321)) (node (lf 128106595147973) (lf 8707493781512778776584) (lf 128106595147973) (lf 128106595147973)) (node (lf 139654017663150) (lf 127557308317728) (lf 139654017663150) (lf 139654017663150)) (lf 14362632278)) (node (node (lf 7046897673) (lf 1130534357749841932) (lf 7046897673) (lf 7046897673)) (node (lf 1098999269653364932) (lf 1153030365385375752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050675216444) (lf 1044926379994841126) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 6346382606463792283672))) (node (node (node (lf 4899151881) (lf 9371864809538799108124) (lf 4899151881) (lf 4899151881)) (node (lf 100617327796375) (lf 1130511269615927332) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1153049057485979662) (lf 778327) (lf 778327)) (lf 3260741)) (node (node (lf 99516339626131) (lf 8264925065921484406828) (lf 99516339626131) (lf 99516339626131)) (node (lf 12752224432) (lf 891820488761327684) (lf 12752224432) (lf 12752224432)) (node (lf 15638257863) (lf 90163711868960) (lf 15638257863) (lf 15638257863)) (lf 878297595049787416)) (node (node (lf 85837127663781805736280076) (lf 698136016694919176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053954476615417994) (lf 7305586267904576503816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13724904574675183108148) (lf 792724804888477732) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 900827139401121836)) (node (node (lf 97318390292645) (lf 1130531059349127182) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568553951382) (lf 8781325796003048243212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099733975230) (lf 127555160834104) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 8264961083723387158552) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 1130537656821645332) (lf 131403519221927) (lf 131403519221927)) (node (lf 778315) (lf 7305793435686459179020) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 140753058463800) (lf 3482023) (lf 3482023))) (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564861) (lf 1130512369261789222) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 9002749779680795328532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359067)) (node (node (lf 10256777044238889312262) (lf 9371954890327439704108) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 125907840344261) (lf 140754334302278) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501029) (lf 11811618848) (lf 8389501029) (lf 8389501029)) (lf 918841536836894748)) (node (node (lf 3557138469) (lf 138002669043720) (lf 3557138469) (lf 3557138469)) (node (lf 8707854109071898132620) (lf 8707601867903835865096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880279) (lf 114360215601188) (lf 16577880279) (lf 16577880279)) (lf 1135017070347386952))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 91269867290656) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 114358739009550) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 140751448621126) (lf 3309861) (lf 3309861))) (node (node (lf 95667109314694) (lf 109963377180726) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094074925) (lf 108863463579718) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1153051256911921172) (lf 1876069) (lf 1876069)) (lf 3195253)) (node (node (lf 18143619768341) (lf 8264961099116549947444) (lf 18143619768341) (lf 18143619768341)) (node (lf 1035945575395639430) (lf 1099008061853302892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 891820483057057824) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13087703092)) (node (node (lf 1035923583015338118) (lf 96767426265100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 1071931485487300616) (lf 14430134419) (lf 14430134419)) (node (lf 16510779624) (lf 140751448342564) (lf 16510779624) (lf 16510779624)) (lf 1135023662652096579))) (node (node (node (lf 9597689991) (lf 7822230220953321111580) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574692) (lf 138004547862560) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980386013) (lf 891790796243009550) (lf 16980386013) (lf 16980386013)) (node (lf 3391797) (lf 1153056760509939822) (lf 3391797) (lf 3391797))) (node (node (lf 15944596496403) (lf 138552156323916) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 138001997414456) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 114359276077078) (lf 16443547813) (lf 16443547813)) (lf 3383707)) (node (node (lf 84122707067016) (lf 9298167919530025418806) (lf 84122707067016) (lf 84122707067016)) (node (lf 128106595147913) (lf 792711608869699592) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370664) (lf 135253889826848) (lf 202317522370664) (lf 202317522370664)) (lf 15033172035)) (node (node (lf 3154485291) (lf 698139315632504846) (lf 3154485291) (lf 3154485291)) (node (lf 9003002017000365523092) (lf 1153049057083326472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131196) (lf 7305793449980110340134) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 7895909108658213191704))) (node (node (node (lf 83572078723204) (lf 9371900838335818137628) (lf 83572078723204) (lf 83572078723204)) (node (lf 855784546461073558) (lf 138002669273124) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114603743) (lf 675621310113693716) (lf 17114603743) (lf 17114603743)) (lf 3260743)) (node (node (lf 99516071190661) (lf 7527082324569524437036) (lf 99516071190661) (lf 99516071190661)) (node (lf 17181425840) (lf 1130531062973005892) (lf 17181425840) (lf 17181425840)) (node (lf 16040911015) (lf 1062939679260966944) (lf 16040911015) (lf 16040911015)) (lf 918823944382414872)) (node (node (lf 846763051944411276) (lf 1130485978969063432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12249052438445024641036) (lf 747672307484590088) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104664576181) (lf 8560036937906308562980) (lf 139104664576181) (lf 139104664576181)) (lf 963877534184423468)) (node (node (lf 130304007577765) (lf 1130534357884059662) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167561) (lf 114358604791820) (lf 5839167561) (lf 5839167561)) (node (lf 17249067261) (lf 129756332163180) (lf 17249067261) (lf 17249067261)) (lf 6715389545532692463640))))) (node (node (node (node (node (lf 155653) (lf 8264916047727113371672) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 1130493676355878932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510256201) (lf 738667308461096972) (lf 6510256201) (lf 6510256201)) (node (lf 2105597) (lf 891820483057057848) (lf 2105597) (lf 2105597))) (node (node (lf 109961364447364) (lf 95669054717996) (lf 109961364447364) (lf 109961364447364)) (node (lf 3825655861) (lf 1071946881670430756) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401457348640) (lf 81367618813972) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490125)) (node (node (lf 117110136283269) (lf 7822239236948668891180) (lf 117110136283269) (lf 117110136283269)) (node (lf 680003) (lf 1130537660042870852) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 96768163627040) (lf 1908841) (lf 1908841)) (lf 1144021517937393688)) (node (node (lf 2214830105) (lf 747682759421771784) (lf 2214830105) (lf 2214830105)) (node (lf 114912724082885) (lf 114358336356360) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547829) (lf 882802294994272292) (lf 16443547829) (lf 16443547829)) (lf 1144008874291871788))) (node (node (node (lf 1335443) (lf 9298077831044803428376) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 138000521674774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 8707908114877520871436) (lf 1810643) (lf 1810643)) (node (lf 3195157) (lf 936857587298123844) (lf 3195157) (lf 3195157))) (node (node (lf 112711552966797) (lf 123156980039726) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564851) (lf 1062940781927301158) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1071953478270435348) (lf 1876131) (lf 1876131)) (lf 3408225)) (node (node (lf 118207768879239) (lf 9371846805035894243374) (lf 118207768879239) (lf 118207768879239)) (node (lf 8412634141899923931268) (lf 138005085552756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639757) (lf 135251742343200) (lf 139104127639757) (lf 139104127639757)) (lf 1134992876326379548)) (node (node (lf 1026919682631049378) (lf 1071941932593037320) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1504262754990112782) (lf 8560036922513145774088) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16577781975) (lf 7305793448880598712356) (lf 16577781975) (lf 16577781975)) (lf 1008918477656555596))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 16844783648) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 140747018076174) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 1153052359779008582) (lf 3375405) (lf 3375405))) (node (node (lf 2214715405) (lf 138550679928886) (lf 2214715405) (lf 2214715405)) (node (lf 8389107741) (lf 138004279984232) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 891795194289324054) (lf 7852564549) (lf 7852564549)) (lf 3449251)) (node (node (lf 31337759301641) (lf 8265060178308352278580) (lf 31337759301641) (lf 31337759301641)) (node (lf 4899528713) (lf 1130537662861443182) (lf 4899528713) (lf 4899528713)) (node (lf 909359) (lf 1107993268392067104) (lf 909359) (lf 909359)) (lf 13691543628)) (node (node (lf 7046750245) (lf 1130512367516958732) (lf 7046750245) (lf 7046750245)) (node (lf 5704818709) (lf 8781532959386884407304) (lf 5704818709) (lf 5704818709)) (node (lf 2072827) (lf 1153051257985663012) (lf 2072827) (lf 2072827)) (lf 1135024766928781398))) (node (node (node (lf 11208351879) (lf 8264961085922410414108) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 138005219033120) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353229) (lf 8560172033800502018062) (lf 16980353229) (lf 16980353229)) (lf 3391803)) (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 129752774836280) (lf 1564847) (lf 1564847)) (node (lf 7986864231) (lf 8560181045397803286550) (lf 7986864231) (lf 7986864231)) (lf 734172511369134104)) (node (node (lf 237595) (lf 9298113888429124780108) (lf 237595) (lf 237595)) (node (lf 1044949476249747652) (lf 5534689829625983565832) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986913395) (lf 1071986461069115424) (lf 7986913395) (lf 7986913395)) (lf 17046986878)) (node (node (lf 15772016811) (lf 85221681070094) (lf 15772016811) (lf 15772016811)) (node (lf 7986667543) (lf 1153055654153191432) (lf 7986667543) (lf 7986667543)) (node (lf 14093884496544902529118) (lf 1153049059096592422) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 95667712540696)))) (node (node (node (node (lf 1106053) (lf 8264925054926368129048) (lf 1106053) (lf 1106053)) (node (lf 11142328842320922066958) (lf 137998641856532) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12691792315561036808216) (lf 747674507715854348) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3219847) (lf 1044943972181000248) (lf 3219847) (lf 3219847))) (node (node (lf 7453250302387237781643) (lf 112161729380396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405154423445291032) (lf 96768164585510) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709958095056) (lf 1107966880112705556) (lf 123709958095056) (lf 123709958095056)) (lf 3490127)) (node (node (lf 7822230218758660702340) (lf 9371846803936382615596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1728707) (lf 1044943975603830854) (lf 1728707) (lf 1728707)) (node (lf 128108541542600) (lf 114360349671456) (lf 128108541542600) (lf 128108541542600)) (lf 774708756574732316)) (node (node (lf 303139) (lf 85221278416904) (lf 303139) (lf 303139)) (node (lf 130306960662733) (lf 1107960283042938888) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298262528114529304756) (lf 1062946280089419812) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900827139937992756))) (node (node (node (lf 4630585349) (lf 9371909843336049639448) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 1062934734277804054) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 1153052355886694412) (lf 1827027) (lf 1827027)) (node (lf 3326231) (lf 1062963874422947908) (lf 3326231) (lf 3326231))) (node (node (lf 918828892453707914) (lf 109963242962996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466539) (lf 1130537658029604902) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1062930883168108564) (lf 1892515) (lf 1892515)) (lf 3195235)) (node (node (lf 819738705199775878) (lf 9298113871936450363438) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5839069255) (lf 1130533264412213352) (lf 5839069255) (lf 5839069255)) (node (lf 139104127590573) (lf 13959102496) (lf 139104127590573) (lf 139104127590573)) (lf 11544059948)) (node (node (lf 1368103) (lf 1130538755527983112) (lf 1368103) (lf 1368103)) (node (lf 15034097864) (lf 96766150508552) (lf 15034097864) (lf 15034097864)) (node (lf 17249001717) (lf 936857585150640164) (lf 17249001717) (lf 17249001717)) (lf 1135019269370642508))) (node (node (node (lf 1006706695) (lf 7379472334386467536924) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593222676) (lf 108862053597216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369941) (lf 8781388847497343172622) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 1108015264664830060) (lf 3506477) (lf 3506477))) (node (node (lf 149535728959496) (lf 117661166649416) (lf 149535728959496) (lf 149535728959496)) (node (lf 2072765) (lf 130853696135278) (lf 2072765) (lf 2072765)) (node (lf 16443580645) (lf 792723704437309462) (lf 16443580645) (lf 16443580645)) (lf 3391869)) (node (node (lf 2214797333) (lf 9298113875234985246772) (lf 2214797333) (lf 2214797333)) (node (lf 57729259970569) (lf 140754334679156) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017663206) (lf 1071965570347876384) (lf 139654017663206) (lf 139654017663206)) (lf 14227767363)) (node (node (lf 3825508361) (lf 1062934733606715404) (lf 3825508361) (lf 3825508361)) (node (lf 134704470319253) (lf 8707754990291166740488) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 1098975077242667046) (lf 2072701) (lf 2072701)) (lf 1144052852273938499))) (node (node (node (lf 13356032135) (lf 7896125283639350624284) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 90170355810340) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 1071971070053826574) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 86321931657363) (lf 138553498501216) (lf 86321931657363) (lf 86321931657363)) (node (lf 17114325167) (lf 138005084799032) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 9076861016248450646038) (lf 6912794663) (lf 6912794663)) (lf 13087473688)) (node (node (lf 1286173) (lf 9372081019704308629600) (lf 1286173) (lf 1286173)) (node (lf 630859) (lf 1153002877594271752) (lf 630859) (lf 630859)) (node (lf 9224480056519836713138) (lf 140753461166112) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 810742501865848876)) (node (node (lf 11068532857727317475340) (lf 1130512367651176462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804116066455) (lf 666609714423037964) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457101795695841518534718) (lf 1153052357631524902) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 112160387203096)))) (node (node (node (node (lf 1597573) (lf 9371756720948718764056) (lf 1597573) (lf 1597573)) (node (lf 97318524510351) (lf 1130533258775068692) (lf 97318524510351) (lf 97318524510351)) (node (lf 1549291054011318296) (lf 891789696731381772) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3318163) (lf 17181573176) (lf 3318163) (lf 3318163))) (node (node (lf 5167620109) (lf 138550008840236) (lf 5167620109) (lf 5167620109)) (node (lf 516123) (lf 882796796832153638) (lf 516123) (lf 516123)) (node (lf 140752589652176) (lf 7231862348601457147924) (lf 140752589652176) (lf 140752589652176)) (lf 3277145)) (node (node (lf 47832447000599) (lf 8265096202707324796972) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681115941660810297348) (lf 1071965573368102982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 1098969576328445984) (lf 16040943819) (lf 16040943819)) (lf 900809546141335580)) (node (node (lf 1400995) (lf 891797947497889800) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 738665109437841416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13798700558169410289718) (lf 140749300858916) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1144021519950659638))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 140754333909014) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 96766552965134) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 1153052359644790852) (lf 3473693) (lf 3473693))) (node (node (lf 3154239495) (lf 123157382692916) (lf 3154239495) (lf 3154239495)) (node (lf 2056363) (lf 16845766712) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 8781541973183208931348) (lf 1990851) (lf 1990851)) (lf 3457393)) (node (node (lf 963870386017198214) (lf 7379517383576880857140) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 963880284776317062) (lf 140754334580840) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135037413930598572) (lf 134148203675680) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 13087653934)) (node (node (lf 127005875364007) (lf 698139315498287116) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309199059) (lf 140749300629512) (lf 16309199059) (lf 16309199059)) (node (lf 140753999134952) (lf 1071971071530221604) (lf 140753999134952) (lf 140753999134952)) (lf 963886881576763476))) (node (node (node (lf 2617434119) (lf 7822203199355556839452) (lf 2617434119) (lf 2617434119)) (node (lf 103915996881045) (lf 127553751547936) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369885) (lf 114361021612046) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 9076870070726705397868) (lf 3457327) (lf 3457327))) (node (node (lf 14161191059) (lf 116561923440716) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 107762541953080) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 7305658333195195957270) (lf 15906676933) (lf 15906676933)) (lf 3506557)) (node (node (lf 3825475609) (lf 7896107283534492270646) (lf 3825475609) (lf 3825475609)) (node (lf 110514274869385) (lf 8781280757807751200776) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017630382) (lf 129756331606048) (lf 139654017630382) (lf 139654017630382)) (lf 14362001475)) (node (node (lf 1333096278577676296) (lf 1107970729880502284) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 990909030104334484) (lf 1044949471886901256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020088513050138345532) (lf 1062940778772758566) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 6641530511643681980440))) (node (node (node (lf 598025) (lf 7896161312436369653788) (lf 598025) (lf 598025)) (node (lf 135801968418967) (lf 891802896575283236) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523604055) (lf 9076861011850404134926) (lf 8523604055) (lf 8523604055)) (lf 3293509)) (node (node (lf 86321931657349) (lf 9297942734051098345516) (lf 86321931657349) (lf 86321931657349)) (node (lf 140750240579760) (lf 1130512371275055172) (lf 140750240579760) (lf 140750240579760)) (node (lf 15638257831) (lf 891802890870751264) (lf 15638257831) (lf 15638257831)) (lf 810737553325326360)) (node (node (lf 85837127663780156267462668) (lf 698139315229851656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1679437) (lf 8781325793804024987656) (lf 1679437) (lf 1679437)) (node (lf 16980549875) (lf 747687701855387684) (lf 16980549875) (lf 16980549875)) (lf 918828892922937388)) (node (node (lf 97318390292621) (lf 1062934733740933134) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108003719927611542) (lf 738667307118886924) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099197104318) (lf 129754184122424) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 138548666662936)))) (node (node (node (node (lf 1597575) (lf 9297978751853001097240) (lf 1597575) (lf 1597575)) (node (lf 131403519221903) (lf 140754333892628) (lf 131403519221903) (lf 131403519221903)) (node (lf 778267) (lf 8560172032700990390284) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 1071986461069115448) (lf 3514795) (lf 3514795))) (node (node (lf 112710479093899) (lf 109962840309806) (lf 112710479093899) (lf 112710479093899)) (node (lf 1548467) (lf 114360350629926) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 747678905762365460) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 10256777044238822162438) (lf 9372080991117006307372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377247941) (lf 138004280246376) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389501005) (lf 13960085536) (lf 8389501005) (lf 8389501005)) (lf 954848888547205148)) (node (node (lf 88255274414894044026257412) (lf 1044920334828765192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854107422429315212) (lf 8781388844198808289288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880247) (lf 1044925280483213348) (lf 16577880247) (lf 16577880247)) (lf 1144024269602144328))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864371) (lf 137999849668640) (lf 64325255864371) (lf 64325255864371)) (node (lf 1663131) (lf 1044913185855111182) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 8707908146763358076998) (lf 3326245) (lf 3326245))) (node (node (lf 11678113930) (lf 112162400469046) (lf 11678113930) (lf 11678113930)) (node (lf 4094074909) (lf 138001998282822) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 1153056754470141972) (lf 7852597349) (lf 7852597349)) (lf 3309941)) (node (node (lf 31337759301653) (lf 7822320306140008218676) (lf 31337759301653) (lf 31337759301653)) (node (lf 1646665) (lf 1130537662727225452) (lf 1646665) (lf 1646665)) (node (lf 1135037413527748780) (lf 114362363183136) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 12215148598)) (node (node (lf 1035927981061849222) (lf 85221546852364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309182611) (lf 140746615619592) (lf 16309182611) (lf 16309182611)) (node (lf 17181884648) (lf 8707908128071660404772) (lf 17181884648) (lf 17181884648)) (lf 1135023667417153620))) (node (node (node (lf 10134560903) (lf 7896017197248293535772) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319574676) (lf 130852286480416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101304989) (lf 1071934784022183950) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 15944596496389) (lf 139651667968076) (lf 15944596496389) (lf 15944596496389)) (node (lf 4228309039) (lf 13959913528) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 1071939182068695062) (lf 15369543845) (lf 15369543845)) (lf 3408255)) (node (node (lf 10268885140) (lf 9371954895824997842998) (lf 10268885140) (lf 10268885140)) (node (lf 128107132035269) (lf 8559928836122088685576) (lf 128107132035269) (lf 128107132035269)) (node (lf 24696963180) (lf 17181573152) (lf 24696963180) (lf 24696963180)) (lf 15033983072)) (node (node (lf 11745468587) (lf 1130485979371716622) (lf 11745468587) (lf 11745468587)) (node (lf 1098999269653250196) (lf 9003074032256896827400) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345000124) (lf 8560181054193896308774) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8264843990133075312664))) (node (node (node (lf 900803497552822404) (lf 9371909845535072895004) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1107989974220161190) (lf 1044925283906158628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 1153003977911222292) (lf 17114587351) (lf 17114587351)) (lf 3293511)) (node (node (lf 117108257235077) (lf 7822230229749414133804) (lf 117108257235077) (lf 117108257235077)) (node (lf 17181409456) (lf 1062957274601717828) (lf 17181409456) (lf 17181409456)) (node (lf 16577781959) (lf 1071946878649925664) (lf 16577781959) (lf 16577781959)) (lf 954852741401444376)) (node (node (lf 990878240020267148) (lf 85221278220296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12249124496039062568972) (lf 96766150311944) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980549861) (lf 8707610890496253411364) (lf 16980549861) (lf 16980549861)) (lf 1008900885470511148)) (node (node (lf 130304007577741) (lf 1107970730014720014) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167513) (lf 1062926485121400844) (lf 5839167513) (lf 5839167513)) (node (lf 17249067233) (lf 130855843790958) (lf 17249067233) (lf 17249067233)) (lf 7379472332187444281368))))) (node (node (node (node (node (lf 155655) (lf 9297933715856727310360) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1130494775867523092) (lf 1433647) (lf 1433647)) (node (lf 6510256153) (lf 7305649320498383061004) (lf 6510256153) (lf 6510256153)) (node (lf 17249050849) (lf 1071964470836232248) (lf 17249050849) (lf 17249050849))) (node (node (lf 1006739467) (lf 98967589650476) (lf 1006739467) (lf 1006739467)) (node (lf 31339772813337) (lf 1130534359360454692) (lf 31339772813337) (lf 31339772813337)) (node (lf 141302345490641) (lf 882786895388737556) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 6641530511650192507012) (lf 8264961094718503436332) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1614019) (lf 140750642962500) (lf 1614019) (lf 1614019)) (node (lf 860233) (lf 91263223513120) (lf 860233) (lf 860233)) (lf 10940022812)) (node (node (lf 53328528777241) (lf 1130494775062216712) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 1044909887320227848) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 891809494249029668) (lf 16443416757) (lf 16443416757)) (lf 1144021519279570988))) (node (node (node (lf 1597587) (lf 9371864807339775852568) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 137998776074262) (lf 11879702701) (lf 11879702701)) (node (lf 1810635) (lf 9076861010750892507148) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 8560181070686570725444) (lf 3277077) (lf 3277077))) (node (node (lf 774704907278172292) (lf 138550143057966) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564843) (lf 1130533259983028262) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 882786895388934164) (lf 1925351) (lf 1925351)) (lf 3473761)) (node (node (lf 118209782161559) (lf 7822338317239982850094) (lf 118209782161559) (lf 118209782161559)) (node (lf 8412670170696942895236) (lf 138005219770486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639725) (lf 17181311008) (lf 139104127639725) (lf 139104127639725)) (lf 1135014318951071772)) (node (node (lf 1026915284114751620) (lf 1130534357481406472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556937) (lf 8707610875103090622472) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 936856485638996004) (lf 16577781943) (lf 16577781943)) (lf 1008918473160097859))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 107756703186971) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8389402717) (lf 792723703900438542) (lf 8389402717) (lf 8389402717)) (node (lf 3391789) (lf 1153056757825585222) (lf 3391789) (lf 3391789))) (node (node (lf 2214715401) (lf 139650191573046) (lf 2214715401) (lf 2214715401)) (node (lf 1548469) (lf 129754184122395) (lf 1548469) (lf 1548469)) (node (lf 7852564517) (lf 1071939182068498454) (lf 7852564517) (lf 7852564517)) (lf 3187075)) (node (node (lf 1677910025) (lf 9298077846437966217268) (lf 1677910025) (lf 1677910025)) (node (lf 57729259986953) (lf 1108016360619688046) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735087) (lf 140750642249760) (lf 8523735087) (lf 8523735087)) (lf 13690830915)) (node (node (lf 3825524745) (lf 138002669076492) (lf 3825524745) (lf 3825524745)) (node (lf 7852433429) (lf 1153029265873731592) (lf 7852433429) (lf 7852433429)) (node (lf 2089211) (lf 96768163774502) (lf 2089211) (lf 2089211)) (lf 1144031966183538774))) (node (node (node (lf 13355835527) (lf 8265042150715703230492) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 747687708499165220) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832738461) (lf 8781532962685419290638) (lf 14832738461) (lf 14832738461)) (lf 3473723)) (node (node (lf 83418980840616371656237074) (lf 123159664394326) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2089151) (lf 138004547862584) (lf 2089151) (lf 2089151)) (node (lf 7449927751) (lf 1153030366324899862) (lf 7449927751) (lf 7449927751)) (lf 878287699444989976)) (node (node (lf 1286299) (lf 9298167931624653324364) (lf 1286299) (lf 1286299)) (node (lf 936859236700815496) (lf 666607513789169672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577896691) (lf 1108015258624950304) (lf 16577896691) (lf 16577896691)) (lf 17046683715)) (node (node (lf 1417261) (lf 882790748645785614) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 8707502790911056789516) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529086) (lf 9003074048749571244070) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 7822230218754297856024) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 138002669142036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549291054145634328) (lf 7305658327697637818380) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3260675) (lf 1098987168514752568) (lf 3260675) (lf 3260675))) (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (node (lf 516157) (lf 138000521805862) (lf 516157) (lf 516157)) (node (lf 140752589668572) (lf 140747420729364) (lf 140752589668572) (lf 140752589668572)) (lf 3539279)) (node (node (lf 7822230220957683957892) (lf 7896125292435443646508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1613893) (lf 1130531063107223622) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1044926379994693664) (lf 7449976939) (lf 7449976939)) (lf 878296495806578716)) (node (node (lf 319523) (lf 137997836550152) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 140746615422984) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 1071953479344177188) (lf 2023543) (lf 2023543)) (lf 954870335466537012))) (node (node (node (lf 1409392645) (lf 9298167903037351002136) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 1130533258909286422) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 666610812324053006) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 140751448604740) (lf 3375389) (lf 3375389))) (node (node (lf 7527046286980775231620) (lf 112162266251316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466523) (lf 1130538757541249062) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 140747420925972) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 963853893275631750) (lf 9371909855430677545006) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217821732469624815622) (lf 1130534363923857512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 127550328602656) (lf 130307497500845) (lf 130307497500845)) (lf 11543273516)) (node (node (lf 3691372583) (lf 140747891343368) (lf 3691372583) (lf 3691372583)) (node (lf 123159329734856) (lf 114361021562888) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896681) (lf 8560181053094384680996) (lf 16577896681) (lf 16577896681)) (lf 1144026463994478659))) (node (node (node (lf 4764803079) (lf 7822194192156302082076) (lf 4764803079) (lf 4764803079)) (node (lf 99517816152213) (lf 138001997414432) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 792724803412082702) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 140753327751276) (lf 3359023) (lf 3359023))) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 134152231018612) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 7305649325995941199894) (lf 15638241477) (lf 15638241477)) (lf 3416479)) (node (node (lf 1677893641) (lf 9371900851529957670964) (lf 1677893641) (lf 1677893641)) (node (lf 7047028745) (lf 140754334695542) (lf 7047028745) (lf 7047028745)) (node (lf 1144045712696983726) (lf 1107994367903711264) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 14228676692)) (node (node (lf 7046897701) (lf 1130533258238197772) (lf 7046897701) (lf 7046897701)) (node (lf 121510330671253) (lf 8781541966586139164680) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 882796790993584166) (lf 68727329366109) (lf 68727329366109)) (lf 1144052856904466556))) (node (node (node (lf 1122313) (lf 8265060165114212745244) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 137999715598372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 8707908115977032499214) (lf 794719) (lf 794719)) (lf 3178821)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (node (lf 17248542897) (lf 138005219033144) (lf 17248542897) (lf 17248542897)) (node (lf 16040927463) (lf 747687700647411744) (lf 16040927463) (lf 16040927463)) (lf 774708756306296856)) (node (node (lf 18143888187405) (lf 698134917183275016) (lf 18143888187405) (lf 18143888187405)) (node (lf 15772262603) (lf 675614713043927048) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 1108019656671526944) (lf 2007157) (lf 2007157)) (lf 878300894926897196)) (node (node (lf 11068532865973856059404) (lf 138002669092878) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108007568553951430) (lf 8559955859918876213260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099734106334) (lf 1153055656166457382) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 116558433779736)))) (node (node (node (node (lf 1138823) (lf 7822239225953552613400) (lf 1138823) (lf 1138823)) (node (lf 105015240155303) (lf 1071941933398343700) (lf 105015240155303) (lf 105015240155303)) (node (lf 778333) (lf 1062926485121597452) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 1062977062656868408) (lf 3350935) (lf 3350935))) (node (node (lf 5167751181) (lf 139649520484396) (lf 5167751181) (lf 5167751181)) (node (lf 417835) (lf 1130511269750145062) (lf 417835) (lf 417835)) (node (lf 942181) (lf 7305649324896429572116) (lf 942181) (lf 942181)) (lf 3293529)) (node (node (lf 10256777027746147745798) (lf 9371900847131911159852) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681115943859833552900) (lf 1130534361642156102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 1107976775717404704) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 900827138327379996)) (node (node (lf 1466531) (lf 1130512367248523272) (lf 1466531) (lf 1466531)) (node (lf 8117504253868195217548) (lf 936838891573641224) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13798732086115580952630) (lf 882795691481956388) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 918844288233209928))) (node (node (node (lf 9463472261) (lf 95667980976156) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 90170355646496) (lf 16308920467) (lf 16308920467)) (node (lf 2056403) (lf 78069083930638) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 1044949476047650886) (lf 3490077) (lf 3490077))) (node (node (lf 385039) (lf 138550545711156) (lf 385039) (lf 385039)) (node (lf 9224227824150015983770) (lf 107763951951940) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 9003056024455457079316) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 963870385950048390) (lf 7822239241346715402292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035937878814244998) (lf 1071986464089030764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1067481769849749676) (lf 135247849521184) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 12080930868)) (node (node (lf 819750800901554310) (lf 85221546655756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 1044909887320424456) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134952) (lf 1098992669294493732) (lf 140753999134952) (lf 140753999134952)) (lf 1008922871206674499))) (node (node (node (lf 4764917767) (lf 7895990175650529263644) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 138004279394336) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305045) (lf 1044931880103510030) (lf 15101305045) (lf 15101305045)) (node (lf 3522863) (lf 1153052362329145452) (lf 3522863) (lf 3522863))) (node (node (lf 7748434236364146507923) (lf 117661435084876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 138001863180344) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 1153012774138593302) (lf 15906676901) (lf 15906676901)) (lf 3539325)) (node (node (lf 3825410057) (lf 8265060179407863906358) (lf 3825410057) (lf 3825410057)) (node (lf 128107132035271) (lf 5534662808028219293704) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 130855843250208) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 14362894422)) (node (node (lf 1333122668064718856) (lf 140747891376140) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1098999269653364884) (lf 140751448113160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852565098911132447113276) (lf 1071947978161717286) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 7526974227183351070744))) (node (node (node (lf 110511187370119) (lf 8265096193911231774748) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015642742935) (lf 1130512369127571492) (lf 105015642742935) (lf 105015642742935)) (node (lf 1040479) (lf 1153051256509267982) (lf 1040479) (lf 1040479)) (lf 3162439)) (node (node (lf 99516339658901) (lf 9371729710346070769708) (lf 99516339658901) (lf 99516339658901)) (node (lf 17181425852) (lf 138002669535300) (lf 17181425852) (lf 17181425852)) (node (lf 16577847527) (lf 114360215437344) (lf 16577847527) (lf 16577847527)) (lf 819744752580083736)) (node (node (lf 103914386137229) (lf 1130484879457419272) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551661581) (lf 1153003977105915912) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662549) (lf 7305658340891777351716) (lf 16443662549) (lf 16443662549)) (lf 918841537910636588)) (node (node (lf 103915728511141) (lf 1130533258372415502) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108007568553853078) (lf 96766418747404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9408965512754617893054) (lf 891820490170613828) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 139648178307096)))) (node (node (node (node (lf 1204363) (lf 7822320290746845429784) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 85222217744406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 614427) (lf 8560181039900245147660) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 1108015258624950328) (lf 3547567) (lf 3547567))) (node (node (lf 112711552835723) (lf 112161863598126) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548459) (lf 138002669289510) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 7305658332095684329492) (lf 1925349) (lf 1925349)) (lf 3473755)) (node (node (lf 100615582834835) (lf 7822230230848925761582) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111747289221) (lf 129756331991148) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389500973) (lf 127555160834080) (lf 8389500973) (lf 8389500973)) (lf 954870333855924252)) (node (node (lf 99517413499013) (lf 1130531058946473992) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898083468) (lf 1153011673687425032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783975) (lf 1062939679261130788) (lf 17114783975) (lf 17114783975)) (lf 954875276826345539))) (node (node (node (lf 10000375941) (lf 112160655638556) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 11812429856) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 1062927584633028622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260711) (lf 9003056051943247773766) (lf 3260711) (lf 3260711))) (node (node (lf 11678113926) (lf 116560447045686) (lf 11678113926) (lf 11678113926)) (node (lf 8389107765) (lf 13960085659) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 747680004065984534) (lf 7047258181) (lf 7047258181)) (lf 3342709)) (node (node (lf 1677910037) (lf 7896107282434980642868) (lf 1677910037) (lf 1677910037)) (node (lf 4899528773) (lf 1108015261108060268) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 1044942872669356064) (lf 1957999) (lf 1957999)) (lf 13423108168)) (node (node (lf 8486322024707295297670) (lf 137998104985612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 7305793433487435923464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181868264) (lf 1153049058962374692) (lf 17181868264) (lf 17181868264)) (lf 1144030862041055299))) (node (node (node (lf 11208302727) (lf 8264952078723155656732) (lf 11208302727) (lf 11208302727)) (node (lf 1098977826827436180) (lf 138004682096672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 140747018272782) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 29139004497941) (lf 117661971955796) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341879) (lf 16846028856) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041038983332) (lf 1107967979624529942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441023)) (node (node (lf 84122707067016) (lf 7822338331533634011208) (lf 84122707067016) (lf 84122707067016)) (node (lf 114912455598217) (lf 8707502788712033533960) (lf 114912455598217) (lf 114912455598217)) (node (lf 24696963176) (lf 1062977062656868384) (lf 24696963176) (lf 24696963176)) (lf 16912769148)) (node (node (lf 11611234443) (lf 85221680873486) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 9076861008551869251592) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 9002902911963730853926) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9297861658262689251352))) (node (node (node (lf 109960357789828) (lf 9298167905236374257692) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107989974220161174) (lf 1130531060825522212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139653010940118) (lf 738671705165398036) (lf 139653010940118) (lf 139653010940118)) (lf 3375437)) (node (node (lf 117110136316053) (lf 8264952087519248678956) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 1130533261996294212) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1098968476816801824) (lf 16577781927) (lf 16577781927)) (lf 954870333587488792)) (node (node (lf 990895282651873428) (lf 137997836353544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12249124504285601153036) (lf 74770549047304) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980549845) (lf 8781397866791225835556) (lf 16980549845) (lf 16980549845)) (lf 1008913530458210348)) (node (node (lf 130303739076749) (lf 140747891392526) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272585) (lf 1071933684510359564) (lf 6510272585) (lf 6510272585)) (node (lf 2105599) (lf 1062977067220303976) (lf 2105599) (lf 2105599)) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 548871) (lf 9371720692151699734552) (lf 548871) (lf 548871)) (node (lf 61026049777679) (lf 96767426330644) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704851481) (lf 936838891842076684) (lf 5704851481) (lf 5704851481)) (node (lf 2105569) (lf 140750642249784) (lf 2105569) (lf 2105569))) (node (node (lf 9597722763) (lf 100067101294636) (lf 9597722763) (lf 9597722763)) (node (lf 3825655833) (lf 1130537657895387172) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474257) (lf 1062930883167911956) (lf 141302345474257) (lf 141302345474257)) (lf 3408207)) (node (node (lf 7822122132367603810436) (lf 7822320301741961707564) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1630403) (lf 140754334285892) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 882796790993436704) (lf 15638257865) (lf 15638257865)) (lf 10469531676)) (node (node (lf 6509830173) (lf 96767426232328) (lf 6509830173) (lf 6509830173)) (node (lf 130306155323589) (lf 1062924286098145288) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664461493) (lf 114361021792292) (lf 139104664461493) (lf 139104664461493)) (lf 954870335063883822))) (node (node (node (lf 7158066364012550996100) (lf 7896161310237346398232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879694508) (lf 138002669158422) (lf 11879694508) (lf 11879694508)) (node (lf 2056413) (lf 1153051256375050252) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 9002902928456405270596) (lf 3162391) (lf 3162391))) (node (node (lf 918820095354028164) (lf 139649654702126) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564827) (lf 1071947981182058534) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 891794094777892884) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 118209782145171) (lf 8265060175009817395246) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172895966150788) (lf 17181925584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900154029) (lf 107756703383584) (lf 130307900154029) (lf 130307900154029)) (lf 1144000075715338268)) (node (node (lf 1026919682161262724) (lf 1130537656016338952) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027423944) (lf 8781397851398063046664) (lf 14027423944) (lf 14027423944)) (node (lf 16577650871) (lf 8560172045895129923620) (lf 16577650871) (lf 16577650871)) (lf 1008918479804039244))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 107762541953056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321693) (lf 936838891976294414) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 140753059315816) (lf 3440941) (lf 3440941))) (node (node (lf 2214699017) (lf 112163608428616) (lf 2214699017) (lf 2214699017)) (node (lf 1548461) (lf 129754184507500) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 1107967979624333334) (lf 6778560549) (lf 6778560549)) (lf 3219847)) (node (node (lf 3825410071) (lf 7896161325630509187124) (lf 3825410071) (lf 3825410071)) (node (lf 7047028805) (lf 140754334629998) (lf 7047028805) (lf 7047028805)) (node (lf 140203773485231) (lf 114362497417248) (lf 140203773485231) (lf 140203773485231)) (lf 13691805772)) (node (node (lf 7046897703) (lf 1044920335097200652) (lf 7046897703) (lf 7046897703)) (node (lf 64327135043605) (lf 936857583271591944) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 1044931881714122790) (lf 2056435) (lf 2056435)) (lf 1135030264486920288))) (node (node (node (lf 11208417415) (lf 9371846795140289593372) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 1130494776941264932) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353181) (lf 8560181040999756775438) (lf 16980353181) (lf 16980353181)) (lf 3522875)) (node (node (lf 83418980840614172431630340) (lf 138552827412566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292335) (lf 130852286480440) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 140751448227862) (lf 7986798663) (lf 7986798663)) (lf 10939990040)) (node (node (lf 1269907) (lf 9371909876321398472788) (lf 1269907) (lf 1269907)) (node (lf 1044945627757707400) (lf 666607515399782408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662547) (lf 140753326932000) (lf 16443662547) (lf 16443662547)) (lf 17047249022)) (node (node (lf 59926403915789) (lf 1130511268139532302) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 8781289767206029213708) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544902398014) (lf 9076861025044543668262) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 7896017195049270280216) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1130531059751780372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549285556453179416) (lf 114361021595660) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3285391) (lf 1107994367903711288) (lf 3285391) (lf 3285391))) (node (node (lf 1946263563) (lf 117659287601196) (lf 1946263563) (lf 1946263563)) (node (lf 499755) (lf 91269867438118) (lf 499755) (lf 499755)) (node (lf 1153045214564942032) (lf 792723704303091732) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178841)) (node (node (lf 7822230220957885309060) (lf 8265060173910305767468) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97926681115943860034904130) (lf 1062958374113345606) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040960235) (lf 1062940778772611104) (lf 16040960235) (lf 16040960235)) (lf 783715955829489692)) (node (node (lf 1351843) (lf 882790748243132424) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 6125057697579801018376) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975031351) (lf 1098975077108449316) (lf 69826975031351) (lf 69826975031351)) (lf 963877534721294388))) (node (node (node (lf 4630618117) (lf 9371954879332323426328) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 1130534358420930582) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 8781316789903305113614) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 1153049061109858372) (lf 3391773) (lf 3391773))) (node (node (lf 918828892453707908) (lf 116560312827956) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2056371) (lf 140754334040102) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 8560181044298291658772) (lf 1925315) (lf 1925315)) (lf 3375473)) (node (node (lf 963870386017198226) (lf 9371954891426951331886) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 118210990497927) (lf 1130537662458789992) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127393965) (lf 129749620293664) (lf 139104127393965) (lf 139104127393965)) (lf 13087637548)) (node (node (lf 88859811120685952352403462) (lf 140754333794312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1044931879700856840) (lf 5839167571) (lf 5839167571)) (node (lf 17249001705) (lf 9076689887159191650340) (lf 17249001705) (lf 17249001705)) (lf 1144026468625399884))) (node (node (node (lf 1543626759) (lf 7895981168451274506268) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573477) (lf 13959913504) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 7305658328797149446158) (lf 8389369933) (lf 8389369933)) (node (lf 3408175) (lf 140753864622196) (lf 3408175) (lf 3408175))) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 138005085290612) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 936838892513165334) (lf 15638241445) (lf 15638241445)) (lf 3441021)) (node (node (lf 3825410069) (lf 9298167918430513791028) (lf 3825410069) (lf 3825410069)) (node (lf 114912455614661) (lf 5460866824533992112136) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407344877742) (lf 140750776483872) (lf 131407344877742) (lf 131407344877742)) (lf 14362001443)) (node (node (lf 7046733833) (lf 1071933684510318604) (lf 7046733833) (lf 7046733833)) (node (lf 134704470204565) (lf 9002902895471056437256) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 891803990382542886) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 85772107743256))) (node (node (node (lf 204809) (lf 9298077833243826683932) (lf 204809) (lf 204809)) (node (lf 93696104730989123407855638) (lf 882795697320525860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 8781695092272004923406) (lf 8523620447) (lf 8523620447)) (lf 3195205)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (node (lf 17248526513) (lf 17181925432) (lf 17248526513) (lf 17248526513)) (node (lf 16577798375) (lf 96768029392928) (lf 16577798375) (lf 16577798375)) (lf 878296495538143256)) (node (node (lf 85837127663781805736280084) (lf 1130480481410842632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758980235) (lf 675614714654539784) (lf 13758980235) (lf 13758980235)) (node (lf 68727329169461) (lf 140753998102560) (lf 68727329169461) (lf 68727329169461)) (lf 900814494413422636)) (node (node (lf 11068532865973856010252) (lf 1044920335231418382) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 999917328870719638) (lf 8707538819708075819020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099734106302) (lf 1153056755678101542) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 7896026202248525037592) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 1130534358286712852) (lf 97318524477583) (lf 97318524477583)) (node (lf 761931) (lf 1071933684510556172) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 1071984262045827128) (lf 3416479) (lf 3416479))) (node (node (lf 42334217805837) (lf 98967723868206) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558540946620442) (lf 891803996086911014) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942183) (lf 936838892378947604) (lf 942183) (lf 942183)) (lf 3342681)) (node (node (lf 84023517546404981246148614) (lf 9298167914032467279916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117111747322053) (lf 1130537660177088582) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 140748628738080) (lf 1941613) (lf 1941613)) (lf 918820090991370268)) (node (node (lf 1351717) (lf 114359612276744) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 8560027915313891016712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783987) (lf 891802890870915108) (lf 17114783987) (lf 17114783987)) (lf 954873085252239432))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 137999715434528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728667) (lf 882783596853854222) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 1062963874557165638) (lf 3522845) (lf 3522845))) (node (node (lf 9597698182) (lf 139650057355316) (lf 9597698182) (lf 9597698182)) (node (lf 1548349) (lf 138001864065092) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 9076861015148939018260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506545)) (node (node (lf 1253401) (lf 7896026217641687826484) (lf 1253401) (lf 1253401)) (node (lf 8486466154191170060422) (lf 1130534364192292972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930401964) (lf 17180327968) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 12080144436)) (node (node (lf 1035927981531652258) (lf 1130494775330652172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309215443) (lf 1062924286098341896) (lf 16309215443) (lf 16309215443)) (node (lf 17181884660) (lf 1107999868549251108) (lf 17181884660) (lf 17181884660)) (lf 1008922877850550356))) (node (node (node (lf 4765048839) (lf 7379508363183486566428) (lf 4765048839) (lf 4765048839)) (node (lf 846776247694688404) (lf 129752774836256) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101305037) (lf 1071953477867782158) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 1153055660998295662) (lf 3375413) (lf 3375413))) (node (node (lf 1220629) (lf 123158993305676) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 108862053597240) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 891795194289520662) (lf 16443547845) (lf 16443547845)) (lf 3359103)) (node (node (lf 84122774184073) (lf 8265096208204882935862) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912455614601) (lf 639585916024897544) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976937) (lf 134154378182688) (lf 7449976937) (lf 7449976937)) (lf 15033720928)) (node (node (lf 1400875) (lf 140754333827084) (lf 1400875) (lf 1400875)) (node (lf 1098995421161226388) (lf 8707908112678497615880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345131228) (lf 140748628885542) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 7822122132363240767512))) (node (node (node (lf 110511187370117) (lf 9298113862040845713436) (lf 110511187370117) (lf 110511187370117)) (node (lf 135801968320663) (lf 114360216412196) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321431) (lf 1153052356020912142) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 117108525703317) (lf 7379508371979579588652) (lf 117108525703317) (lf 117108525703317)) (node (lf 140750240579760) (lf 1044942876092203076) (lf 140750240579760) (lf 140750240579760)) (node (lf 16040911047) (lf 1044925280483049504) (lf 16040911047) (lf 16040911047)) (lf 900809545872900120)) (node (node (lf 121506572181645) (lf 698140414741495816) (lf 121506572181645) (lf 121506572181645)) (node (lf 12249124504285601153092) (lf 738665108095631368) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662517) (lf 936839992964333604) (lf 16443662517) (lf 16443662517)) (lf 954870334929666092)) (node (node (lf 97318390243469) (lf 1071941932995690510) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272597) (lf 76969572302860) (lf 6510272597) (lf 6510272597)) (node (lf 17249067261) (lf 127557308907624) (lf 17249067261) (lf 17249067261)) (lf 6641602569237720039448)))) (node (node (node (node (lf 1335435) (lf 9371846792941266337816) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 1130494776001740822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825608356753915930) (lf 8707754992490189996044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3383707) (lf 140753326932024) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 116559910174766) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548443) (lf 1044926383417786406) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 9002758786880050085908) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 118207768879251) (lf 8264952088618760306734) (lf 118207768879251) (lf 118207768879251)) (node (lf 8412670172896167502018) (lf 138004548681836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315497005) (lf 129754184122400) (lf 7315497005) (lf 7315497005)) (lf 1008913529384468508)) (node (node (lf 125906229502117) (lf 1062934733338279944) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449665551) (lf 792724803009429512) (lf 7449665551) (lf 7449665551)) (node (lf 17114783959) (lf 1071946878650089508) (lf 17114783959) (lf 17114783959)) (lf 954875284275494988))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 16845766688) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 1071934784021987342) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 9076861042636729712710) (lf 3424553) (lf 3424553))) (node (node (lf 95667109314694) (lf 117659958689846) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094009373) (lf 16846028976) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 96767089836054) (lf 7852630117) (lf 7852630117)) (lf 3309943)) (node (node (lf 31338296188951) (lf 8265042163909842763828) (lf 31338296188951) (lf 31338296188951)) (node (lf 57729259987013) (lf 1130538762238869612) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040495) (lf 1062957271447273504) (lf 1040495) (lf 1040495)) (lf 13422362691)) (node (node (lf 3825524773) (lf 882790748511567884) (lf 3825524773) (lf 3825524773)) (node (lf 1744981) (lf 936856483759947784) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 9003074047650059616292) (lf 1024123) (lf 1024123)) (lf 1144030866671910996))) (node (node (node (lf 13355786375) (lf 7822239228152575868956) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319459988) (lf 138005084799008) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353237) (lf 7305793436785970806798) (lf 16980353237) (lf 16980353237)) (lf 3277113)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 127553751547960) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 140747555143702) (lf 1892455) (lf 1892455)) (lf 3473791)) (node (node (lf 10268885128) (lf 7896161336625625464904) (lf 10268885128) (lf 10268885128)) (node (lf 128106595131529) (lf 8781289765007005958152) (lf 128106595131529) (lf 128106595131529)) (node (lf 24696946792) (lf 1108013059601661984) (lf 24696946792) (lf 24696946792)) (lf 16912449603)) (node (node (lf 15772000427) (lf 738675560569667598) (lf 15772000427) (lf 15772000427)) (node (lf 7986667591) (lf 1153051256106614792) (lf 7986667591) (lf 7986667591)) (node (lf 9335178535360133824700) (lf 1153030367398641702) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 9371648634557661675544))) (node (node (node (lf 900803497552822404) (lf 9371954881531346681884) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1107986125593821334) (lf 1062939682415673380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 747678904554356756) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 99516339626117) (lf 9297969755648862617644) (lf 99516339626117) (lf 99516339626117)) (node (lf 581699) (lf 1071964473856475204) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1107975676205760544) (lf 15503777959) (lf 15503777959)) (lf 1134996726496591896)) (node (node (lf 990895282651873420) (lf 738675560167014408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100344827939107644646129676) (lf 882780298318970888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549813) (lf 1153012775078117412) (lf 16980549813) (lf 16980549813)) (lf 1135001675037114412)) (node (node (lf 8707709976289488486564) (lf 140754333843470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510272537) (lf 1107962482066194444) (lf 6510272537) (lf 6510272537)) (node (lf 17249067233) (lf 1099008063262589036) (lf 17249067233) (lf 17249067233)) (lf 7822194189957278826520))))))
set_option maxRecDepth 524288 in
private def p24748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a442094f91842e3bda7c7c4a90956009a7c6cef7042e3e2e62380c519e90f9e1f3843c9f1304940af4f8784c206ea7c2c597096d3e0e0268f748d570d44285433987ba0ce224cc6c70d561262339c1910375184e30986729f03169c19c4f7f838a36627becdb50b6236e27bdc1e3056916560ba810c8b23165424b85909ef300ac7b64f779b660e7c6234f739ee636da7bac2ff09ce0f7c1964f738b5e36e27b8c2191ded3dbe1cf8db29edb0bf426183c106250fd61e08db487e70fcc21583f49ed701ac73d4f6987620fc27b3c3c306250a061408f67022d154e1828552822b0bfc19681151ecf3d7c33c428189ce0f94196427f84fe0a8c1404dfb806a37ea7b2c04f02293d8e007800b02553d86005812c86630c1c1984f5f8d5a18a212fc0650669097612f829b04b93d7622a8f5b88ee122a764c06b1d9104ce0aa814d190504be0998017025d3bee2d08efa9eb33d647ad8cf7039634b27adc1cf03a233c27accb8516fa07345bb4f57831e00fc0d04f559eaa320c0a38c789eab053c09e8cc08a77033c08245378a76127429b4f538b7e113c04a85dd0a4207b47a8c6d10c931ad43244f4f8b560f527a6c4db03510f261e4843c9e9714fc30b4f49810e02927a3c2e704f13d16067812c9e87126c24e854c9e8319fc36686869e771f8c0c488a298d702d42a18c6a9cfb08342e08e7c8c8b3cec3224f3f8c0614ca629c0cf0215303e6078c529e7b040412d4dfb810e02a26fbcdf91bf6155c6fb4f3b8d9a1b6a0dec4fd03793ce630384909e6f16fc2a28f0e8dc30c1422a8457064d124e7848f368923124c21084908ccf1b8414b866b0ccd09be13786dd8dba1976361865c9e6f1fc40c1884282ff05940bf4f3585c61532607c0c3181d3cce0b48165014d0ece1d9856a9e6319dc35cc6c70d713cbe04380b69e5b064c0ee80269e570b8c1784f29803212da793c2ff00ae0cb2792c22b05693c8e0c884f9096d2866575823d143139be2df8e6e9d7b062c75e819a86230bf41884f218d8a19d278fc42908760e522e7c5bf0b9d3c7602d807a9e37031c6074f198b7e0af42e74f178b12176a78ac0cf020d02be1b5844306f102ae055800d015d3c4e22e831707293c3617285c50b2e17f42f845dd858214842e9410f8b8a0b9423c85ff0be213d416584590bba143c087438188f23c321bdc37b082e0e02788c5c308be15f42ef4f0f889e146c7374f0d8b8a17fc785c2e50be53c260c481870f9d0bee23185dc821f170c2ed85dd0aca134425b41098212003c08742f985f60a6417c40838106002c040460b808a0c82304c01d002e02da1c2c0090c161822044c089070a02a2782c0691e093c1e2e285970be210ac2b54eeb890617a474dce670d41001e1128e9a8003001c0008eea9e0b0c1c1f584fb067117d617585f49e07133418f4f01899e142a77fc2171dfb064427f81b89df70ba42f74ef989e606ea77bc19109e606e277ac5850b711a4e115827a8c1f183c349840e9dcf059477345f58b8a17d232fc6ad0cbd3bce0c881b493f3104423f83a88d770c140c78047004d039e1d8843c800b001400080e68c471b1c31146138c261aea4fbc9f913ee10f275bc4db008e0c8a073c0e71d6e103a778c355103b13c4771463b8786207230ac6150c753bbe0b4808a9ddb085410882b49dd7103c75c83129dd31ab43494ee7887a0a840c04333860e0cca771c307066939ee1838ee28d1339ec3444ee58a1e152a771c4ff06693b8627e81ba9dbf033c0954edd874a122a76dc2d302f93b6607780fb004d05f6230817c9daf11741e94ed5860e0ce2769cec309053b060b28ec09da3064427f81bc9d9f0b1c17a4ebf82ca3afa342c6d90d09189635686249d6f3adc3114ecd8b861772765c6c70cdd3b2627f81ba9d8f18bc35146198c321a22762c6cd0c893b0e73586a29d6305947584ec188ca3afe164817e9d7b19cc34f86389d77103c75cc66f1d6f1b1c348463588ca18d275ac65b0d8618c2758c4671d6117be2e285ee9d6705a405b4eb185ae05fa757c50f0a653a8e751855a8daf196c36186ce8caf1b5c36c86569d5b076c10f4eab894e12b42a54ea9893612742a54ea78c361b4a749c08d0a2e3a4a2f1c53f0bc63a962ae8ea38dae1b643574ea19d0a147474fc6d10ab61ace30c86b29d0b0afc7424e9d9cce1b222f1c5c108ea14fc2f14e9b858e0bc274cc2ab04453a5e050817e9d2b064c0ca82b49d27076c1004e91853a088a747c5c305aa14bc2ef46558b7e1952746c05900fa003405b462f8d9a18ba32cc6cd0cb13a2e184830b087939b6736855e9d13035c2b683d49d0f14740f64e8588a614742e94e6384561b2e0ed82cd0569187e0b1845302dd185e2df82c10a3a156c35786b10c3e185c34286cb0ba610547314e8390761fa44558e81859e03d472e4e7f82fe05ec167810a8cab114c2e8455389ae0c922a8c551094a154a05dc0bb002a02f230ec61d0ca939f673b85e89cf71ad436f4e798242057a73bc6df0ca71ad43294e75841a1abc326c6d90c9939ce06780269ce30ec41ea4e6f8ab6174c736c6b11cd71b343654e6980b202da733c6d90dad399636b86df0c3e186436486890ba6398e20b83a29cc30b14178463582ca028c169817e8c37186c31a4e5f88da120a0bec16501ee05f272ec16502f9396e28a82b10879) (q (ReplayFast.packedGroup 6 0x17042f545e78b82179a335c5bf1d0917462df85d08ba716fc2e945e98b8217a2314c3470c5118de33586368d331aa4353468b8d521a2a341c6a90d05184634f86108d031ad434046418d6a1902310c6b50c41196e361865a8c7f1b0c31f46638d9a198a306c6cd0c1919fe366867e8ccb1b64332441f8d3a107a332c699083d198e34d841e852f199414b460d8cc60a5a004c60d0011184630880089b3312b42994d8789ee0cc26bbc3431f05097e183825e999f063c7a643b38b8e0eca17dc5c305f5182e182860a800f0b8c0034c978b8a3c2a623c3051e0529e62798f0081ab059c06a456b8b8e15aa2f6c5c50bd917c62e285f08be717142f941b9832206e20dbc191036d0dc6184837082f305940bc417b82ca05ea0c0c165030106a60c781a8834f063c0d341a3831e068a0d2c18f03490c861828320864f0c1419345158b9214522edc5c30bb517662e185d88baf170c2eb4337860e0cda11bc195046d0ef618583bc8343063c0d045df8b86177a32ac2c30ca90c8e1828322863f0c1418f469780ce1a5a53bc4fb1b611b1e0318f908d5b01ac768466f860a3ada315c4631d1d16461c4832284230aac152827a817b009c25481b881170ec41f64081810236ac04580571aee16443158051188e016c35680bc8103020409b862b0b22016c7cf807881030204315859100b639ec10840818c5602042c8833980b600dc0dac15700f1020631581b51aee13fc04083531b4a0cec183859100b6325c1e186290cde1b1c34883388d8b15942d4467580b601e22c8cccf0b2201546d5862b0cea013c62384ff1b0e1afe02e8191042e06e2356c2171b0d19ee7b68eb9082519d66678d7700a616460408d991eee361c0c8808b09fe18ac02f81b9043236cc7648261199e36640a386751b6e0f8c2c846758322022c27f862b00be3b241838f8086730ce4207462980623d9a2fac1050b270074052428180be06ee27b8ee28117022c7ce81bb199e18ac01b805b011604dc03c41bb9f36022a08cc2e71cc5022e0408d991eee18ac02e8191010236ac27082ff0682022c1408157199e0f8419686790d5a18a42c984fd0376098408c45938c5602046d5834101160a040ab8ccf07c2138417f832d0cf21ab43148d991b6e099c08c456188460fb2140c1b51aee18ac02e8695011509d623d85f48117022c108cd77036b02040e38d98811736ac0408d990682325c27082ff0c56064402e808b199e03341f08281065a36dc33c84fd1edd022e315805d032236ac77080810682325c2708a7914ee1a5c6c38db707be3dd433d86750d3e1b1435f868f081e0efc1e283c31b7236d46d284d7060a00ec19381b504c209d4138811d0b26009c2b0808b044e0bbc79682b481170dbc1828191036608641088217096e022c1c78514836b18ac6c3805d032206d46d54ee19b3202047708f77838e35da775c4f50a1e12da770c0810682325c27082ff0c56064402e8ee11b6e13f47758ccf07c20cb433c8f6f8d5a18a47c38f6e9dd7325c7708db70c56017434b4ee181020d041ef8f750cea1b14347840f07863694315803b172b017403c46c188de3baa34bc19104ee3b82140c2ff05010e161c286768c5702045ca81d11b31164608c85910c5519a634b81168b2319a429f86c10b213dce10b80ba9ecf0bf425e8f66879b0bfc7b943c9879a0f22189c2fd062506d67bb81b4837b019c0c8827703793dde10b82191eed3dce1f0832c9edf033409e811687cf0fa41f34db1860e01a41f58336901b11741ea44e789e20cd61838334810320346d884f101020cec18384e7066b017c19a44e79ede139c6bb4f6f9b622034278830701020cec0358334980f13b4285480d9b563dbc7b98b9500b2311c6d88c07101a36aa7b9cdab068602027b7cdab01020cec1a1833d172a369467ac03b00f9301e2768f6e901b020419e8da51b620cec266850a8cc3130c1e38570892b1b6433082968103020424a806b1aee017c273cf7f172912560408dab05fe01246cc849500b601746678d7704c613ac0a38fa2892b36645ca8f95172a018c7c5428187ca099c14040819b623e345ca8fad01010fd617e814f09290f6e17e849481033e345ca8db11b5636641fa880d199e020403c835f006e369464b814f09ce0f6c6bb480d80aa020403c880d06be00dc6d28c97028e0f847d243f59b3236ac09b8c0706be36941fa8157192e3e9c273c2ff032213cc0dd826104ee36dc27383df09290fd66d58c0706be369409b8d99199e01541f0880d07ea139c7b943f585fe0cb433a8f7d0d8a36dc34785ad07ea103a406c26104c62032603cd9919ea01f401a8c070186361c6238f911f4d3eb618384f106b20cd27d5c1911d913ea62d3827e9df3055c03f480d9aee064477c43db9b4a366464b83c31f5236dc2d68db504ba090440683d787ae108c1ed4fa989d60bfc1ef826509291a5601b8078892b0f0c018840f0d221a54363869f0cde1afc18984950b253e9e6bb8f7309d6015c1ef82651eea3df633d869f0d7e164c2b18f7c9f4b03341e18117081e1a5e31586690d2d3e8e1f0832d0cf21ab431481189f43169c1f94f9f806e3e7664b814b19e93e6e0a08cf4864b0c141924f99893a153a7cbc433085a0fb2313c6c50c4d3e367c68db09f2b07146bb4f8d9b3207146bb8f8d1b0d3e4e33783c30d8e) (ReplayFast.packedGroup 6 0x922812c6d90a82408e2fe88d0a03f0b1c80f5021858e03d480fc16102f2056c01a8e7ea03b180c17c501b858e180c8014fed9fda175280cc22b04b5405e26983249fc308a47f050158a7e3a8a809cfc306ed3f862b78fe0a02303f41ea500f8a360dda7f0c2bd1fc21742806c4f9036d0ed623c848a81ab0ed406a500b8a7e17a2804c4d5034d401e17282f4a00b0b942fe8ecea0073ac423381fb1d993f5616382251fa940061d883ee9fff15b412d426d835a09b27fec4591f953fee1b583a29ff315047514ff78c0e3fd61d384909b4b36942f44ff385ca17f417b4ea39d4617a27f8c67f06f93dde27a8f769fdf0b841784fed8a36231a7f5c51d0cd63d440f446678b82163c11486669fd30b7c44d4fe789f60cc27f2c5450bd13f8e06e816e9fc31b5c1244fdf8bd21a241d14fdd854a07fa7edc1011cb93f662bf85da9faf15f42ed46678cce17aa7eac2e305ed3f4e17182209fa3116c7814fcf8b1e179a7e6c6070d193f2e23b848c9f8b3f141bc4fc98572112404b8fc781c605ca346c4550919187630e868c9f8b1a043194fc38d061b4a7e0c6d10d020df27dfc2e11cc13ef602181a09f772d4460481cb18293ee626781a29f6f116c75f4fb585c20bd27d9c1571e893ec60a783c300623aec1894faf899e3e9e01c81a49b570d646d54177807a04340b28177087939ce0308e7281a7034c0134297841a194c14b4fa5807a02a27d1c4790be13c5e1e38f169d2f0f7409a4e1d892a190c0f64de7807e06925eec4d9034509fe17682b4801300245ee8e1d04fe07146f346ab899a1aaa700c4db1d2d09fe13f8e008ad315a411b4595807a165208cc1b9023219ca6e0c04309b209540d34b3f89b6011c193427f84fe086427c8f9904fe086427c81b9001606dc0048bdd04fe2cfc59e8e1d039637040d281a703ea07c411582b505d2154277fc217044d3a5e02383249ca713341ad8590822f011c08b4e51808a3a5a2c8c0410b21107e1be8681083d2076034881c9c7f131c188425f89e2097a639c36d0a293096115827c84ff394c6128e011f4e3944005800917ba09fc7d2425f86aa097a13fc6c718e60e7c13f8e3e984b394c7d18eff18493eb6278850a9f4f00247d78bdc9dff00245ee8fad1c7e3bfc0608c729dff00245ee8eff1f4e394277fc06500122f740e48de71dfe38027d6c00917ba0e7c6398fad1ca23ebe0e88e1c9f5b00245ee8fa79c021b1c7d2cde7038a38727d1c00917ba3e8c6e081cb1c393e8e70e800917ba07447008e5103ee32da03fc05d00fd3dce26c81a69c9708ac173827c9c63047c06a4ceb8072017408b4cb7899e06921cec42b091509fe7788e4a836b0f0c189418b8b0a0f5a08bc4f3099e045633981b9034e04640d240cd89b6069a004c0091c01021616382f1054a0802004c1151bce3b447298f7318e6002413f404f80760d7403e402d89b60692004c1151bce01740048c25006a01f41ab8e4a801304546f38fab04c201740da8cb71ee631cc042802d1c960d5c6d8807d01060f7401d8039026e04947188dc119d60bf40c5804f019a002408b4115873a39447d1811493f307dc0d24115822a016c03e80391c3a06fc6e04115873a39446758fa5036a32dc09e80cd13f213ac1f081149f3704f46b2c3cd07c2183e3078678870b0334042802d05fe0e141e64cf5807206824fcc33b13f239441a083471c7e38c402f8cf493f30cec7b98c7313f238c419e8e3f00be01f401a8c25018635924fcc33b1ee631cc2668f9d180e017c729827f873e38fa0dac03704fe33ac02d81b484ff359408880371c963e6c71f83f307c227e472883611d42379c70e827f04c622fa4fccf9b1c7e0f8408883f31c9605041a084e1079a045433b867900063b2c77488cb06ba38c425e831106e627e27cdce4b006e017c7cd4fa59c7e3e7e02f8fac9ee738747cf8e51038e3dcc6f34f9f9f3e3e8e1b08e4a9f3f016403e80391b8238740e681bf1ca21b1c6f34f9d80760d7c03e4f9b86ae01f210dc0f5059e119472e40b9843602e21cec1c71c390e5e1cb8425073933461f08cd0879b01541e64f958ae612da7c9c2e105e53e4611582569f1b13f40dc4f8b83c612da7c3c2c504b13b261e78326999b3b246664f838b0a0f427c0c4651e053dfe10282269efb3ba433c4f019eea0f7c7804f779d5616a27b7c2e305e93d9e7c986289ea711541e94f4d88aa10f278bc4c306253c3e465811311713c2e26683229e070b2472e4cd187be3342780c6791dd210426dbcdb71b013b861e9843307293b4602e8db49d930f841f18dae9d6f0c8c19084d707a93a8602e807c9d2f0f3c2a9433380be0cca6d5c05f1b553a3e279850a86df0dbc7774a7394e629d421e40099ebe0022743c4c90a153a1602d812c8acb16f42b285ba9cff016c03e4e659d52301a731c60705f1396e2fd84909b7310ac1ea4db79b12071c6b84db5843213e40dc4db38b620be26d8c4ff066d36ae27883369b4b16fc732411580aa045236cc5bf1e1d1b360b28e7e8d8716fc75046b585823d4a354c5c91cb51a9e1608e868b230c142c8469f806a01e22eec5bf0bb91a762e18f16821f043c1c0416f82c605ba34dc4651d2d17562df85d48337062c0cd417182c605c20b9c16302e50c3e17e830e862b0bf418a41af831a06ba196c2ff065917962e085e48bd7))) (q (ReplayFast.packedGroup 6 0xab47dc90a30afe2ad6021825a956316b42f84a8b8b5e26b2534c34906862bc2510c0450a75281e0b381650086041a3b9ca8b15822ac43b981d1130d1dce5458ac115621dcc0c78a208ee72a2c56089b90ee62ac45038a3c8ee72a2c5608773158e0d1c8568abc940f054c0b38169140e1bac0138039144307345344a0782ce0594214843702d201dc013830509422ad40e68a69034e288450383d302da0f0c38e4a21860e2ae41828ab50862055c6e080fd1442426c56683e107821eca858c305060e0d9a55ec33b068e2ad455e90af89a6427a856c03b156942a62528534a13f0e1c1914a8b95162af27c7c3c10f3d2a2e4dc8a8b15961dcc264850b06c242a44c34acb82ce05a47c74a8b8ee6004c0088abd099210c415382ad086e2a2c285835515723acc565850f0a9612dc2cb909f0ad52b2e4f0839f159542ae1b0850a95170ac4153816909da13cc2788acb043e2ae41cf8a8a958f043c51e47738ee62b1c55a803b130e011c850ca6903962ac2563c9b9158e1dcc21d8165085210dc1868375073642840f38a690086281c1e983c3012221a2854c0c714794286214843b061a0e6c4dc8ac7053e0ac410090a0a14f043c52b50a5a14a011c01d897ea14b263c01c8a6ea1430dd44454a8b817e27823b9c29f0562080421d8167085205a456389b9214a29a40f3877321420e6a3b9ca6903ce059c0b4877306ea2af455a8305004e06442518a8b06460d740e08986a14b0a7c15882012147059c0b481a5031e1284013477382ce05a43b98775004d4286182872b004d427e2d885f08d3b117c168869c8c1f0f7c3078f74a13b025c0b8509b86160c1c1f75099888e3f8a0c5c1030315425e758803d20e5425623785c102c6111c3314587860a0c241c945798af2161c25b509383b202d473e5091888e061c8434e7d85be151473e508f88da42362238187210e422e7638482a113135c7288325014206020f7c433085a0fc20f5c1ef051e07aa843c2bf012205c2842c3ab072d420e23086010afa420616b85daa083119c820507388ce41ca36bc0f504b9092e36b824a895b134429984ad0b1541de2339076a0ff167c23d85f0a09f0b3c827507d81ee0f4a83dc12302bd17ce23c85fb05d617ca83cc45b1d0141de07a9072a0eb1804248507385ae3972838c2d71d620e3417d506f85ca17fc81d504788b2411a836c4fd036d41ae0ec86b4a0d30be4833c2e3044d419630182f4a0c7115c1d350618bfe0b2c803505f806e01f282ec2cb0c0a3ed282dc2e30592416630382f4a0af0b2c76650558c0e1232829c42307e141460318ef29b4b14fc6d2504f81ea05e2826c51b1d45410e26a81a48c3b16a42dd43a3841a18741d14fff81ae3ffa7e4c2bf1f9215bc31b86d52085411e3028ecca08b113c2e94e1d83b2387281ecf510ba540ee16282f49fd7019c7794fe9857208a41418199048a40f40f74f6f89aa068a367c2c91f69199e22a8fca821f3dbc08782f105c60b9433388d0821f043c46786cf11120b0416482c5107622ac33586c91cce3fa4468819920763faa81cc6c91cce408e16e900a9fd33dbc2fe82f89edf3dbc46882e5021e233c367888920460bd41628fe91155408e7b79022a03f0b2417a4f6f821e233c36788890a3a0b0411382e31fd222ac1628f6f0ba619ac21f844b203e20ea7b7c6cf044e0b8c444810f119e3fa445582c505ea40e441d81871edd40e636886490d92399c3678889021e233c81c86a720770a448054fe98a3a0b040cc8e8310760b2417a8fe90da219240f79039811a025476088c69fd3174c2228f6f8c0e2332741c51d0e7b0b0433580912075199e36788891136043c467851d058215047f48ff9082a39ba087c6cf1112043c15f883b057222ac233873d0cce233239ec2cb2061199e3678889021e0afc41d82b908ce0624741410f8c0640e416584630bb63ed42bf88b9115608a480388d105ba043c7b7889a821f1b3c44481d9021e233481c82cb05f6145c2e0846f0a8217a436d90450c1a02340b19046821f40e416582fb08c6176c28b86cf11121d0439e810f11a2413c44d8fe903b215147da8fcb0afe22e446588ab08e6163c333904d02c61b6c41d8ec51d820234825504f85963dba81cd039118d413644d8fe90a8a17aa81cd04911a240e432782cb0d9e22243018fb511720b7417a82e3113607640d685410411412616582e50bf20bd281cc6cf1112412433f90390c0a2334221851f06f9412e0ec81eca0731b3c444851f1d8a1b3c4449049059640e2824c08d012e411e758883aa08b3b14367888920730bd4171903903d9410e290844f0ba9410616b8ecca07f11e42fd848c8bbb113c2ee503d8cb6191a81dcf5103dd0df61b5837ca073076444d503788f2123281ac8cb20670fec46450318c023f62817c53f08ea3a8a816c5d30d9240ae733900aa04f06c47a3500b88ea402a367c6cf1076409c0c388cca04f398c81388d1044a226c2a0860701761544814c0b518ed409e16382e5204e23342ff82f4a04f1b3c0c3883aa04b10143f45021857a15bc2e846cf8d9e1fa40c488cd0c0e18d47fa4ff19d46156c20c8ff10d61407e7ed88c88d9f1b3c46786030d9e233c7f6c2c720060be2367c007113618d44638edb1192112481088ab0ade0af47f686cf0cb60b1c80f80d7204a3ed445c82290506) (q (ReplayFast.packedGroup 6 0x10dc40a834b03f2010c01f876f001619cc4bf8f1f156a0d542d683ed04fa04b409b89b30182278c4fd89e913ca276427183df07e9205656380bf087610c42148437102a277c4b9898386aa020240acac709d2072c40a835515b5205627481cb017e20524bbc4e909e609840db82190ce6002c1a5896d086210dc7d580bf087610a440a81cb13be25ce1cf8a7292db2a0c0e58ae6902b284456b44e989d22b1c1a280bf086210dc40a897700ce1a5c4b683ed06aa265a4b6c97109e63b547b889a3073e264a40ac4e909e60d1405f8971102a3eac0db8a07132520561a28111054e0ab4545827c89d30d141538429055a10dc4c184e912ee25b44b9813d1316198413c815d037e098c1a5876f214a0f4c1e1881492db0d144b644e9868a13a44b6c66100860d2a274c34509d219843b7c047069513a61a28973131e1dbc4b686610696002c2d6898b1306059c15382ad04f626a409a826509d20f741fa496d868a0a7c156866104b607e47dc476f868a0cec19e876f132500a601481ba8e2725b4061897a8c4b07ec1c680aa80530d1401486250e2628aa312c98b1396266a014c34513a6065c26a834b03f2010c01f8029034608e477f89bb214a262c4b9896d1336053c31483c30ce21894074816d12f526ee4f789bb0182271a4ddc1d1018226ea4e9c9d31336260c0e3898a93df27bc0e889e292ff07e455c85368cc328d44bf8983037e262a309c6130cc1281e10c8a06943b29040e88a5293a7274c50e4a35946a072c0e28a64946b2a3c0e08a6a94572b7c0e78a6a8e27074438949b1818a031c4d84a1d95be07245474a07873e268a4e9c1d1038a2a7a4e5c1cd03a225fa389c99b039629ea1a2c3450e26043c4e58ac7032201744e98e7b15e1272e1a28713021e281c4e589f3145628d43b78a1d152e0cf454d909f1525287621889cb13e6281c5158a350e261dbc1a2810f087610a421b81bf14e60cf4040909f14dd1c4e50389cb13e61c4c5158a3506c22a6c0df80808e270a9c1a2829f05ea059438980770c0e124a389c2a7053e0bd402e871315961c3c0dc80071e7d28461cf89e2940f05a45038e6913c5281e1a289cb02ca05a406189bb006a07ec0524a0189aa07f40d249cb854e0f6e14f82f0868b28f4508834500b6059c50381910d2e13cc76889d314c219cc7438a5b148e138c130833b06b2272c525812d1f660f7c09b83db14010d165088a3d068a2874503ca07147128764f9803702ce0a7c0b282a708520ab421b819100ba13cc4e9867304fa16b412c83d102190d165088a1d140e28e40c8805d09e6274c743835902b60d12503ca41037e281a51aca7b037e2a7a515ca2b039a071c5324a2b94d6070c5474a119482294c0e68a07946a28f44f9c0390695272e218843706b20fb24cfc4310852122a3b7c4c91f591da60b28492868b10c421b811107de10a41e98a4b148e0d14500471382ce05a4856470f82ce05a425784b1004d1aee27a854e869707e4821434587c20f0c09e882683772c740dd834514fe0d2c4cf836116520734571434ba1660d161a28039133e00fc85d89ca868b1aec6e081bb06760d2c5948b1d06aa2c3c1b0899f009a1aec508814d068a2bec1e185ad0c1e002235dc34b1652133c14f82ad0e2606ec58e8355161e0d844cf833b068a2bec59c8f790cda3c846bb8b3d0ce23ba41e0843708520f445038ae3026e07142078aa307c21aea1a5c18f068a2bec0dd8b1d02ce10c4214843702d20d2c4cf8357161e1c3c59c83d107821da4503807502ae009c515909b21451da658e81bb0696267c387834515f60d5c58784e1097a063c19d8167053e0ab40b48a11006206d43368f21079a28ac02d802709421c4e12d81a68e1f06ec58e834b133e0d5c587834515f612f419d8ae31b8228447d881c707be0f845518b3d0d771a5c515434b8a060d2c5878307216a3bf21a5c34500da140c0dd832906cd0d1658e81bb06ba267c1ad8b2903a22b8a0ddc1bb214e0d144f9806500b20d2a1a2c34515f62c7485f89cb0186295a1a5cb0f0686267a1a2d0a7068a0d244cf43458376017c19e8b0e837742f459481bb15f60d1c85341bb868a272c85e8b290562059c14f816502d20c1435d82030696009c759870f03762c3c1a0871301221dba387c9f303222a8c1588165054e2cd411182070e1e02443b4434b82d2059c35d8a7f217a2ca401d81cf133d0d1685e8b29163a42fc57d8345006a267c1a590a6868b42f45948345161e0c1c0b38169216a009c551818f038629fa1a2d0bd16520d1485350bf808242fa1a2cb1d068a0cfc4cf8afb006a42fe1c48f32a17b2c747788b0f14ae043c1a1899f1f3a0cf457d50bb818e295a85cc223044d42de01a807ca16b059c0b4819100d6009a859ca7f03962b8a05fc217017d27060b3816913813bf655181c9165102fe0b48063017d2c2e22982c30ba52bde0358efc93c3143c15382ad09923c8c2cd827c9373167c1f64773947a1dcc4dc80c70186261c02c89e095e32bc41a38b0a95e32bc41a08af696170cf458550ad8942128c013509f89a600ec1ae909ea1470f843d94acd8c060bda563c4f31d0d2b0601b815a93a7059c0b483050076009a4e0c18f0072009a4dfc5730bb51aae27886aa936726fc4e089d31366013455ec3c30c1d2ad614f82ad1f722ad48514ab9853e) (ReplayFast.packedGroup 6 0x64416680671dee36d40dc80bb138242247ac819d03e207e456582b514b229542ab8a5c938312a411582cd023a27047ac819d03ee07c40138acb16ad2706166815704ae06740fb81f11382009c5abc2b508723bba3c4cb1d0f1128e61279051036e13cc57f8c35163a2d5c0e88c3a8f132d8463881d118b9093e12782cd05ea08ac13d85a704f20b342d785ab0f12096c4fb89d2849f093c4608a39114519d67b186749473408468289fb850e1fc212ec5fd05e9093e81d824f02b6228c16688c12042341451d8a39197a099c68a85af19da3432127cb8507ba048c12790211145093e1668d051472093c5bc90ba849f28e48598d05026e055c03e90b518fe0cec20886910d1e3b2c35c8f21049e429c12e424f867608e40fc824f1a1e344c25f83c513f600142b88d07092e0d4c1968d08970b228c4608b85035a28e25c2c2cd170a23040d68d05147632f41338d150b5e34340ad8ced839a42bc6764b85859a427485a89f7170a42ee5bb81f1056a25f40e28a3aa16b0b3412d82570b6207c415a8a3b1486071c52a509d845a04d402d8b79170b40846824b7982c209345bbcb77039607146764b7796f206fc5bb47c98f92071c0e28b848f9334340e88b788f130b3411581df04f642740cf85a50b56153412c818f03e229cc15a87c90f12150452e50b39a0a06747d990a7a14e33b2857c1f1215b093415a50a7839a16c468650a59bae2ea40e58d7ea147073467650a18c36262a844c2cd172a0674844509d8456168413d506da01a41b42f7509b80ba19ca849c54521252b8e2308ae2a13341b43568ef300ce0fca849c0b5041d422601b8256a10311cc52950478aa235aa0e9c1ad03a541162c280fd04b939a627a85a88c6739a43194fe588ea3f92810c1ad118140562c685b681d32244545884281cb03a400180e4a023108c219839aa0073a9c4c541df8b92077c15a419f859a067c2c1825884d309a41044fff80b201f27f1c6a711213f6e28e81d903d13f3e1d58d1a9c7f028c71f4e7f82c239fc0ad4f8b88a60b0c7c5816e9f67067407c825c9f4b17747e18ada98a331448288dc49f3306b46824f8b9d4e19527c2c6490c6530d605d8b1d186903c607880ff004d3de60498e6895b7113c2908ada9ee3008405b4f678ce6088a79fc45d1d153cf624d8f989e5306ac3494f1f80ce06e278bcd6b1ac2155c6b342b185560a741588b449dff128c25082ab053a078412d8259008603b40134efd8896174a117c22f0ad539b62848e6c8c27184c4fd4eeb84b2096c02181a4921f14744874ec98ada16142e88655089621d274dc44f08a621b213ac59f04e939ee1168026952714b40cf85090b062a4a736c5830b712a8e22e831715460f42626c1ad189939a6340837c9c7f11940c04b3981fa2a3a10fc21f167208826d8cd510102070c6854ccf9cba3e940bf4b459d2a3e2c15a4b3d807e32da59cc0630ce52cd643a898712c12ca615a8e9503be12da58ec0b511452c4e0208326961f11946ad838d02fd2bfe02e8ef295f70ea46ad4af1889614742e94ae38202060256fc549096d2b6e04a837c95af077c6394abd8caa035c2b683d69573077c28a49f9807e27e24bfc2cf12fd2ad628d8e6d15352a8e2198392953f0b3408080a303012a6e28d9044952f03f41eb4a9386321372547c31707ad2a2e33584531d4e421a53fc4b714e606cc13d4a7b8a3a359a539c59b0b4a12da535c2df1ff11b062e086c094cb0d8474744e38692138a52bc3471ecd272e2c289ca863f135c18f4a5385be3f92525c2cb20c929060c29098947b11d48494a3585aa400a515c2bb1fc506d601881b4942b0afc4ef49b385ba26ca4cbc2d1132d262e161898a92ef017c4bb4a11806638fa503c44b204128061a48f7893f700c478b49f780b63eca4bfc4611fb51a6e0b2869a82fb0b240be41a989aa06a2128c25112fd25ce26b8972805b011c01649ef8596411a4f4c467210101ae0358db093cb011c66749e385ca325c77585f093c3110c24149df88a242724eec46f202927660bf90970151272e1158f3c938f0b0c229862f1cd605bc7ff86549377112c06f82c302dd26ce2398fce936311e417485f0863f0c7c232908893531134843498788a2261a24ac58507a909a673385e90bca106c13484948bcf3a6c2f3499b8b0a40424cbc57f0bb1262e22981708a5f14bc17d4987812605c20fec59d1f0906a601f81fd035125fe068856892ef0d5c85b4973808a3b224b6c05b019e055c098481589ee152a3b9c9b1136a03044ee463b948e0cf4525457980363ca2274c35b215d138e0a6863a87eb0d3c02543459da6174a025c3870cdd00a60dd802900961dcc05fc03f1401012e1a290a1130d00a60dd8029009602fc1a28660817f02fc29e804b03f20d2c00582b1054e3acc85c40bf80960d1405f866109da143c264829f055a063c1a581f90086004c0d185330af2096a05fc04b09d22a9c0e28ae6809713a421d8429158e0fd405f84e300960c1c035835106aa42d457381cb150600fc1ca897e89c702fc1fa84e90b5a25b41a581f900162ad2025c3f5017e13a4025896c817f13cc6da82190036019c4f081b680972b1c19d80bf087610c421484370696010c3b7800b1ee227dc5898b45142a2bfc573804b02aa2af21fac97709e62b1c19d80bf09d2059c21882a7055a)))) (q (q (ReplayFast.packedGroup 6 0x3ef420346cf8d9e43a275ac1991a0129ee83382f48d9f29ec07482c91d6a41045d085170d9e34040cc90b312093ad644880e90332440c0468ec11d69441670f8f6f1b4129ee44880e9033229ec1658d0117432f747b785d894f706640748d0122063dbc53d8ba0a20730047ab8d00a203169c09650ff85963f5a0bdc0a102f543f62cc83b707d943ee2a28ffaa1f30af42ea4249850a092287bd073212e042a868c5a70b6d3ad629b8d67137f243c4b2851f122d243e28d890e8a5f0b54297480d85aa26fa327c80d08660e8a30fd0d10c3d0e8e22e839b07460e62306c4d50a61106e15d8eb521990e8e18b83aa841b08341d1864f08361832865c2c3219515ae01e8104846708cc13d43bb877615aa362c5bb0d8a16f287ac4ab0962152a879c01d001e029a878c01d014d195e32b82449fb711cc7ed50ef8afa18aa870c61f0caa035c87050ed857a2a6a875d0cd1d4e281a7ebc45f1fad24be29f8543125d3ad60718eb487970f2c084426f822609ba874c0e9116514a62318528a1cf15f42db50e58a7a088a871c45106f9175e28b90568a5314a42bd85d69f2b118c17d85db0a4614a47ca459589e212da2c9c03d0b2616524efd04b1f0a277a490c2db12420b7449742e985d216842fe85f0a1c315b473845f5807a17d286ac2c321a9437e0d5820884df0b742c7826f13653de67bc86d0a1bb00fc86dc4cf034d0ece11985750765436601c81a6841f1504710420b841e0a4410550d78b4e04947d48af707e543563178e6b0c3e090432a50d387560202868c2430ca9433e2c085bca19b0aec22680e302dd3a4e16184530c5e39ac74950cb96f23a9c54d4e9393163a4c2e950c98b6e16f418d859d0a15033602380cc9d6b3ad412450c7801e005c03c50c58b0212da861c35707dd34b600f8011014d31c66388d2ca1830c2c18283d09fb30b447ec50bf87522fe2832c2e30c670b4483240e981d218cc56fc2e31495151e2a38adea0a3002c0835021802a002c0544ef78042004c0524eed82d20ad258ec0351d41101e22e839b08660f620cec2cf205903a647590bf058a408431982e705ea3efc115819d01d205944bf8f7b20a23bdc3f88eed163a09ec2d385af0b56096c12c89f71e8a00b4034836711be101c4664eed82ca3bb428e8a58a17f0b14810822b033a03a4816c0f51396413a7e1c37b1f861772810c633205a0bac810502d833a03a44bf88c1112223b446f82dd05821474225902ca17b0a1c66050bb80be01f2828d051125142d63648654a1670b7481750af8a0a157a853c3b121430c5c76b505189a214ca7f8c2c10a3a1a9c7a885ce91e3095c47881a49fc713542994fdb8b1e17aa2c1c22b0b0615dc53f4f7b8b923dea794c3b108ba0c5c1e84e9f894a14ca6f3c45d1ce12cd627c867281cf117407346438afe17dc4f446338c66180c32146338c6617f432147a38f461e9c01341018b0a118408049cb91e2379c12b46338c660b3c0ce8891114623ac74f82e1139623b416081d911be14742a0844b166a1b242e94e9f918223b41608ae38b7e07642a0826920a126a62ee8f51124d23c612b84d904b5190e31986430afe27a2321c633059e401c32141e984b20ad40cb81d703d1190e475819d0c660b3c44888f10582228c0ec88ed0a3a15045718b350c861b247f189a90ba52cd65d185bf1cce193413485e5041223042c68f2895c715040ec82c10b7e0a8c17082591182065c13486431fb504060808e7091e318cc167900711e126a6046844b15c6237a478c19d1122228c47588ed058214742a08e9f11e124a612c84d51dd5249e04a852103d523c62b685d50896161446f4633908603a430186328d3b11440498cec8c67067431980e905a23fc434e85d90bb6145c2318b35112118ce0748603033a23c404880e905a23fc434e85d90bb624a428b843f08c626a43198926966b0afc04881d9166a42767c281eca113135475745e98bd2174a828c51d0d5e156a134c2df0c9a09a2030c06102550976172825ca04f0b94810c5fd207517a620a85e89fe315fc07442db85b60b7c4ad4fdf8a2e0bea59ac2bf13522cd27eec6c91cce420277bc19d112103a60ce80e89a4b07346e340e981d223aa5d1c2df11d92e8648b809110f92e3e5d08b8f039a2e8a687c435084e0f4a3e4c7c916fa34140e48d2c9a1328d46924ced85be15047f84c7f889a31fa65ec4751fbd31fe06f816e98e3070c6824c5d83ee095a62ac3a91a353146090902698773f741794c3589f215325c2d00d1a611e26166857f132e07e412c419d833a0b8c3c44b798586261a4fec2c30c3d1e260ce82e116f21e2457f89fc845f0edc2cc8577045d2de60ce82e111821e2417c8d191a0609940e38d230b5e34723c4c19d05c20bb45bc81b720a22bfc279878896f3067417088c1033a0bb468b81ad11452d860d68d1696b313cc2dd4b578a7e35aa0cec00703392c7611582789597023485040ff827a2daa04fc2cd01fe027c0bc4a9f80f21a7c01b817894731b2473389b2943b262455981d1158527f60d581b720a213cc58e8b5918a2074462a49d580b604aa4e0cab3151a07144c4419d833a0b34178497b88c22a7a127c9fd135a03044ea41df95de2ccc0e68a88833b093c51c82cd05ea08ac166819f033a09f427e859b0b5e06e402e857903be28744bd419d8456) (q (ReplayFast.packedGroup 6 0x6fc5d2430f861e072c0e28d7a861f36740e08dd281f7132426785090b5e03ec8848bdf010616bc17c85af099e132407d910917be2b048838de881f716bc277849f093a2b0428185ad0972142426784c9099a0c3c28e80fb05e60dcc70342f3858e115c82c82f30a9d03ee28e90ff02b2111407d85e7121211ac1fb890702fa4214425808d0586061c84581708bcf16342d3859f1202242c08782dd08de179a07dc51d02b20dcc2018c3b111a0f5c0be80fb210a3b0c03e4ba988ba0f42187c37301062ea41878c3b8a3a01cc5e28b9d17762f8c01983c1047e0c52187c0830a3a0c3c3fd4ba9810614741b9858d18762ea46d48e078756393a6d4c37305e60c3c2f1881e975308940418ba9069236a40e58e06958313342678509097216b42d7910f15810c3e0378bc5173a2eec5f1803307820c3c1448ebc97532f145ce8bbb067a06fc5e88af71751443e28e851b1fea0eb4727c0811c5a393c886803307820c5675e8314a21b0204727823f1c252b062d784cf0a1213248868de90b5e133c264850922122b045ef4de99c3e370c0df8de8a21b44240418bdea217054c6a951099b86072c70f467b878219ea883c4ef00ba3e3426684c9099e142424f85ad0b5e2c74112839721fe0eaa560c69715823a82828c01720a143fe22b8e63044e43ec8828fcb091a0b8c883842d203e0e6c7618593216e058261dc2c71875153e17090fe85e70b1c172838105e608942a74a7794ee05541a48e0694ef2f145dd833d028e2f4453b8b74a20f40fc7da85a8a20b371c81d50fb88aa43ea87fcfcb0b5143ee1e8842b091943c616585d8a19318142ed4e7188aa39c2137c22904dd43163019056a17f14fc72f855b0d661a9283ec60321fd17be17585ee866313c419850158a4631ca7f2c2bb02dd303e6078d1a9d37118483e444d85aa1132520c4451d350eee16f8fe4870b0aec5204235846a0eea028c05107090d162228344a01b0fdc46950078e120614375418b8b4e0fb2069c5852182062c7c180d307ad3f6e0928fa09f8f0a6413e4c1787fa100c3d940bd832202f2076c0ed182d3c6e237846b11d13b260338f44866f1a8c241406980d20cda761c0150016029227fc4ff096d3a0e47383f711c139ee403840912152c4e1c78b129c631a5c1f64e1b886610941ea4dd1857e05ba2f3c5e70905371e151829904b1007600e800f01512fe61ba8bf883ff063c0ff4d9b88ce177a68ec2c51e552dee5bd8d1d0392340a0ffc19303fd305e1dc8c169af3132c26782589ae713341924c9b90f210143ef4c919d861742341c6831a3531c6232839298bb024c4194c3389aa3e9a60bc22d1c6121be2228447088621ba605cc7119e12ca61668b28976b1114223844110ed28563178a149627134c5894baf98722fe40608b829757017c5cbc03900f92e4e04a809110792e3e5cb8bab1726070c0e78b8e97572e5c0e881c7171d2e4e5c981c91ae52e5e5cb8bab037e072c5c74bab9ba207045da4b979b3635e40e28b96973f2eac6e28dc703a22e7a5d5cc0b175e071c5d54c0b839207146f84bad837e33ba5b4c44508862362571ce951cf60ad24b1c445088611044b14adb802e002c0864a8f8aea4312322d04b0c8a294a4efc0970a3e277a490c4d10a69175e21485d700511e267ab8fbd02f11b764598199112116d626484d10b6909b6230817e82b3056413686cf8592401a341cf1b175909b6136815905ca3b3a32ec56f01c62da2328cbf516f60304619400d801a002c05b464b807201e2323cc9b1952070c648463f875242fc5c180c118711136295857b0bb109b6136904902b109b60ac82e5207622cc47588910a3a066442182bd02b2114c04881eb0c96192430d86830da205cc0bb8adb0baa035c46f88d70ada2a3c86483d682b30564476420f88ea02d487d41d585ba163c7ed86dd04d905de15d844d1f8d056610786cf0596191c7da8ae31faa24847f68fd5114615041658fb51182292c17c82a30f1222cc0d68283045205640bb81fb1816031c061820b0ca218fc32e81d504da140c2c685ba9817302c8068c1682ef386c8068dd282b3292c15182f90f120a941658fd71faa14bc7da85c30a2e415c2ec8423084210940bb8dd71de62bfc033815882ef37041018177007a43c2571c20f13f72b7c11382f88c8f083c36782cb05f20bd417082e31146124c46089e9208228d48398eb10ada145c44880d7011a191c2bf88b28c8f08a415c904b0c8e1fc432d8248923f117c1e8417b88ca03cc0bd45e59d8a1a9a107c6cf15c623ac16382f505c20b6415182f91faa27ec10785e50c6a3a0c48f80f518ba413a741c8b311ae413c227851b011a33b22f2c8a3118206b42f288b29cef39dc10545e58a82210c16184531d063b2412d80d7220a40542f251058db61b7c317865302e6030c1054e838a821b243688e670d6617942c6855d0a0616ea107cfd5058e0bd417088a311820a0c0d6820e93f7228c46081ad13f6083e107900d1bad2b8e4758891220e3a0c57182e3207622ca571c2c115c53a0e883851d05f208e411382e305ea0b240cc91051d060a0c431510785c240ec4598fb505920664741884295c7230457188a2a1d3048c02c815e8d9f1b3c4764e3f85a638fa367d0e90d9e0b1c7da8d3705062302881c2c71f693e661418f98a0cf2f747b78f5713ca) (ReplayFast.packedGroup 6 0x19b479083cd0786069421c8427029e001452b847f03422b4488a81f707360ea20d0c1c713ce16ac557411b95f2283c57083c3166600160a783df000a183a088c039009208742e382a10b8a0abc0888af9165e130c570811b1452068412d8a0f0c26069c0da814f1f62090424d867107ba16a432f82610515068602d81570c95046e57083c105420aa44e884eb09ca2a845968ed105e104460888aeb038e2aac56791151da22cec2ab8b428223046c33c81a1043a138421a8329085e04441f785c70552171415782790b5213d435f81c715d2446c55946bf95222a541e089d08343046c21a842707a200e415082af0d7e205c02d886915222a3403c8a3b02ae096c72e8a05034209040fb885902da26da434c05b007210e41508427055e071c56a8ab3222a2b9403c8a4302ae096c5058e5d034207dc1cd89bd06ea05b44344817943e071c51246bf8782205a000c3df0002183a08dc11b0cf301242dc411b89c2087427e869702360f345118ed10d7e276a08dc4fd2136098410e86770cf23b2c7af89e700aa27b45168f6d0006046a516d11715f927b6270855713da0f045808ed1156d27b66b289d10282290a4f3c69713ce288c2ab8ed1145d046e1f0811a93cf288c88a8a2c93a3051c6b249c189fa26260e28aa092fb043c521495f821e297240bca95038e2b522bcc5c90b8a125e10c8c34892b205c4d040d395ca07444d040b98a7e1f12024c495017201242178329086a16341f684cf0b92171c213818f0a0e12dc2bc80210026436c0698ab707be1ecc1e183c11412370456740498172125402484cf043a17242e3818f0a0e12dc00990db156e08e40368ad10b5a125c34b89c0892f257c5678a2302aa130c1e0849692bf2bac51284c30782051424b40b9972e445424a8049099e17242e38427031e141c25b85790042004c0d290db03ee034c4af853f12fa1d1c01080b913a226f46da81c5136d02e61ba80c1160202e44f3497d8b921714892495f8b8617143d787cd0f7e146c57e83c30782284c6e08b3a892b012424a806d14f2270224acb97074d01260248495102f44544c44495809212544d0404980720d84041807d009204dc10e8da9074e0eac5cb847f1e022b4224ac9910982125489089a71322133c194821d0b92171c2178427086a063c2c683d107da0f041ef895f0f66141c25b4495932208746e089750b5a26344d583df1f610fd62e485c30a6108764f69113221213bc27980cd0676380410e83f5085e0aa41578435092a03f413d83ed2252205c1a189aa902f0d0c4be898d130a0f7c0a98265102d44a64ca8a99038a2b62889c21d07ea2bca5cbc439084e44546f6839a872710e42138395017e0e4a24ac427086a12524f6c9ed043a0fd44ce8343161927b61fa821d069a0d044ca421d972e01641fa833b2252087489791312226133c603912d13d944c6709866ea227444c58d512f87ea44a4584421d87ea2e5c894805900ba2c2415482b3043a27b42e28551225b0e7c590512986760a8415490590755276e517839f13b52e5e19d8b969337266c70043f5867644a45d583f49c2710e4213876f1c260e62894c34d0b2a44a457c818f09b613fc895caa1038a2b8288bd115156d0fd689489910676266488484f7134a00b426d8595133a0acc15083f50b22445c1005129868e16541a4899d06762eaa2cac18f099e1652893c0c514a944962a58b368c272cbc57c8b31141e158c30944ff8b92171c18384fea24717142a54b33966216ac5995121935616bc4d745958b92171c1838594a23f445c4d2511d8aae0022491c53f1245446e2ab911515c944662ab8ae886230dd418851158b92170c88a48158b92171440a51178b92170c2ab89a1222b07e47f1426b84d62892579d11513220d0c5795115867a0d244ca511396120cfc57a511186820d1c579510f95b2015c548510d953a015c58451098b92171c0c7830509b612da883ce01074a2cfa864c2cb219143fe02e8b969ce3135c73850f18a360d12852c2c902f1418e1e084c30ae1184e1208612a06315043604ef9858214741a246b9858e3a4a168c2d108b240c218ac4c70629125e6b283e1092e103c2b886b90d213af602d80371df1393e7278ebd17a10fa61f48fe69e4f0cec6d4c0fb1b512dae0aa814f16d52e7685281c5037e2e7275ec3491c51393e19e83431789392609b80829c2707dc0164e07828a0f842074ded83ee2cf26d4c4ef0a1534162758f26987703ec27790aa96df05045b74be399e234140e08b7c97bf00cc0cd4bcd8c5e2f0e3518e5e974f115c7e54b9b88ae40fa179c45507a103ee5f185af09de16b424f849d0a12133c26484cd05e603ea53bc2e3203d0bce79c82f321fe0e9a07dc5af0a12133c26685ad099203ec5ef807317c630ec87880831d522eec5cd8a770a7e20c25cdcbc317360cf40df8bcd1ed62e9a61dcf3920c640fa5f1c5af0b5a142426480fb17be01cc61d8be301060eac5ea4c3b8756384a5f1c509099e434c2d785ad0a12133c26480fb17be01cc17c81bf220a30ec886823f075a2f8c8838dec987716bc2d684c921e203ec45a4bdfa1e2233a560c37503ce23e2136c2c904d9242e219842507a10bce1798ff692130bd47da82e50b51241e23b9000920310ac24445e79c920f04715454f95b6417a25ccec3216d0c3e1878b99176e))) (q (q (ReplayFast.packedGroup 6 0x120c3518e6b1616145c317898b011a0e6c25f84f989f21e7a24bc311060a0c2c26f90eb0f6e125c86044f98586114c8788a9b0a361064809431189ca0c441828485090e29245238e8a89cb0c1469d43cd874a0f32271c2c505ed0f3622b83cc89bf03a43c844bf8c5e39ac55e89fc893318bc73589fd078e1952179c30506161154179849787a612562b680d71f150bce182830b05e50fd62e284791d150f3618483050b0e0e5428b8393811a400c585434f87820f0c7c54311860a35120a4c307060a0d0c71140e582da052407242218a1e1444110428b893642a210ec2c10a3a11142e94201844a1ae20d0c1a119860f8c6a641a187c20f7c663411b823632141e08c8882370f141e18d4081a735441a08d4680970d7c2668c068093116486440058092012c00283bf167e384c55f400580962b74024910909be033411c821d085e0aa4157843501a62c6c2ca84ef09e62c2459283ed04f644344e8860f000a289c0aa8a0d12da2662069c04b15ba0124884821d01a63704506814f02362c8427b84f909ea2c24886860f1649046e0258abf009601243b78557163d034e02580492212033411c821d164612ec0698b210aae0a2c58f40d389ee13e427a8b09221a0684592404b81a60124066804b070e161459f40d38622046c0698049019a012c01684db060a172415985c70542161459f8389040207440e389851e46447a188c049019a109c21a8310823701240668427086a046c188c35d1336020a08dc0490236380459f835b071226744e480c714a9046e02480cd0b0a012a069c04900963704884821d1416046c4c680d3029a2b842ca84ef09e60d6c1888aed221e38041df860e8237012488484df008e08741ae8083175601f4700813715b2016c1df8d651449034e02480cd0096034c56c834f0b0a3802069c04b1b820124505898d029a136c182821d0b92171c026811b15da183c1df8b3f03920e1c54880d31e46446208dc04907264422025c0492212012c700835d06b6046c570899d07ea262208dc049009638041ad835d2212046c1e6849487eb13f42dc43cd8b7213d424c411b809244240258e0106b62cfc1c381d115ca0fd42dc404b809244240668239043a0efc025835d06b60d3c08d898d15c22bac56c84bb009a0684576839389fa0724548411b8092012c1ad835d2212046c27e839303a2071c4c243938092442427e89891339046e024804b06b6046a025c049019a0a84157825b01fa44240258083079a0e4c24b8ef501060744024910909ea00b402582b30542136c2c8911f040112662ab89a4892f0a84157825b01fa020c1c98ae51dea0fd627a9118879b012406682a1055e096c07e804b01060efc88484df043a165427684ef09e60f344c68ad915ca2ba45768a9105fe14346bb818d0cee2bac25f856309310f3615782a909de13cc13d83cd085e10d41f689851356265413283df12a50f3627984ef062207140268aad02aa183a1c9cae1133a270477a428b8ede2afa0dac353066506862b18f751e6215c208dcef5019904462ab8b1480930124088811b051606d40d08b0c836b133c2ca899506c2301c0da8b148517046c024828b161a012456c84cf0092071455d8a990d8e27e44f580c113850c4656c84f3038a2a62145c11b0b2a0a2c57081c51542165457b8217224e27c2145c5951586046e08d811105160c440248b1515b2071c1c94311862220544d24311843a0d5c140895e8517046c024828b06222c521c9cabb0af22a62188c049157615e40e48a988517046c40a81d115d1046e0888557023506d601c853d043a0acc15490ff1ffe2a644f58223040e226a08dc04902362c4488a8aba8237165408d8b2b222a2b0a0d0c15d1339046e08d911501a605761ab8baa8237063c08d84ff09aa2b2208dc21d151a072424a8357021e28fa088c5c90b860e4c08d80491612165458d81a115ba01245848595163607440e38abf13323b4454e404980920e4c088815d163506862ab8b2082bb17242e28abf03422c7c2ab8b21092e2a740e38adc822301241c984cf07ea133c0ae8049065208742e485c7031e2c7c0da84b709de13cc592910d0222271459e81f7157d044626081110cda3c847ba41b580922c7c0da8b2102ba133c1c985c5051627e44e283750a7e1eba145c049157d06d62e484ed224506862e485c309aa07e429c415d80922bd208dc60d163d0446017831080930124194821d02220d9c08d8af9133a01340d08dc11a1e283c271814d078605743078ae11662071434b8aa08343012408d8af90222267410e8b2f0782280433686711e423ba46bb8e07166228a434b912a8237046c0248111143a263488a81c901a62a442ab857915d1046e2708049065204441b3821d0872109c0e881c7143a26444c28495222a046c26c8dc113f2343c4ba839b12de0f0c1ba895c823726444d383c113a225e434b85b88223012410e8039022237047b98239023606d40d08a0b038e281450491151da2284c2ab8a16836b08740248039022237047b9823902362b5451681c7152a2adc76885571601068610e8049007204446e084d91ee608e408d8d0f0c520f0c3368f21034206d42d58aee836b0ca42e485c7085e171421a83ed15da0f7c7ba87b312ce443c791853f15d1068610e8049007204446e084d91ee608e408d84e10c52) (ReplayFast.packedGroup 6 0x18d477c876c87172ddc5f1434f8e72086c384429f8e121b3c3b340b989be00ae1a7838b0c1e0d8405c85c3069e183c1d283cd095e12a414f90610a961c5401542a7854e2d4c0628be6854f031c0618b5e853f02e42e1834f0c1e0e941e6829f054e12bc25485e10a96006c01080b70a7e2e245fe80c1187d0a9e2e183cd002600840548d09014d0a7e05c838b08b20fd41538431053e176c558876687eb11641fa8766879b006c00983cd1e66121a1a7d075017302e472d80b9173602e41a784af094214c40098021014e0e2c1d383610cbe178c33c84990c3919ee5d880c7182119e606180c516a118765ae80c717c9178e00d802117f62e1c06080b71879121e75987730e2625c21a7c16508b60fd2015c38b08fe052418383051c66390c5f081510056013433d8f011cae16b472c40b9895e12a42a5838b0a06052479c861d01721e643e687ab06c211d429f85e30d16121c1a786788d17268c4d283cc8bc735ac5f08487818a15747fd868b0d6d02e63b3802102920e2c25784a90a963ce430e84a10a6202e4243801b021e02dc1b0853f0d7e121432f85e303763a2a35fcbe1018a31da243c0130042116c24386bf0a7e395428d879506c22f8405380c718551afe22d85030f5e1afc39445e3800a140c0a484a909420c1c182853f162a2c0459b8a850a362844855866d0bc626947908d768c3b3ce40a483a50c391c5629f87668d7f0b0c55a469982321c5233ccd6b14b60f3230ec799021e02e21c5c6070cf2187422c845b09220e2c34c46b98b1616f234cc01b004202dc3b080130042029c05c86990a361d1a30ec607091a11e423b84a909661ae416582f505c2187235cc7610cf212bc25085310042181c246801b016e11dc2548013096602e42dd8909058e02a433b8699984e030c63a46798c0e12441d2860e8cef146c28e87748cbf1d1c28d87608c770c1c309c9f516220e7c59b460f82921d021e2c47707dd0e2e25784a107160f120a4c01300360cec03e81488ae3116c2464149867612a42508307060a052428584ff86860d341a48e2489cb0cf41a08bc0897f15f4307431580660c520a4c1490ae20c14183833d068e13945e441498ae2052425784a1060e12fc1ee833d07fa13fc286860f0f4e14c43e3851b1795183e182830b123d18360c38118897f15c40a484af09420c1c182830b067a183427f850d07a2117c29884bf179518361838571067a0d1c5e48bcf060a0c2c30683d108423c9c1f6460d8ae216561e0874c8ae30c14183833b095212845de83410a162f0227fcc170f820fe43db44e58b62393a25fc7a10a361f0a24bc47b092d0526182830715e60524272833d0686263c25f44f9868e2f22272c149060a0c1c57984e5132612fa272c149060a0c1c5798a6906920f3471444bf879a393a1e2c4590a610cfe183830b03150c461e18c8681a70c1469d8d531aae146c7c740b98232172c25784a1067e02e422b845b0a621c6428d8d5281730cfc2e581190922034c18883c507ea12bc2548307060a351c24583630a9611dc6aa85af1ab20f7c05c449980363dc21e2c0d30e810cfe19f80d30b960464188871508b60fd43cd84af09520f141e6854b16ad0f1619f80d30b960464188871508b60fd43cd834f895e12a41e2433f8b9604640698311095e12a41d2833f0e32116c1fa834f0f5e0f162a5853f14b90cfe2e5811901a60c441d284af094214c428d833e869f12bc25483f50a960c1c00d8021079a353c6b5839f016e310a19fcd6714b20f32188c4af0942004c182802102ca291c38a899f074a029c38c8531136a0dd40dd40d3860e0c14188833f0c76034a19fc307149a0cfc1a78a5481a70f141e68307069e034a1e6c30906161214243843c878b0c44183833d1a9d046608c8307060a0d3c1e28d39068234f21e2c119067a0464183834f068e35221a7c33b05e712a4250850a829305241838305177e0cf45e3414986920522100c45320262c2a08cc11904020bcc1e2834f0f6d0f1608c834f0e820f3417990cb0f3d0bce179849904020f1224cc30506163b5c24a850c892f0c1c18589b88403114c72f84bf092e046418286a10d461a94326862f1cd6126431086b313fa262c32a8b0b01ae02342b68517080e2a2c10080b50a86082c06481c90ab908063bb82010f0d12fe08c84bf0d4618bc735898b06ea2c2a25fc4531cbd125e22984bf090611a424b44bf82320c143518499097e1e7a24bc3070616120c235846f0f4226e43d743c5804a006c009802121961e8a08cc3110586114c012801b00260c140108119078a12fc3518e5f0f460dac4c380931f890f1608c83c5062213e43db4119878a0c443a084530616046432a86d30c361a644fe80d72142397c3db411986220f142b6850d0f6e114c72f86a30c5e27f41828119029e349a08cc311078a15b428687b70e82125c27284531cbe1a8c31789fd01ae2a2c3bb816b0952006c18286fd09fe1e3416689c7055a0abc08c81611a4e341c1b081c71a79143622e90c089ff08e42508013034e08e40128013060a13fc2b8823f14e2324c537850c8ae300940098305194a2b54569850d9e7e043227fc241048636521e2c31108a643ac26f846d09061a8c3178e6b13fa0f1432a449788a61084234849709061a8c3178e6b13fa19541e28309060a11a42298421092e)) (q (ReplayFast.packedGroup 6 0xe6c5608b06860f00145448aef039606fc4d78aaf053f00dc750421f81f6142a0d2c19903d505260078f60823324542028806805720cc0c287e08027180c297400180260004015875b0e26052411281190c061b3a0a4c733002600ac3ad8713053e00ac3ad87090ece111c00d401380561d6c14f80010c6a152c009814900561d6c38c87670e8e1ccc16f85411d46145c28d8761017b119c862402585c23092010c46f14a5006e16f90308027000400380250036004c01080bc82930b8c1128eac823300041638f930a9612a417181db043d02a62378482800302a40008708815300ac3ad80a90002052422383070d4618bc3508e67200e0464843829f0f0a0e143b68447034a1ddc805845f051a035c0b7430780561d6c0548001200e04642a5848308d2101425f85f9192d0526377908f0dc9046600080a900561d6c0a4830702321c341cac46d1df10c1e392908f0f0105260c4877302910c16146900a834b31fc14682bf20161e1208ac2bf18fd00ce301899680030c1c1718001005602a41ca875b053e00cc33884650592059425080250036004c72e810b05ea069403c86eb1eb216c42d7811506090c1e01580a9072a1d6c14f83070eb610143a6400180560ea400040d381a634021cac46102ca00cc745907d072a00ac3ad84690e5e3be43b04395815200ac375875a860f1bbc3818a3d0de10c161838025003604ac1f9847c817336dc3bc81bf1a4902a605483950d6e00ac207875b079a11bc18240a9872a02a405c439580561d6c389839500561d6c38980a902fa1284259858b0ec21cbc00981a50e721d340cc856f0eea14746df43958026008432f430994f60be2182c305092d02a6000801300423ac423380a9071a4312182c4470c1a422c34c4001895e12841848001060a0e546388533081f292c301906882931c940c28700815b0b247f740018c1e0c141838363095e128429a833b060e0c141b28faf010202b433b81491c6e38ac2d885af098e38442f3800922160002056c305060e0d947d78081095e128429a860300260c1401090411c9a02b420785391841052625784a10a6a05221fac51f14d5052633b8e4c806700cc21385c3095e1284299858707e900ce0a485c30b8a00ac3ad84af09420c1c29984990a8a00cc3be45458ee21e643cd810f061711bc77c40338b8612bc2508533084e1d0401990b10616089c3c3430b8932170c25784a10a660acc154842700561d6c2a584a9060e006c00984b3060a088c5ca86731d0205f42c5863b0f1a3f6c3b742f385be151405a8cbc8067152c17985c3095e128418385330c26152c1798307006616c43c540338b8600ac00282a1085e109c157875b060e0c1418590c100661e342d7825907da1dbe3b7878f800a1e423c5c9ff16320e7c5a342f385e60d8415082a90b8612bc25085330f0e1b1c3c582f50942001415084270b860abc015875b060a16c42d790c11dd61e343c7879194e20f04543478f86160c1c21783ed0edf0fdc3b7478d8f7614743bb478b800a2a044d081c115491e1e15082a905e11df633b8b110a962cdc1cf89f48eeb12bc25085328a73079c3ba43f5895e170c25085390cee2c7a019c03307e91de66e281c31be11dce30686e48edf1e3c0cc87788eab0b147c946c185ba1b0233bc6770f02147c3d5474180260c241828021014a0e6a394cd3b17f2354a367c6cf0e111c7e1468a9a897f00ac3ad846f097e1efa38ec2bf13bd0f361e687cc8e3311bc3b3454b895e12a435b854a8e2b180c7da4395895e128418483051dee0e541cb84630a651c4e0c387088dfb0b2417846b780560a7c3ad44978e1a3be4392429f853e125c35b46eb83121baa14fc29f209202e605c87608d7f0b9435f429f8bc217f40c3829e8d9f04643b046bf8bfa407a35bc6eb07fe1d5234cd0910f011a2e50a86a28ce305942328e8a8cdb410416b8b0e8cbf086c054904e822b12a4250801b002608ac3498259000a04522f1c57f0c0627a22cac585152d0f6622e80fd07b11436046837c83030b5c0c044df858a406222fc3050616162422f83d8881f38b41ba8c20867f08ac13bc2e104f100ce0198e8b060a2c1418583d10b2900ce1828b07000a2a2401984c3060e2c64254801b0616052401583d11eda0f0433686710f6e3c8477482770dfa0ffc3d98d05067e19cc557427782921e5c1838b19060a2c1c00285c5095212cc09b8001081e2d341ee83e1164e16a451982770b7a2bbc1b08b9c87eb0c241858b49169610f2069cb8d0382345a05cc0b90472172c01584a90942006c00984b3060a0c2c0d380d302321c7c74d87b70b1615bc6998cfd037e06646908d130efa08940dc40d38172034c17285fd203e0bd416384a1002608e40d381191a02066438640d3888a02e415e80d3079a11bc08c84830d4639ac50385d10e3a15b42868a9b0e310f3608c872881a7128405c82390b960c1c259830506163a6c2c580d30f7e15bc1fb8d330f8a0a0c7ed879281a702e418583051d3611bc06980b9088a0af41a7ced30ba1034e2b7874c8173052405c8699029202e43c5817d01ea086c0698796862335141e18c8c81a705243ca85cb095e128418285310a360c4469f40b9817211b408c834f0e120c1418383630b9612bc250830b1d360f346ad85310b62034a1a7c11900560d3c1d443cd8436) (ReplayFast.packedGroup 6 0x14c4101408988b63f2c0b282770022008c25a868d091e042c36683bd1cba0a841698089087909de2ef86990c0e09dc33c86f185920c2233cc4b1094614cc0c787110cf21c2c0cc8dc284ef181c2ef86990de21c8438882bd04ed1bc630386990956128c25a845b0a8a3b6c1698fcb0b163ed42d485b68dd714fc15e86d88bbf181c34c875d058609de24886990956128c0c88019096a063c2ef903f091a3f2c21586eb171e16f42dd804f0b1616a41e9815704ed1bae25584a30a06142c1d28ab50e85177e24886990956128c25a84210dd6177c0b090ab0b79187e3178e6b21aa187c67841ff8962128c31a82d30a6207fa377c75d0ddb147439546798e421474385461d8cf21872375c0110046115422d810c8d7b115481f461583220064011819505c2185413b4107820e1bd213bc191032a09da34cc60108b2007c34c82d7208212440bf838d1fda276234cc6bd0c0211647e586990dce1d241fd87508dcb0e9424446cf99a2333235ed0610d9e180422c82e11f961af2367c2cb20b11af625580110032008c25a81350b52056c873810c8d6f04947d4436b86d6107a34cc60108b20044011857d2106041425b46778c023ff2083c1070e6a1c1437381830dce03740118011020e041464181070e6a0a1437341078022008c0ca818f04b2095c2c281068ce30e94248465f82ca170c16b8e948c1f183c68c463b81822e3230ad10104f5184e0a38b6c84f30a6413c460f8322063c5d68d028c1b1b8c04886ec8be30ea41d5835b073517b62728bbc8bcf005400580a68bbf3f342c541e383c640522e2c5fb0a89161e300848c8b07024484e90908af311e42ff82e50be1158e3178e6b21c10f561ea8a2107a1153e233904113d21324490454b8a2e43122a3c62f1cd627f474485d08a8b116c81b453988f21542274c07700ea009a000c087007a00021cbc02d18660e5a264c2d5101a11347668525048113162d089b0897f11dc04544b79b721a32020c04116260c9c26b85de8003000473944b380022ca2257c00115c503c600080f089530004547447b80023e5221cc0010b0510d60008546879b00045a242b180020ac20fec00103f90abe0008a7e85530004539427d8002278a135c0011db1099e0008f2c8483000425b40278002009a0efc47b0b3e17b2088c11117020cf45bf411186920d0c69c40f99f1a09f4779404b81f2012c08881cd12f90446002810f146d03e607c804b03be012c07c834d06823dac4ca8b09213e2c4408885791575077e7b5911081f3025c02540a388de3b4a04bc0050146025c53640a3800a07340e38a66812f07340e18a908097077c217843501f21e1c1e685b10b5e025c05182411d7a0fc46d5826704d60aa4087833d0952012c25742a9948608fc52f426b962e08fc56c4267800a28dc53a810f067a0204538804ba13e012a051c0f90f0e077c1e685b10b5e025c00282af0542096421384350146133401d86ab064a0f5475e826b0096099c040404b8076012c00282b305420aa47298fff040642e2133c42f055210d41f682af04f6109c245826684d710bc15484270b6210d4266803b064a0f5475e85af0d560fb4157809704f60014150825909d2122c040826784ce24e449983fd126d099e1338a9104d62bb2133c1bf155a099c50f40a3855e03e40ef8787079a16bc15485b1012e09ec00282a104b2172421385c30b8a10d41e884b3129a24d416e80a30a2e13242998607129211bc7fc82251239028e21a842707a2001415782a104b210e42e180a3094112ce3c784b307822bac0df8aaa89672b540df8a948147252c28d851d128223ec1cd8083216e028c2a7805b02b512860028ae5150206fc5524097800a0abc1508259056610e421782a9084e170c21a84f3163a426c563850b040609f42668ebd07a20e6c1208ee709422bf44e6809707822cea04bc8fb10b2025c4a044a18942147428d88f88943251428f88fe879b03e40ef80050542109c2e182af086a12844c689811b5216c44d58259134e08fc25984f3158e142c4d084cd07a226441e083cd129512ce0028981131a06fc4c244a181f200142508a37021e0d241a18a710d5629d2250c4a1099a142c27981cb03822a42250c1cb094225f2257cadd047e2c8a254cad5047e2c0a250cad506922632121c2a105e10906002824314da2a1c1208a028487286411f82431415125e279909a81f3001453e8ae101f2072c4ce40f981062c6c00282a1055e128440a805f165a12a424b825701f201f2254c05f000a29f4570823d20be283a24bca550542109c2e284350952055c5078e5d092e2be41e983c30a7e2532254cae105520abc514815b006e3a8413c8aa104c622a2250cb0d14aa001453e8ae10542109c15784350942055c12b8a0f1cba08f424b8af907a60cf41e1893a892f283c0028a7d05660a8401d909f092e2cac1c489c9040605b40f3884889432c3452a800514fa2b84150842f05520abc21a8a2907de056c08783e1006e0cf47508af904f22a84728826304b22cbc11f8936893301341a18f00892f109c21a8eb688fb150c29f892c88bf150c49143cd8ac6131483186bd0c2a14745ef41df800a2a2457781df039626ba183c2071131077e5938aef000a2a2415984390542109c157830703be06fc50d8257155e08f458e805d158e275c0278b410406))))) (q (q (q (ReplayFast.packedGroup 6 0x9e00882408033009c008c0110032398c121860e802300640ff8010849b14742228e6e83832e746eb8da103822eea10acd610386345a0f3c1bf1bc5069e70c8dd7038636820d0c51d1cdd008e16f84452061006601180190eb906461639058831f0e9479c41438d62156a011c019094612c401182c70a660bbc0c8818f0dde37a2011c1a100461cc417a81430bfa1d8a0d0c0190962128c112853303421bb40dd41a18032128c25882250a66008c0c88e950dda1282011c2e305ca0b8415b82ed0ec6064439d80230e6106362a08c76828712c42558191031e17842a6854102863a545738aa7037e2a0a0a1c43d15d206fc5544117988618ec60040fd9f5638c203fc603059611ea035c01d21ed01460358b8b00a2357c2ef8d2280d70634028c06b1a2a014467f81bf1a69014603f8b8b1f3e0144645811706720fca028c21500fe2e2c7cf8d4d01fa01446a183c300d634542758f9b198e34d402d80d71f5e12d41668d6d04b6130c116822b1d2e3ec208bcd3500d6345403f8b8b1f3e353427580fd00a2350c6e08d6d078227444fb8cc681fb01fc5c580511a860cec19e84e71a9901fe69a807f00d701ac5c5811701fa33fa08bcd2300d62e2c363860c80d701ac64584f314c2133c67f811717fe35640288d4306c23a1c004837503ce01446a190ab099634d46b6823d078e0c5208bc05d1ab20d8485b406b80d6356207ec1cb1a6901ae07e84f3022e2e2c0358355028501ae08b8b8b01fa0f7403584f3028706840d38f1e822f03f41ee83611b563af40d040fd81fa2e2c69a81431a9a045c57b42158b6235ba0a1c0fd171634d42798329042a3c7c663814302be0fcc3f7421581fa2e2c0d3cd35022f298453181cb19fe348c0218cb721b6085412686ca81fb0a7c1b08d5880a3014408b8d5e80a30e645c5805106ba356203fc1c51a29014669a8051008a07440e681c7171633fc68a807f09b6380407e81a680a301445c58399822e06366af81d11a6901460288cff022e357c69181c31a2a3b446b485571ab2427c004415d80760d4c85d4051822e357c02883411a9a05746ac405180a235340ae8353031901460288d58831b348c4f9803b09b6069c4fc8e010cde11741cc85851c35014608b8d5f09c2136c69189f917fe00ec645835d1ffe43fc03e8c411a2a016c0c68051198d045e08b8c41099a35641ad8c070d5635a41cf8d4c8c1b31046f680c117fd045e08b805900c62e2c32f8d14822f29843068cff022e345430a8b8b0cbf071469a4615808e0d7c7ff460d8c1a34543638d228c1b183402c8f9c8c1b07045c545df8bbe34547688d691a6a073467f89f32239177e0e38d348baf03ec86745938a423f0a2bec5b71e4e16f22aac2d71b3504c6007800b026101fe01c807e82eb05d42c941ff803207fa272c34309c909be142826e822f001408b40b788aa02da298c2e10d250ac615282b0899f001467544c58bf6131225ac4cf21b1123e2938ad685030d5c140443d800a2a12134c5c104d10abe17382ae887311d46d243d185ce10e2159c2df21250ac615982b0871f3ac42be8f11071e0f4207bc0f71c7d10be17285fd20fd0ef6822802d0b290eb623790f0856f12c425582e51e690a8633f837c804715040d68dea8033008c00c865f0eae0b8c17282d908ce1d8c398846f0a82152c7514243856e1d5a00cc2430b860b2c17180191d29090e0118757056e0a8416c82e50e621d8c12187048543180c15042b7830e1c12150c5c30596175c74a429988de29aa13bc2bb130d008e16880228487111c81841958a820eec0d68e768327414c2444181888a397a088c2071b1902de23b84888113119c0c0401f858243c2008c011003e0a640c88195031e09646d980b8803f004417187310e561cd4170873b0322063c0d681991ae100461218193032a004416582b5003310a42a5802880230bc415b82c5059200443bf876b05f21c2c0c786070bfa1dec3c1818708de114c30f83368023004428e875c8023004425884a30a66347a008c0291d2a0b24008801f014a0b140c8818f0046022433d8d8b1b9237e400c80b7038637f205bc361210a0eb200cc019009d022625884a30a65008e13b84a3096a1a6405b858b02220044011810b01121bcc37d86ff0ade06440c782a108ae3c0c371865d01c632640e08c9e85431bfc25884a30322063c29886f90a3637946df81c117b50446008801900f1022613b8089016e0044011810b0022006403c8110825b052c0a8815316cd044600c80230c2a04ac08340b78112181c13b84ab0022006401184550cce40fc0968ed50dce01e487a8019003e02dc0a8814116e62d541cf8b70820f052c0a8814116c5022613b86150542004400f8089059202940118277020a00640c7812b1eaa1bcc3068bf317d208f45fb40898c0e09dc008801900463ed4044810502563d5408340898c0e12447da82a104ee12ac00881930032008c25a8195003e059422d8fb7011215147e58ccf071210bc2d481310ce20ad476a90f500f60b8c1de8111198a3c3c37b42a18c0e09dc00c8023058e3ed4150845b1f9602240988479003212ac76a84b11faa155425a85a90322063c1de8d1119f606fc69843bd834211f2150c607058e3ed434c84ab096a0a8422b86711f9640fc2d484ab0946142c2dd42a18962128c0c9818f1a5a) (q (ReplayFast.packedGroup 6 0x115c1d283b486ff0e941bf446180021204230448b85822bc2240c6351f6e02342e288e9111e147429f902f0ab60a442f286b085ff23a4450888f05820bfa230c0011f6e02342e288e911aa0df628d844f06fa19f43408e670da21c7c80543778a8602d430b42e988a628aa143cec7030109360c18a8a841f083c34483ba83a71a8c0c0416f80de2eca06cc2c10499032615e90f08003239406c800111ce05bc0e988410166089406441d39516223c0cdc5fd1fa905be473844501b23c6c18f82c706ee089406dc48310823a4c35140d983121fba000c02311ce000442082c911420b942fe8fb520da2d8445f40c985923fca059c5fd07f1000645087ef05ca000423482e9117e06b42fe906d1a2d023e11589c6800300040378a8b05861d3c2228483068a1a8c35285190c5e39ac310864102de05c451586550192035c06c80db011e22c42b680b30c22137c31c88bf03360a1c0e9402391ce228401188e887f3111418f888f08d20b0428e8c970a7a39ba1bbc22503021a8c7358377057a34744584377953618d446a431f9df2223a182c46f20990c0e0cc82831b410c060128ec90a610bfe23a851d0c890bf63508e67060a43c215bc56d0b710a4e34589e083bf089468e41638c0e3ed2000c0010ebe058c1bb842f20fa0a4a0b1c1df0ec902be23690f0800300041bb844702c616fc23680af056d08062c28f2883bf0ddc0008447015e0c0c1809095178502be000818706ed021e2c284de80cb168c2db40418b461664013400184021d64383846107f2118414980af08c21d7c02084810916000417e82ff20e63ac407580a1065e34e41c48d4680030bf417f831f20e63ac483b8d3901d602840008064808302bc23081df0ebe11bc2e08041063e0bf40438a45056d021e08784030e95019610082fd00be0eac5df8d3b018a3182000d0971d6241cc04380010032019425584d307e5010605784610ebe0bf427b90731d6212c407584e9065e028402086031c5913de10090731d6203ac25884e9065e02841d444e9a0e603ac83b82fd05fe12ac26983f309d2055c0208bbd1a72031462f44d39d620bf417f85ab0aaa2c4c0d48e271c06368c11f8736896341cc07590971d62021c8748018856f12c419b41df8eca02bc230875f09a60a4c2fb81df208213dc16b85f703be0aa428782b689a717dc255d04105fa0bfc7588b131c510c7e16b84d3063e12ac04444e982463ac4050c09b01420062230c0af20fa1d7a1fcc6e9080a1d2a057c0af0d7e1d921bdc31520f60062057c0af06f50eb615e83ac86f71d4c1ff829302fa1ba2149c75307ee1d2a057c0af02fa02bc3a58403052603b439f904f011a086c07a844506f6026418a8160852711bc22285bf06060c0439b8a070d92399c3328293201502be3748409080a1d2c230846f088a16fc1818301015e0a3414986650d9217442b6873f1e523afc1fc8744815f118475f808d12fe1cdc39f82bd088a0bf480586db0cfe39ac05785d109d21d12269c0451ca2405c2aa44ab96261552245c20109161ed422487a486f70bf4180872d06f61d12245c44108861e721fcc08d0bc10c9e301815880830b5c2338041011201144b9832709a615521bbc759040315f4100837707f21cfa100c48b04021af43b2420189161ef483087b90b7e12ac38d85ff08f2058c10087b1091a115c3ce84710bbd12ae24586070a8a1d92245c57d09560ddc39f874b0e0e05f4245457d84021d4a255c201095611a42398fcd0f6112ae3a586070b820ddc83e816306060c0439f875f0afa114c2b684aa8917100437443798c0e15c2100c58908ee080422d848b06ee0e9a100c4770b120de421787ad0e4e08042a687ca86f311dc2c483788a9b11642c343798a9a0de4306454d887e1534246437985260de2306c53f08ea170417f830109621a1c1d0454d8c0a153439184510f51162623b845720a912ae33290b483ff07fc00c831d07a5107e2c4862a87271804297407b8076017c03d42018a360bf4180820086f3402c344837886ff0c5c255856d1546242c28b83931e250dee2ee85210da21a041bf437988ea0bfc180853f07410dde79c83a506f20ddc22c89ef0a2e1d143b285c108ea0dec0b1841e86f71c1c23a82fd05fe0c0475f808d0a7e18341bd43778e8a0bf417f83010ebe1d94227851b0a7e11d41bb860d9e820e821bcc3a50e8a0e0429e82e50bfe0bf417f83010c1a114404983790cfa1a141d0847120fe1d4a306c5ff0a8a1c1a20fc30306021144049841e8bd3115c37245e18b7e0bf41818301089e199433e851b06fd177e17e83030602113c332867d201d153e22b8edc8a9b114c22787168a67146c58544e98ada3ca2273c2c51e490bce00d841705e5133e25184c99d8e09da054c44f015112c618083030cc50d161618344895711747c5865501ae1b4c5658ee0895311bc47144a3888602a2250c3e307be335a23dc0e9127d10f60f08eee8087010c86d42d385a605fa21ac44b05063f821e8c2a31d310f1e1ef8d4a873f117c6b543998d5e1ac47338e6b0bd10dd6752900a80ff335c1ef8cdc8023004403f40018022000218ac01109d10b3600884c8856f00442a740f1802203c2157c01109510aa6008847a853f00441e8427d802210d20fec01103f909ae00882ae848700441544241802209f20ffc01104d5) (ReplayFast.packedGroup 6 0x11fc2a8861b15ee18547d08f5906ce0da40938129008e099c1d4461b84661f241c5858103ee123c31f4515860e10bc23f90990c36431c2a889d509ba07e40f881f70c96017c1f985af0a2a0d8c1d4901107de0e6e210842d073514561f984db0082123c28a8b3f085a400226ec0b3085e1544183847f06b20fcc2d585af0b4616646d883a906ba123c29384dc86b30d641ab8db08b2f21bc30885968c37426418380b308fe1f241c585af03f207dc5d783a906b60d548088f9707da10842f845efa14e162a2efc4a70a150c1e00383068acb3eb41f943078176177c86b9099085e02cc23f85ef0b5e159402883ab187234ac6858d5504ca0c1a2f7c47f075602cc2ef90d7213217ba2efc0b308fe3f3c23f83ab010602cc5d781f71a562e0c0e580808acb3d0c60340f181e2180c17c901b01e10eb60a68cac85a71114221882283e7159435c40f18c6a11fc1d483ad0202258c0ef842f0aa203c405980bb181e31ac04685de82ff101444f40f18c6a02cc23f83a91ab611fc1d480b3075a077c21785511aaa2944176810112c60594078808d03e6139c05d90991872342c10385de81e302cc0ef82c702fe4294211842101760b4c5d780f100b6017c1f7461780b62a7a1d6c635000e0eb20d8c1b102523ea21d6c42f016611fc1d480bb187202d445388a5112e0eb444e42d383ba0b4a2efc8a7114a0df42ef427f800a0b1c0f8827e8c2b2bdc2798f1f1f41184600d88e2849308a406e82488b3f0ec47c14275845e09d42cf8e6d04f902be16180ae8c1f01042dd460d9ec63c522f7cd2b1aa2071c68545e588fe2bea2f0c4050fc5177e44e85d58036236a24acf29092a429a2bdc5a30af5170e81288c88b2f24ac49290cb10a5099e133809d0031164e20184090fd916267ed8f6b0d6d149e2968527004d099e1338018819b4024066425b8b56096a2c3c0052159137626e80408b03141c28480268afb337c0a28bba876f0edc1f8447d8b3211f22bdc3b1055e010418d8ba884cf099c1b74575824a392a295c1230a55155620288e08aa7110422188d2856718cc2bf8033203a07e46e340b388fe02cc2498187085e211c003883500421b7c32990d7107206b415940b3800e02ca295c11f0031149608f80eb02b502ce0c480b3013e1f8c31a81890fd610bc2f187f501b61fca04fc09f0a4902ce0c48635085e02cc3f187f5041e1faa059c44d02fa10bc31a852b11b2227446d88ad0166234a295c635085e11fc05d8551075214ac63588a48a57154463588970dd6229a292c0f501da413c04c80190246056a169c0991dde109416944f789a6000423f852f0752134c7ea82b5017630e2274c00109a6407451a89fa89a7180c000444d8c063fb21e6c0170016042a044c46701110946415840512cd07f60fe85ee846f02ac2698c008113113417582d702ca170c32185f709d227a482085730af60a2c13e83cd1df6094411b801d011113a616b85f713d214a4154857309d111362fb844d059a2034274c27d0b3a17ba24fc59704f911f62958525004d1186221801a88a714bc57d43cf88da02d42a18ffa82df13f42d440a9830e2de476380a880470aec0b8400191ce11f40b7802308c213dc000431d893e3662135c05b0269000622b82e302d6000479c8e630c0e416424683a520760a6c14e842b085a14645ee831d1d860e3425c815f02c2033c0ba81350b0215d413584a518e6142c10c8b8e863b15b416184530002154c18e83d30736035c28b85d50da6186c2748172863b0c741e78e7e8aa712b41cd85531ca2151601d81608a3316dc6d485bc89ef11f417181910045118623e816f02d6008c3038fd508c112c628b901088fb12c423e802289d3024444742698a82076413486c88963008c0b784b1058623a44508f3711a912c6172847920de41647e682c711aa23744588fc9111d118605584d30a6e1184613416f804605bc1718607203e21020b7c02302de11f622b8607207e12c20b7c02302de02ec15a85510c0e11f463b416f85ca171442a886b20b20b1c0b743998586114c28d8f7915350bfe1cc855a8047239417f8023030e13a427b887b000e213c29f80d889ef0bfc000817d11ba001c447821d0a3a1b4432486b30abe13dc760821b011a069445844f7911e147446a8537012a164c49381a50786073445880f5195513a601181870d7e210217fc02305fe239226fc66b09573d4435342ff85fe0c7e0c3884085ff0c7c17f40a181423b0217fc6bf09563b0404682fe863f228431a88d50d7e23a406dc51b053102ce0108e9d140d008e01188e501b602cc78d831e81b7111417182c7044a3f5437e85fd1e36036a20ece93066d0fe604680d70ada193a14bc41d052d008e1fc8022819b03341cd43f985ca17f40ac8ecf07f10ad605a88a083eb07c40fa82b489a7134c04a8093109d134e486809110d512ae45088d520d6223a240c0f502b5008e01188e488c3146c28e890c80030004473437f81623d2a0b7d06b109d00063f784610002120442084ab02de060c126837f111e23740ef90eb116105be303824d111e0894041816e895712040008607095612c605d847d0aa240a445044ab870215e41da84f50d76127405d88a1119601c405a850b010614145ad44819082060c86588d481bf037406f8946851b150428d86d90ab60a3c1468e74876b))) (q (q (ReplayFast.packedGroup 6 0x71c6bd41cf9c2a36740e18dd2839307240e781c703a22e920e7cde1038a2f5a0e5c2d5039e072c0e68bd6839f2edc0e78e1485ab36746dd81d11731072670a8bb70392374a154cc79028a2d92145cbd306822f1a13cc045064504c6098853a8463019c0af40ef853609e206ac23101de0352138c2cb04e109f61d883d484e315fc01982710c6507f6231820283c70bac2fb852903fa0aa414d828b04fa078c013428b8bee15cc78341fd894a15240fe406585aa01920cec22b0339034e7de8cf502c1019603280d2802f1fc43f5828b002e19dc3f983990f9d0a2e00b817788ee0de2085c0b50fc5005e3f58177002e0df414587f30a36181c085428b802e05dc145837d8d7a1fd20bbc01702ee181c1be87f30a36042e0858fd5094d0df600b817705173edc046837d0fe505de00b84cf0fea1fb43f990270a361f3c22487e5012615bc87c8ea702ed042e29b80ab091e309a00bc7eb20fa1814024906102161fd42bf8109002e3f543f684750aa214fc17c84590c0a0b344f790610fea07e44f785170c0a0b2c7fa84910a0e0bd42dd82d90b1a13f42f58b8f0dbe0d7435985590516071c0e68d7c8517191c1e18e04802f0b2c38a812f021601242bf81090ae641843fa89ef09a20a2c29a80ab091e16a4288850f0a9a10c400b82270a7e2fc461483e309b9005e1718f7b0ad2005c3048f66821718147f6810a89bb1f6440784dd104d10e616e8438851b113c28d828d018633b226ec0e31945133e2e287f4896f0b0c2a344b58aa230fa253c7cf0d3a1f8a20aca6b082a33b2085c6010215128e27f85ec891f025404987d0890f023423ec51d043a114e7a881a4883314fc2ad43f5858a3ed2070c3a90bee356a06fc0df10b6038443943ed83c20f4a11bc23702fe0ffc2744025804a14c40a480671e8a23c215fc2cb0e2908de1ff817f0312134c117823682ff05fc03583cc82ff01ac0bf87ea8407180c7ec417f82fe10bc03588da82ff0104035846f11163be446c907d040502f63fe908d0fa901ae217817f05c602f43fa846f00821f8484687cf057e01ac3f942bf817a01047d287e082170b5c2338eb1212e41cc7eb810a817b10bc05e40cb860e354a05ec189017901ae83e863300d502f602080bd112a02540f882bf11dd02f6221846f09061a94310804100de032c1ac90bf0a2e02f418343d385ce3c9215fd07d057d0eb6811883882ff10bc0bf40d98a8603620bfc3ad02fe0f360c487ea875b0eb40bf83b983121f8a1d6c3ad0fea11bc1d6804107ea1f821d6c18902fd0d8e0c387d2822b3b1c08a417f86c605fc21788da86c705fc44e801b05fb154c83e8b6882ff05fc221836305fa02540f8851f085e42fc49841f1888607c217ec363008205fc479842f11ea11bc17e84a286c705fc230842f06c641ac4774363885e010444a4359812a317218cc7f508122342183c51b0a3e224a138c2a3125102ce05983ec82ff10bc138907d060e110c00d817e860f41f413882bf880a238a138c2710d4211b44f0427f8a7e229a138ce670fc60eec3fa412d830e133a023c12d008d092615d824884a7094c2c3425785c2139a11ac187219508be02084f680f70d4c03d421f8586187a10ac2c30ac5084622a84b6840f0afc2c14203880a234a0f8c01f0bba148420c8fc082173f6400e810a80d701ac75841e78a7e1b020dec1dd1ddd06e601d803707a5069e02d805f200104ce17988ee816706f41f7404180823f5405940f1816a229a068c07907e102ce02082f9008202cc23f845301a1034e2ec847d0b6d0346069842f0aa20104059847f0266069c0dc83ab0a0e0342069c0f1176a10bc2a88041016611fc099848f034e140c0dc83ab06c20d542c0850721fa1664210842d08d20fcc2418f1f0d4a1acc2af85170be207dc06941b9816601046ad41a7885e15441638fb52132085478b81f91a0104ce05980410bc904a62d1821e8237302c08d81c72145046e67b81bf1a1903b60d380b98172071c0e68d7e81a33ca424782ae819b2dac1d68bba8173079c6de4079903a0fb2020c00701760102023c13316ca053c5be4041860e180c078842f0166011c2a8807901a2123c02090d700ea01dc84c8267077203b408f80b90b6216bc11a8580817301b405c90091ee63ca45da811b06ae0fbc210842d08d20334241808d024f1a9431080ca823715446fb4041885e1544068848f00f2011c183860301e20b1c0598fef218e42644ea84dd0c96017c1f985ab008215ec5498319176a0f3408d8f550c22202203cc42f0aa203442478047060e0b1c0598fef213219445bd80790715034602380b308fe315203cd0dd045e1602023c307085e0b1c05982ed008e435c84c807900ea01dc2a8812704ce059c08f815b09ba034413f412788fe0ea461c8d2b149e342c6aa81bf038e081c0408d5103f207c40fb84b50b620d7c39485870b2a046c4924079808e435c84c82ed058e02cc0af816102461f241c581f103ee010c2438586808f0c1c30182c708fe14542d3804700f22e5457b861500ba00ec01b80391f4216e41b181b904e20ea4253849b04ae17ba03cc0b3085e180c16383070a2a011c2a885a705da03c423f8fa9042208cc02d83390d3e192c03c8359040600ec09385b10a0e0f5c293811b0b2d049e28083630a4e0ea2023c5150b4e0bb4183842f0166) (ReplayFast.packedGroup 6 0xbec29185070c1d0eb641b908d08de11ac45b842f11610e6606b8f80872b100c1ca83190d7e0c2e08788cf061623421cac40307ee232c217883b11a20dce237908c8633180c37841f183e211bc18c888086b3061c41b42ab8556210219bc19911690c161ca88b485fb066404042e7913e281c159427f8a8609fa167c2fd114d03860f180e081ab047406a4021916e008415942ab87ee20fa116c8ab07fa22c210ec447088620f20fec857212223da0eac4c9090503d614181d4815f423c48a40658a7e0682012c065004a110405780f512fe049e0c487ec81eb019478480af804a10fc7408441088e0ef441f40a3845a0c52012c239014602bc1718065058a148478481650bc6409c17a85150a220b0428e821d0d921b44733864901ea13a44d98127004a08ac2d581e986e607a2093c1890fcd03d610e86d10c921474784817f1d820234353829113b9032e1fb88e28147032c11c80a301ea086c852808d204e049c04781fd0956222a093c0a3204e086c07a90a51d02108421180cb058a0b8c1738337205a05840ad82ab1bf603f4111853d024e068616081a0824f2254443888b05ba0c12051c065204e028c08080cb047208743648e67024e023c529908d108d049e0658065020208743648e670a3a409c16282e30052049c0328187075a211a093c22b18a23dec14f8eeb1dfe0f4a080c1871065032e065821b20ee23647408421084603d485282c50472409c477846f060e0a6404782e305ce0cdc81688c302c2056c15582dd1bf603f48728ea281970194138855e814711bc065406580ca10fc00f820316d2086c27340658472049c032801f04e2409c1de83f711c623840518100824f007c1de812683e33be442241e782fa20ca093c01f03ce41dc21382e701ea0b3c74086bf214a086c2118421011a0cdc4e5816102b601b46fd80fd07a214f41ac8127090611bc47781f111b50d6644386c111290b9e07a82cf02ca08ac173824d20310cde07a90a50436408400e819d026a12020f3cadf03cd09d677c887683cf2ed400f8275111a0fdc447842f066e22540f3888684eb423c422827506160c6219bc5a70ae909d641f83f70806000413a883a84a30d645c9888a82d305a41f6406ba09e086c00e90210269007e00f823903be01aa100c3ff045e007a08ac43104a1007e2728115094611ac11b87eb0fe6007c3f0411589ca0f5408a897f04020e5427b4201822a13944bf8554822b139481383d509ca045478d82011df20ffc447420187fe239a08ac4e509ce080423781151066224c202888d08ba0ec425b8336822b11bc27281150732035c27384831df21a8c422862f1ba10456273811509f30e5442244e58472419403544dd8fd61fcc2ee87e0894705fc26e44619f56426c27e83f2804b08ac162802487ab15243f043d384560f4c1b9c00504b10c7e25184ff09ca13e2126cf7b053d05be0b785ba840f07841b740af80ca01ac0c480af1e1101ae1598065040e409c03580af049a006c3fa406ba0fa01aa126c445088e1f72103c3ff00c9040610e888c815f25fc035c3f70fd9019603282b3058a13a400084d310820c7c117888f0e3a081c7ef88d480cb0acc0808065008201ac21780ae8197061c42340af830e0932035c04106e601ac2219077209e023421781fd11de0c1c676406582020acc0658065085e118442380af11dd0936419884705be0f52065c10106e601ac83b822f019507f683580db1129032e1b9853708fe0ea40654101856604040fe824c80cb180c2bf806504e107f6020842f03fa222c51e88da83fb086c0fe80410a4d157e0c388448a4f061c29345478a3a2232293c54710650bf606c8894849b10bc12682fd0ba9093610d8041085e093218cc84715162252126c5270abd040608082b2840305fc3fa8319080a0804471410182fe07f4217847f0082040424985150a423b0404684aa8203158c2b48041020209342378ef90abd09363fa8847049a2252080c04102020ee451e84f68ad3006c4774563884e040427341858fe60614422455f85e622522a4c3950fe504561ca8e5f022a23822a3c0d9108914d684788448a4f11b484682f3108d14860c487e089570764255821c8a2b06243f9451183121fd2059c6ad0165143e2c985c28a032234201888889ef1f84202888c89cf1114223884489bb08dc3f74427888a110447043b991c610143fa42b3912e023e1dc808f056613440be889f09ba086c44e8fa511050ace4528293856609c2047c3b9204e229c273829308de1114162822f09061a843518e6713662264213808f1069139e14982b311490a4e14988830616229a149c8a51106229c2f181fd08de20d4149889c89bb01041fb88a0884f3a0421380f502ca0b14170822b015a07d47c844d1830e20d21dcc8970fc60ee481388a7046e07f4452844509a220d4202889f08ba397c202889f0d4608541ff88a089a311bc0fe88a51df2220c117897b09630fdc44f44a7830a20d207cc0f9067d0d8e0c48362894b0b5c788448f93162c2c04684b088930fdc3eb443187fe0fdc41443d588de150428f8ea283bb07741b7418183022202103c1d9040d0ece2cd83b2873316146f3437d8b6a3aba0ffc45d03fd092e503856f01c6092a0b8c1a51f0a05c216ac0fd07e1003e007800b0269073e0e782d5039a06fc6f042d59b76)) (q (ReplayFast.packedGroup 6 0x3240f8820108de004400d8021017903260f8812d104502be0f8846f00221f7406487d4811f087400f80110056023c0b880f721d605fc1178001015e12548478e7a82ff111c015846b07fe0ff4218881f08ba045207bc02b10620ffc07b4171811e00440158c9b0fbe22041ff8409088a0af400088671e5215b4648818082331174223818508d6045618b81e680430894163841c803f180c165801f20fa068c010822f057e0044084811502fe118c17d85db0a2e15b408c838501ba1014318865b049207944814119823211bc84687f905a61ffa08cc2bb088e00ac08c809102e10456010822f0056045423782cf01ba10140f28910859f4234400402188d60ffc1fb8021025a208429782b387fe0fdc84687fe8347180c83e801f00220b3c1598529045e068c16b84051d6a213216bceb50fa10b3e1ff8448856707c404487d8811f00440f8808e850f2f341c24277800e006a13ac0111089077613a884c804300ac218401f8596006c1718065044a2b32008c01f03ba0044010802308de07c477c8635110900860108011003e077445a8277050e13a2010c01f03ba00440104023805622da008c02308de00ac00f81f10022172c2228405057a0ffc20484e9045e0acc24186a31cd617442b68f2906162222159cef911190046008907d003e07c40ee86351126419c19b8299851233c2008c01f03e20ffc2748405026e143c00888e0850f0b5c1d8801f03e211941c74023804609dc117846d1df200ac44a40238056008c477427787fe007e01183750c6a087400f87e50046087413b846f0fe603243f540238046180c33642778336087600d81d5800e01920cdc02b0fe90616117806482670a1c1c240af805602bc43c40f7845e423c48d408f811e00ac04487df104a0c640ea408f8056111c22188708047180c2f24021880a22ba00dc021045e023c23780230036220c77c88a4803700ac00d84450265032e2a58298811f0084117802b00460b3c4774023a0fa023a010c0cb00420bcc1ff87e28043032c235808f004211fc07b818509ce006c24182b3114a20d435183450c5e39ac28b8fe500460fe432a40cb88d6023c010802b019622dc012801f083e25ec47784e7108e120c3518e6b0caa15b459c83fd11a1032e01580cb07fe1fd2065c02b08d6023c010847f01ee211c22384830d4618bc7358fe50046035c04680cb11de1954585856d0a2e193a065c021030a023e047822f00ca032c17985e1113d032e047822f00ca00ac1dc408f811e0bcc258408f8056032a010c021005607c404788db114e1fd4221907d0ad2432c0be8846811f066c00d808f16d1066e0f882b30fc62274096817d1069023e00d8299043a145c25240218056022478d855309061a843518e670d0a18bc7358021011e006c1e788da804300ac010819b04ee294c17388a484ef00ac46d80c911dd066e0f8819b14a61f8c44e8065025a113441a419b83e200ac46d87f504ee01942268846830b43bc03240f781ee0192070c0b5106902260bf804100c900ae015819b00ca00940c2802b08fe0c14044836301c10c1617b8189004a0c1444242f780ca00943f24185830a00ac17b85f91faa01940448f0885ef06140c48185047200ac23f85fd1faa019478487f305921e24161847d033202340408ec107510b0e03287e083c701948478804830b0b0c0f881e3030a0b0e17b82c3011200aa17bc02b03360bdc032820102fe000423584830d4639ac26e42f7858618d41ba42c388fe0b0c2fc8afb03c7078c01542c38056066c16187f30f9e2a2c3f042c38056066c032402ba09200ac0c2c42f07fe0002015d0050055036603287f30fc212ac835808d1d820f32015c5fd05ca0dd401582c9044e0bda015c0650056061406c82c286eb01941ea41e5859608e40f28199174231f218cc46b08de20aa181c90b07450bf605a889e852f02d4626420d816a076414b820c85a708a4141841a8587129c3f1417385363f1a042ce6b0c5e0b0c58581730a2e023404242a983e6177c2c5424b93c222b211bc52b02bd03d611480f4846b041c154421f8576092a0fac00503e90806169801683bb04dc100409d813a0772047c239011d07c609b8236820314fc1ba406583e201940be840f020220cc44982351115079e24186a30c5e39ac181410183e20094442810103ce111c032907d11262f0c22e862f1cd612dc17e821e820307c4032817d0201079e0f881e700c90c0e24784b685fb279424741f180ca05f420781f105fa2a2c29a42fd881e07c4032817d09f107c6032817d20fa157c28e81f1004a034c0cc8319085e17f400083031b8611ac17e85a106fa3bea18cc06520fa0c621acc3151cf2006218cc06502fa139c1de42fda11a20e20f8c06502fa00941ac406580ca223403281f1004a221435f88950632224c50386d10a020fdc359888f0a4a0f4c4458307083107c60328025110a11044198101219a18bc35183f70906223c237842f112901960f882fd0d7e238c20788e1084e019217ec1f1107e423423584a9085e23720f8c395081e07c41d682c9004a11fc3c483f7000214941e983a905f90f4e0bd8ec101360dea1d6c6bf0882009445a8065116d07c620781f1085e0dce1fb800083e3009420783ad07a607c4875837311dd0f4e22083bd8abe061c03288468023180c16580110a52) (ReplayFast.packedGroup 6 0xb0416681fd03d6112c81e402d8066095c162822505c601640168165214a3b0412981d701ea009435a812c805b03a4016819709260ac40c282750a3a0b044d481bb0c3a05ec7d383972022081c26c83d902b2112c2e986d10c9207a405183aa80b30b14112819705c6084c02c825302f20c9606582b1856203d4138c51d004900ce0198257844a09c412b42b181ea1cf40124257844a135428b90892086002c0028029001a0b8c18e830b0562088c12b86728633006c0bb80008617126c74f43079bbe33541f28dee80c70c1c445851d11b10166759805900c6002c17183db044a198465b89d2860b0a1c0cd8a3d052d0bee31a849285ef0b3429b8df885e70094065853302590bae1b083a685cf0d7c01d8324829f053c15542db868e3aec3144011802224ba00bc011002d0b5e008847a85a7004424c42cf8022243a166c011137d03a600880e8858700445d142b380220b6a155c01114ad0a8600887f0852f004440142878022202a13bc01112c909d6008887c84db0044205424b80221032117c011082108b60088412843b00444314215802224e2107c01112a908360088958840300444ad41fd802225820f8c01111bd079e008896883cb004446041e3802223f20eec01112850756008881083a700444a441b78022253a0d1c01112a10676008881883370044417419180221f6a0c6c011105906260088916830f00444894185802221420c0c01110fd05fe008886482f700444364171802221720acc01110e904ce008896a825b004446b412788ee153a08cc5c70b92009a08ad0610a1204542fd83b508f2140c08c88a5113a146c22783810ae214f441a855901260a843584119823213142838509022a06dc17280bb052e064411341198a1204542628899076a140c17284c50bf641fc0008471117602d42a18ffb0d0a1abc2ac851b118504562fd80f7022902be22c80ae822b0bac7d140f7893e17ca07ac0111121036600888e511da420445140cb8022210a064c011201623b2054cf8906ae3f6a044c0110db901ae00888cc80cb006c2748177000e006c274842f0c6a004403288a28037006c04481df033a0f7403584808113006c82d8011116602a4164817d01921e2406586bf011203642328ec11e06023406b80db0a3a3fa206dc01112ae281c28e845281b300442e58537137e06644d48d9d05062552044c011057a241448989190ade112c04440cb8022006c1718a4b11d50326003801a8153006c16480070f1202a405e819901921194760817b01363c0c075835921a5032600881991352235a05ec011000e2242054c011057e23aa04cc01102b1006e00d809920f2225c054809920f2006c05e8635041e22b205ec0a9013241e400d8a3d110902be30082cc815302642e29079003622da04cc0111146006c00886bf0082178c10d802501d2023c14688d6811f0044476408994721742032c8d7041e23b2020c0111165006e00d804100ca0b240be85c5113e229c50390590d920b648154065808201942e282c900360af42df83790c0e416429c8fb505b202ec2a18089016a0632044c895118a08a410640659f6e026431a8fd101d60b2473186071fea07dc7da831502be3fac0e040418022006c451817d0d7e237c4768fdd140d00ae0e68ab4804b004447540238022228a00dc01f114a006c011801f059215043038fb501ea230a011c01111d6008600883268037006c00fc44d081d006e35f88ee8023006c0c380108037007c00d8f090021006e00f801b004200440c48025004618d476084870585009617b81df0fc9008e00883cd0a36172c0448001088a43b41fb86d1024e1a04286826c8043007c00d8011031200442e587e301b218d41e6828d0335007e00d801f00ca001c00884d10056211c2e5806500820004235854114a61b7c32986b30aba02ec070855118b6071c105401f83aa006c03286351db6172c0208001201a019476d802b003e238c06d889e803f01942e5804106e5006e00d801f0abe004200fc01103121fcc0328edb00823a0a00dc01100363c24032804120fa0aaa00dc01f00360084012801120e6035c758808d08ce06243f282c3057e43143f385171fd1008601086031fa9008623380110312032c3f1401f805623bc01588470022062401587f5003711340324011802200940ef801a8023008401180af017a02a423780c9088a023c00f80111516120c1a287f711f21a8c28b862f1cd627f44c5865501ae02342b68407062e10240fe4021804602bc01080bc819302f4047801f003601940c28041058e089423580af1d2608b435181190495008e00f8022817b007c45a907d011f023c237801f015e22bc00f840507ee0614117908d0fed02be00f8011106d023e015801f129a023c2028812811f007c015894d07ee061200fc01f043a023c05780bd019203dc000811508ba08540e9411581ee08bc8758133211e1ffa07bc3fd07fe11bc01082b301ee2a2c3fd40f788ba111c08a4021888e11bc010801a8193111c064822f050e078a064c3ff088e11bc00d908d100a120c11282c70d42399c4d98fef103502f6057808f08de087400f8275057a02f411780010022032420280f7025a102477c884a825b1114794856d069d03de00881dc8193004477c87d0817b0ffc23780111df209dc3e840af811e087400f80af025a)))) (q (q (ReplayFast.packedGroup 6 0x41bc2bb80b311a2232c2c780511cd20e7a059c18120760fd4171806b1e7211dc7e58423016606140ac83f10b76048c77841858b5a046c3e48255007239fa0c0c60700d505fe035860709221714050817d08ca181c7e5810f11a222e4274858f00a218d47db9071071a3ddc0bf8a7708bd05fe0878d6311121474467417d9fee01aa0bdc3f5117204bc85e41798b1e22e20bac423120105be23b819282cf10b42464121864639c4190406581ea0194249411d83ca010404782831f3215045c24097813217f403280070176058c00884b480cb0b1c12e8007024202640038023058e097404782df00ca0b8486b84d308e6420436d86df0cb2194c35980970202008c2a081c702e9025e011804102ce141408781630a06150473e820b03ae0a3c14a81ab0386025c12382450ada035c2dc815b02c204741398eed0629059e2a0855c80cb01940ef80990bfa048601181e502c60654047406580ca048419f805d02bd02762fe809880cb026403280858bfa023a032c1df00460eec03281df01320b1c36d86df1cd61acc813860302de3bcc04e82a305da008c0f2808f035a15040bc85ab04b6372c06b855b019600942e68084813b01940ef816f1de6026430190270dbe1acc32986db1cd60b1c7308005056605ec2d58fb303ca023c0d685410416082405881d70aba0bcc04b809d04ce059c257417b800a02643018065204e05e604785410aba032c0128503056e19520b7c099204e1b7c32981df058e0b847f78005011e15040b78693035605d60b1820a82df08ac0cf85a50b3616ac121811909663ecc38740f984560b8407c416980460eec0474163816a008a04ac0950259037606e8091190217d45fa4139827232b20acc561091904f628e82690ba504ce1e182da81e703cc2a8410785160d341a18e3481ef385c0e18dd481e73cf408a8c0681d7054c5dc40e3998a051c69840db82a6050466d40d388460e72063c4a11c1d03060838235029a04f45b640a38b0a0842050c2c902c501661148285083500fe84d82310ce500ae015822505c6181c82c901f1e72034c01f8219042e016405084570ce23f2c24680c1018e028c27e8b58818f0c741858e8702dd0306215829d053631440d980a3095a0e3406a836f03fd028e14e8c73055e0aa426b84cb073616ec0ba869702b5028610b80ab0a6e028403180a3018e030470f40c798da030c61140c1839a370a051ccf91a5e07346ae40a1815614dc17580630c3a3eec61e80c1170d016679c86070b6e16f434b8c3b02bd00fe11280d305c6416414e829b1e72181c80f802b007e115c3388fcb091a146421580a10446003402c8fff06163a1c5c740a19d563aa4732858b0b762e3c7bb81b918a201f202cc00d1e9239fc728839a807f181c112853701da0bac019c063061d00ae11282e3070217fc7d1821901ee40fc07d845701a614dc014c063039d00160108023044a03d401f8005044a00a40748025058202840ea851d151605c40be801b0066000436886b3215e0b5c29283d30a6e077402c802b1a5d028601f8029004a03a4002819919e20a0c112805901422a2c06540a1854205f405080c701b50166166853719f100a601f8099000a089401480a300b2038c0db8275041a066415c80910506300c05580810712365411485fd02660b7481181010556195a071c0990a3a038c10a90b30bfa068a071c51d0582026407180c3012208742fe84390301038e28e82c1034a3b1432486b10da242bc78c85d30cd605640bf856d1482087418b83d701ae3fa202cc059031a005c0ea819d0a3a3b0404680e280b3016401240e3850606647f48d9d01ae14dc1c88f0280b305f4063801b0002147402c80330da21acc857810f0a4a0f4c07140598332036c7f4839900b1031e04680951d82429413b81dd03fa083c06b8434814700a401f8005044a028c150817d0036028400082cd0a6e03ac04680c3018e025485281dd01e606646248b99010202a47ff40eb8a6e0b3407581b7033230247ed8f8912ee0202075c0590332038e7d281dc80b326a402c40a38052089404482250649028600d846500023c0c07581b1014100a601f8005014602642fe80e304e2411404c85fd005200b40b48133216608320b4c2c102b21b4432481650402087404881ed052240ba0b2d0b3011d056616085d30cd6112c0ac40e3831a066c3b481910a3a00b458590390339028e01f8099000a08940b2802d0542086c74086d700360b3429b8423084216c42d5800105aa073a01fc03f044a001404c85fd026e124c012808f01ea059428e80a3005a42cc0f240a381ea04dc249804101120a244d48d9d025a3b041c68080807f089400280e90082022414c4033836e122c0e9402d85c60b14115824d04b10016112800501320bbc3c4802d17ba33d47de8fb9032e00cc28e82cf030a078c8338187043e15bc32e80e303a232d2019c0990066180c0c44033813233d47de8fb91eae180c0db82cd04ea419c04881e701c62fb45f581d1169d00b611280051eae3dbc67a8fb90392085c30e8b871a5e07446ae40058066095c1628005032e0894074802d011a37b401f89f909361364051849301563b0c05282b102d2061413a86730a3a0b040e481eb0972192459c86d11dfa0562051c19701ea0234012897f058214740f586490da2174c22581f080b3) (q (ReplayFast.packedGroup 6 0x1340e88d88818f19a40cb404d80aa2e440268ccb028a031c6c882d31b0a260c02a8b91009a332c0a280c71b220b4c6c280510d56360a063c5af1b25013602a8b91032601545c881111b0a01340638d8300a20d940bb8d8905a6005c6c883a50301044602a8b91018e360c028817713063622063c1771b1201545c880c7022e20746c240c780aa2e440c781771b120d446c280551722044434b80c682ef01545c881d11b0104460d88d8080ab01540404057a18e3a1202ac05706c20d5c1ae8d891b0a360c6c0814f191e01541f083391995015602b83611b1236041ae8d8306ae361427081c71ae2053c6478037172a0ce409b8ccb032e01540bb40579b0206946c281151b1204346c184cd1b2616bc6c88081007629946b884eb00ae09940d981af1ffe301c0888c44836706946c281151b1204346c18d930b5e36441ef80af077e18f4774824b0363054c67741ad88ee039a0d2c33501020a046c684f11b1204c46c1909f0aae362a0c9c15119dd013608b8193009a0f846658697031f35c40e28d80809b064c0c78d83009a01b409b81ad06b606920d6cd930652041e2d78106834b3624270819702ef3df40bb4193826e031a0c7c137018e0ca4036830d06ce04dc2d68d8f0782280475c8192830316bc04c40c785a6364203fc07f07c2031a09acb7d028a3302080c45b00363f2c27440a1858a0c22049c1f10126145c4f788e10a8e024c0f882c70142063c09a905905b20b9408088e2814307c428b89ef035a2382049c1f10126238483088e3014242cc45e40a1a0ba07c2049c1f10c0e024c45e84c50142238c41f8b0b0d92399c0c0888d1faa0eec44f418196161b443248091034a0fd445740938b9607c430382612166238c23c85c5070215e42178f0d107e167446e8b0b0da21a0404988d3076a01cc6c381811c822f4474382410a5a422484d80ec835b146c46941ab89221a341ae842b1ea5068e0d18d49021a34f20d1c115026234e20d0c477009e0d4c06983ee833b36b40868da682cf10940b3419b867609b20cbc33b045d065619d831283270cec116417786760cb2028c34900a104d6282805082630d1c028407380e6014208cc40100a1045e1a18050822b0d04028410d867a0142082c34d00a102be26682e680f304642594043829214ea01ed07d000100ce7b483b100f100b62699057000100ae2cc83b6801b003419c802b005a0d9c08383a512e500b63038f050b7500ae30385bc801b04540c7802b0b5a01240168f3906b60c642d6860721f6398c02485ad0672003481d910505c637b405d8551022d003634b8339019e010c086803d001a00cc7ea8551032d00ce29b8032805b14242d681150c0e02bc01685a704e6090c0a482e1019e0414162875504b23bac0fc8fd503ea154421d8ab8805b02bc303802d025e183422a80b706b6167a057c177014204ba016c1090262115413e402b831e181c05782e3005a398c52582e3207600aa016c607031e02bc171901f026a065478a818f0c0e02bc7ea82e3203e04d40ca810905a214dc27185b708ee3704005800d1ec6064c14f802d1b6a10dc214843b0d51065605b8355097d064e2838509023208cc349827b0b0204241e582ad07a2144c7a641358292064a057c5070c0e0ce408a80cf09220be41aa8551044e0b1c0578fb5017605640008135022e00f40c9801b0bcd056623b8158822f065408b41978716065613f82a68327033c09780a106020412038c07100a10646267853f08ea3edc00b8f39071a27bc1d280510c6a064481186df0c32064c0bb84e883270cac1d084170fc206843f941918592181c7da87e68313043c07a812d01ae41ac01241878dc23d6a07bc0f71b3d0606195805082ff180c0db417d830605ee0748040820f0da4083805082f30c7c028410f821e03a42f18492821f03a483b806501ae4124087413d827a008c00282e30df904f607a817903ca04f42f18024827b25fc0f882c1089604f4813808e82f33dfc7df410f947a023a06bc0051a3a008a051cf7f000901ae228836a80a3043c0bc806b00a205fc41d87e902f6233c17489fd137622ac06b88c90c0e028a0bdc06b08b205ec10188aa82f705e40bf883b219a41f4464417980a21fa40bc88ab00d605ec0be86070a3105f62c2903282f705e40bd806b0c0e0604162817d117206162d3822b0b7614c46bc8e8e830305e4455417d885e05f4316417b80d6181c028893d058a3ed4787817a82f301443f4818100d6181c0bc86370daa18b4733817f1076233c465818511a24204335889b1faa22220c2c06b02f2232c1fd86bd119106060bc805120fa40d43f4417980d6181c0bc88b900d605fc41d82bb0c6e1b54318865b00a2060400b82490ada01244638a9b119d05f6733817c83032e9c035417da04623420bcc06b0472169c2dd85b70996199c15f82a881a3169c06885ba8127024c87140b3a1e615aa028c10f0302146403581811fea06040598fd502fa132c28584f100d6301c2d680510af2115c0098fcb08be0f1c00040b382fa132c28584f30b5a0144035857901663ce40c082f9030a115c7e5822706122344171829b059609ec0bc8000830b2f74265850b09e60bac1c5417d82fa02cc0c08fd517ba34dc6b081cd1a0105f6035818102fa2e6c22f90468167060428c818107ea22e481d82e300d6) (ReplayFast.packedGroup 6 0x1740e38d748103021c1ae8080810f0574069808706ba3822043c30d02ba021c01d807d00ba05460e18dce81a702bc0ae803b039a034c03e805d02cd034e0e680af011a057403a835d02a2034c09280fd02cf06fc6ed4165825201e42b241638b5e0fca0acc1151c5d05560988e0280f3132c07d85b6802301e40084151834200420a6c1ab0021051e4838010827b0f14008412d9ea60042095c1ad0021049e0c58010801b00340084123824e0042090c167002104762f4801082230564008410f82ea0042083c121002104060b7801081ff19dc00840f5830e0042069c0d3002103ce2b8801081d7153400840b7816e0042074c5790021037625f801081b714e400840d98ce2004206bcfcd002101260248010819f441c00840cba0b2004205ec9ef002102b67e580108147199c008409f8d1a004204ece630021026e7ae801081331b8400840979e720042047c3810021023623b801081131154008408588f20042039c605002101c61d2801080df1244008406d891a0042033c48900210196242801080c3115c008404d8c0e0042020d03f002100962be8155028e2dd2011c02301fe2dd2011c14d028a31ea00fccc107c234a200cc36702f1004600c82a1012e028c04c8603013217f400882f1053a025c011801f0162058c7e98ea91d5e013200fc01f0196025c0208025011e3d2c032401f8132007c2fe86fd00230b8c05d81630aa2004462b404181ea2a2c0124023808200640308023011a0a1a011c0610032019c14b80410046069409e80ca80cf0064030801705f605ea030c0410046025c08880cb01ae069407a40238046043c012402382fe026200cc0990c06008c03080e9003202740b880cb004a0ba4545862d1cce02f406c40198046006403080e90132134c02081e504de0212030c183019600640c180cb0132008c26981e5010a0fec137809312fe0102011c1370046032c249817d01d2018407a80a301b9018609b80230926032c0be842f0132180c01282e90c5a399c003816880470264301842f011e009401180f5027a147402080cf00c207941bf808880c310bc0b24023885e05ac04780070366008a00cc0ad000b001400f81910b8a00641648061044a154413f80db0c2e03ac5c44061844e0b8c80f86070009007e0808004803b055c861400581320bb4002801f014618d42fe812d003a023c1468024803b027c102801f004a023c28d81b1023900660c48019003601bc150401980de00640c4806d003e03cc00b80ad0c6a063200cc189003e006400e83a9012e028c17b401d80da005c03883a9003a019c30480bb00c23f5411286831e5e0cbc08383f280cf0ea403381511a35019e1d4822502a2058c61c401d8752028c00b806d0d060074810812b02450066164819f0c6a026c7c081b700323b7c033818900da01cc0518f2905f216c45cf418d831a06bc14b41b78312027a0cfc09b0c6a062400f8103031a0a5c0d786fd05c60b941824123828a048a04dcec101360b2434d806d046d062603781910203181c080412382a232fa081c15100da055409a40f39f12006a067c0410146013200ccec11f021a6c04d80cf18a60064091801a81df3ed475080ee812304140288e2e810f382c0578e0280f30ecc1708607058a16141158755010e024408183010b7a09642d285d7069632dc03c82431faa10ec0798ab8807f06241758507007e0c3a0c4c1f3039e072c24d909a81c733941f18e4480f3067c03c40db81b6038a04fc1b70376006c04f8188837706dc074810f025a00940dd810f004a0274730808f05c60a3479d41bb800a02641468084836f18d409e41a997de051c60a41999c86043471941438286045c0288e2882872f440868bc481930f9c7f3401584f20f2424d80c9002a3b8a064c49d06360dc204ace2d00a22f52048c58521a102360028d1c809b08e407a8099012a050c01285bf0a3a2b146f980911bfe15bc11f823b012601342fe89e5060603d415c808d01920b0c70e409181ea050c012851d057215b42e786d10c920244046904b0191024607a8143004a147404a8c11012206ea0a1c0f501320b2c2fc808f147a3cac011409581ea026409680950a3e3044064841520d6023c2fc8024819303d404680990c06066406480250a3a07ac76281428193001407a82b9011a026430185fd004a14746f9823f0b9e3fc436482911cce03220ccc0990bfa14fc04740898472026430185fd011206a40cc82c703f63fba044c51704720b840db81c5000a008c1108fe3011201320e2c0f50a6e00940d281bb9d82032a0dbc08f000e008c161902e833303d404c85fd036e00140cc41b7811e28f407a41b385be40bc01280cb0a361474096863501e906c616f854114d60bfc2ad8473051e0af435784e9008219342d390df0d2505c60be8170821706cc08582a1032206c429f86c30f9d06ce01087f282170a843f08607021506be1bb8004834b02440d2410b835e1fd47ea8551021602ec29f8c7683631fd40d7c2a11736005a0d2c1d909bd00860108601002e0e4c4fd419983320132017c4bd005e06520c5c4770315064e5ec81311789063e0c78c5f0262319a0c7c10d022a318a0c0cbd9022a2f420bbc177183a043460d4177822a04c460c401b803613a2088c21b031102960f081db014901560d180450a89013602a8b911b02))) (q (q (ReplayFast.packedGroup 6 0x33942788ef11f3e0cc40058b75011a009c07380511ae6338200ccce7005e01c400c811716e900660038ce7003200ba001cce7005e01c40988115020a33846728b75036a000c03d402f99be001c00b81531991007629e808f003a14fc014c183108d007629f87f480370124000401980e2020a009c0610061003e16281848013353c1f08cc8800f025c04e80070032006c00e800900e603ac15f80bd059611a44f9862505ea0b8c1848aff00260bac08d807305960bd4171827f0612004c05d8551017a145c07b907d0126003c15a80f1018602a407083af0b82273c035400f8aa200fc0e68c4a8013001c00c801b0002003c038835706c200a416382c519ea018c12880ab0a6e307c1f081cf07be2fbc34b80088053013400c800f06c20d5c1ae807100ea001c000801d013a006c1848fb5044a154477980bb005e055c01a827f006e00a40438e20806f154401b83e1186100d605a85bc805f006404e8309044a02ec7da80070036056c0a6826b21e600bc01a831105f900d609b803f185a0aac61b402f8176154413f8029007e3194617814f18b500a62a880c31855003e00783a7003a00bc754800700320ccc7468029006a09fc02680af1c8500d600784d7009a16f2014c01d1d52001c00c8333001e027400d8225097200a401d831b1c02135c02780a71d422b6c1e88f86805f00bc0038019001e0ccc00e801b00723a34014818f006a2c7402984f501220b8c05282228073006404e803b1d42003c00e8e8d0082089402984f5009a00e2020c0191d1a001c1998091006e045401fc55104fe31ba01bc55104fe31a2017c00f074e018400c8007003a3a3402686c500da0fd4017842b03e606e406a80ef00b6055c0ff812d0b220dba017c2a5053a032a007c09d0032001c6d58055001e42aa014c18f0346030c0bb401d813a006404780e920920104813825d1da230ec03082c70a6e33d40144019809a02fc00e80070031007600e804d013a01e40b0815f001a003c285401d803a0d5404b401d89e2001c034815e800f00bc09180c501fe031c01b80030652022402680971fb600bc0038537014233d4031803e800f031c017807700060ca402680ad084604f408f837b013a3f6c02985a32136048400380bb003a03b2044c0030652023404483b10146022c0a381571e9d031e01b815f02c2025c00683a6818b025c1d382eb017f0584006815e816b370408d40b18526042200fc01f02823364058806501ad02c600f814119bd007e08180b1016a34ac1ab801f028e00f205cc3fb012502d609b8103010602c65b7813480ab132c07d804d0b6d00662dd85bd1fce015400c40af821a0562054c0b51139029e0b0803b1cfd026e10c8f468123027402680912206089a048c0f10aa2025c04e801b009a14fc6b58e21018603146158be1010e0e9c19983890331021e01a8121016203641b080a715fe007405c402b83062102013c08d00560db40f780fb004d00561f4808709f63f9c00a8ee30016041a043c0610706032200ac0150c15017e3ec805f10c102065ea81171c7101fe0a98d6a80fb02440c9405f8226210202ec1491e39003e02e8097009a1464277811109e613b41758e8d0072004c8818001001e056c6e0805e801f016c007807c80bf01fc36781bf060d0176026851909e605846e081c080ab39440b04039844e0c241718e90805f0134017806e806f01840468031809a01b2017c0ad00c20e9a00ec22703ee06f2001c01d0006025a00ec081003a023402d805f00ea01741f9813d084601b401781631c4a024c1e085ab1c7900be0aa8131038e3762001c08107ba04dc0018077007200dc2c4815b0062021c02a802f02663652043cca7194a3e7c0988ca8805f0f7402a8503005e3eac09981c31b99015602a83eb0252382a02ac0531f3e01340884031800600dc0ad803107d63e7c029c04d0b7500c601b8035214a01dc2c4803901020074018849700a601546798c95180a35d41e1816d10be09940948dae80ab01dc01b85890062125c02a81bf19390156040801d00ee00e42c48031092e014c1e1809280a7368c0df8dd8806300dc01a8077007202041ee813700aa00c409881cd1b4500c6712819d195e307411e83c301ca188c348824a800702041ee813700fa0d5c1b0800302ae00bc0298e251a9232bc1e1803103361a447658623032a131c05484c11b5a3dcc71d8239017e039460e4053826e0f740408157005e14ac092808d00a607346d181c71bb237d407e909b15fe085c219849b13f210f2029c13707ba02040ab802f024a04cc0e38c9d166a32cc2ab81cd196232841a58c94805f380c7058133194d000e040807d06c20d5c1ee813702b6026c6e080a9010e014c7018e0b19ae38341e0824b0d221a3c7658627032a00bc0018c131eca3cbc62c4087810e01f2054c0a91c4a130c71e40a9897a12ec713405387ba014c6ed8ddd19a637641e081970d221a3c7658627032a00bc0018c0d1eca3cbc6274053838e38946718e3d00a6098c1e08197018e1a440018ecb0329026e03e835706c2026c0548e0b037e021c6ed40a986ae021c0e6815081370d5c1b08dad1b2e071c6ba80878152118200ec08d0112026c1d881a7037204b400e807c81030234040809b034e013a040c03b0102136c06780f4810302bc0ae803b010e36b46cb808100fa) (ReplayFast.packedGroup 4 0x1340018f771f6a0fd404e829b0086026a001c04d011a006400081830012001c00f812f1072044c001401f809a001c0468fb507ea010c0b9401b8032052c00040158002023400c80850306036c04b80651faa20cc00d8f770b4a0afc77280148037025c00080190306036c0328fd51066021401480091976163c41c82bf06fa0056422851d19710026000808d003213a40154001811a002400084d305963ed400a8007011a00242748001052600f4084801901be04bc02f8c78802b02340048001052600f400d856d003223744588059117d002600c8119012e019400c802720fa0054081801f0012184a00ac019000e003400a40278172006200ac08d085604b4023835d00b90026051801500120002010c0070041005600a835700dd002e724800a8047000c011813b027e3232011c1391a6d005600380830017002c0408095002a391c0828bd4802b0cc404680b700ce0184623400b8032002c03e804b0006008c7288145030226b400a85b28017002c19481430032008c72880451ae6051c08c801a8017000c0058bd1028a0066003810a801700640058ef0803300646b984cd01323c2c1c38027028e00b46d480e2804f3c2c6b983831ca6012c12f8331049e04aa00cc3a7028601840568330800728cc5188ce7005e01c40018ce90032)) (q (ReplayFast.packedGroup 3 0x14c03c80f3000e001400780830a1613c406e810901990016001804d0b4e014c002800d0016043c0938f9f0199002e02680030b4e014c1aa8110800b0fcc080835502c9000e000804d00320014001800b0002001400c804d01e6001c05585e71faa03e434f80b30181002e02691030002001400c804d01e6002c008853704a2018c0d4401180020134079800720fa02c2005c005001300640268022800b001c02b8019008e00040038149009a03cc02180111e29000e08e800a80030064000804d000601fc71040018002001c042827f05c6001400e400381b60b8c0018005800a1bf2001c0db000e0234042801b002a) (ReplayFast.packedGroup 2 0x2013404f8001009a001400c80f3000e000c006800a800700640238003000e19d4004400ba0a21a540124005800a0e9c04b40058002004a001c001009a001c00185a700a616dc03c8005002e008408e800f01a200cc2b3858a800b000402680030b4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24748 : (runProg 6 (evenMask 217) (s24748,get4 s24748 0) p24748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [12] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h44 h56 h64 h72 h79 h80 h84 h92 h96 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u20 (R u8 Z1220 8) 20) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4960,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1145,(R Z6174 u80 80),Z1145,Z1145⟩,⟨(R u44 Z2251 44),(R (R Z6945 u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3302 124),(R Z7680 u24 24),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5192,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1411 u92 92),Z6384,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2448 44),(R (R Z7190 u24 24) u80 80),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3675⟩,⟨⟨Z504,Z5444,Z504,Z504⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6556,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,(R (R Z7410 u64 64) u80 80),Z2626,Z2626⟩,Z4116⟩,⟨⟨Z722,Z5976,Z722,Z722⟩,⟨(R Z1950 u40 40),(R Z6784 u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2986 124),(R (R Z7501 u24 24) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5022,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,(R Z6246 u24 24),Z1198,Z1198⟩,⟨(R u109 Z2313 109),(R (R Z7015 u40 40) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,(R (R Z7729 u64 64) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z291,(R (R Z5229 u15 15) u79 79),Z291,Z291⟩,⟨(R u93 Z1488 93),Z6428,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),(R Z7229 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758⟩,⟨⟨Z546,Z5527,Z546,Z546⟩,⟨Z1760,(R Z6616 u40 40),Z1760,Z1760⟩,⟨Z2754,(R (R Z7431 u24 24) u80 80),Z2754,Z2754⟩,Z4182⟩,⟨⟨(R Z930 u84 84),Z6012,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6807 u92 92),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u124 Z3032 124),(R (R Z7521 u64 64) u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5067 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R (R Z6306 u80 80) u92 92),Z1323,Z1323⟩,⟨(R u45 Z2330 45),(R Z7080 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3512,(R Z7790 u64 64),Z3512,Z3512⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5253 u15 15) u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1509 29),(R Z6470 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R (R Z7296 u80 80) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3857⟩,⟨⟨(R u44 Z572 44),Z5618,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u44 Z1826 44),(R Z6688 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2796 56),(R Z7450 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R u20 Z992 20),Z6066,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z2150 44),Z6842,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7559,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R Z6342 u80 80),Z1360,Z1360⟩,⟨(R u109 Z2362 109),(R Z7129 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3589⟩,⟨⟨Z475,(R (R Z5296 u15 15) u79 79),Z475,Z475⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6512 u92 92),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2578 49),(R Z7361 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3886⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5797,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1863,(R Z6747 u64 64),Z1863,Z1863⟩,⟨Z2893,(R (R Z7478 u64 64) u80 80),Z2893,Z2893⟩,(R (R Z4248 u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),(R Z6122 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2198 44),(R Z6880 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3211,Z7618,Z3211,Z3211⟩,(R (R Z4922 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4972,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1170 u24 24),(R Z6188 u24 24),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2260 44),Z6954,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3319,(R (R Z7697 u40 40) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5212 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1427 20),(R Z6400 u64 64),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2482 u108 108),(R Z7199 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3684⟩,⟨⟨Z508,Z5467,Z508,Z508⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6572 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2668 124),(R Z7414 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R u8 Z795 8),(R Z5984 u24 24),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1963,(R Z6789 u80 80),Z1963,Z1963⟩,⟨Z2991,(R Z7506 u24 24),Z2991,Z2991⟩,Z4404⟩⟩,⟨⟨⟨Z35,Z5041,Z35,Z35⟩,⟨(R u29 Z1255 29),Z6272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),Z7032,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R Z7740 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5235 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1492 93),Z6436,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R Z7242 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3763⟩,⟨⟨Z558,Z5567,Z558,Z558⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,⟨Z2777,(R (R Z7435 u80 80) u92 92),Z2777,Z2777⟩,Z4188⟩,⟨⟨Z934,Z6022,Z934,Z934⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6817 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3051,(R Z7530 u64 64),Z3051,Z3051⟩,Z4615⟩⟩,⟨⟨⟨Z88,Z5089,Z88,Z88⟩,⟨Z1330,(R Z6312 u80 80),Z1330,Z1330⟩,⟨(R u45 Z2334 45),Z7090,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3531,(R Z7809 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),(R (R Z5270 u15 15) u79 79),(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z6476 u24 24),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2549 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3873⟩,⟨⟨Z577,Z5633,Z577,Z577⟩,⟨(R u44 Z1833 44),(R Z6706 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2831,(R Z7455 u80 80),Z2831,Z2831⟩,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨(R u20 Z999 20),Z6080,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2171,Z6850,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7573 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5158,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1375,(R Z6354 u24 24),Z1375,Z1375⟩,⟨Z2382,Z7141,Z2382,Z2382⟩,Z3613⟩,⟨⟨Z485,(R (R Z5302 u15 15) u79 79),Z485,Z485⟩,⟨(R u93 Z1592 93),(R Z6520 u92 92),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R Z7387 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5845,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1869 u108 108),Z6761,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7484 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4314⟩,⟨⟨(R Z1117 u24 24),Z6134,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2232,(R Z6902 u80 80),Z2232,Z2232⟩,⟨(R Z3235 u64 64),(R Z7626 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4927 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1175,Z6214,Z1175,Z1175⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6977 u24 24),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3325,(R (R Z7707 u40 40) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z5217 u15 15) u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1474 29),(R Z6408 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7204 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3726⟩,⟨⟨Z512,Z5488,Z512,Z512⟩,⟨Z1735,Z6584,Z1735,Z1735⟩,⟨(R u113 Z2714 113),(R Z7419 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4138⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1970,(R Z6794 u24 24),Z1970,Z1970⟩,⟨(R Z3022 u60 60),(R Z7510 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R Z6290 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),Z7064,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,Z7761,Z3454,Z3454⟩⟩,⟨⟨Z300,(R (R Z5241 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1496 93),(R (R Z6450 u24 24) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),Z7260,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3827⟩,⟨⟨Z562,Z5586,Z562,Z562⟩,⟨(R Z1812 u103 103),Z6668,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2781 u120 120),(R (R Z7440 u80 80) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z979,Z6030,Z979,Z979⟩,⟨(R u109 Z2110 109),(R Z6824 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3089 124),(R Z7540 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5097,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1343,(R (R Z6320 u40 40) u80 80),Z1343,Z1343⟩,⟨(R u45 Z2338 45),(R (R Z7107 u24 24) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3539,Z7835,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5276 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),(R Z6488 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),Z7318,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3877⟩,⟨⟨(R u44 Z583 44),Z5646,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1847,Z6726,Z1847,Z1847⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7462 u40 40) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨(R u20 Z1009 20),Z6088,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z2183 u108 108),(R Z6855 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3181 u64 64),(R Z7582 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4906⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5164,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1400,Z6364,Z1400,Z1400⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7162 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3637⟩,⟨⟨Z491,Z5426,Z491,Z491⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z6534,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u113 Z2604 113),(R (R Z7400 u80 80) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4068⟩,⟨⟨Z695,Z5958,Z695,Z695⟩,⟨(R Z1920 u103 103),Z6770,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2970 u60 60),(R Z7489 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4332⟩,⟨⟨Z1122,Z6148,Z1122,Z1122⟩,⟨(R Z2238 u108 108),Z6928,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3260,(R (R Z7637 u24 24) u92 92),Z3260,Z3260⟩,(R (R Z4932 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4997,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z6224,Z1181,Z1181⟩,⟨(R u45 Z2303 45),Z6992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R (R Z7722 u64 64) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z281,(R (R Z5223 u15 15) u79 79),Z281,Z281⟩,⟨(R u93 Z1484 93),Z6416,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z7212,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3733⟩,⟨⟨(R Z537 u15 15),Z5502,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1750,(R Z6600 u64 64),Z1750,Z1750⟩,⟨(R u56 Z2745 56),(R (R (R Z7423 u24 24) u80 80) u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z4156⟩,⟨⟨(R u20 Z894 20),(R Z6000 u40 40),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1974,Z6801,Z1974,Z1974⟩,⟨(R u124 Z3028 124),(R (R Z7514 u40 40) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5061 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R Z6298 u80 80),Z1307,Z1307⟩,⟨(R u109 Z2325 109),(R (R Z7074 u40 40) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R (R Z7775 u40 40) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5248 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1505 29),(R Z6458 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R Z7286 u64 64),Z2522,Z2522⟩,Z3843⟩,⟨⟨Z566,Z5593,Z566,Z566⟩,⟨(R Z1817 u103 103),Z6678,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2785,(R Z7444 u80 80),Z2785,Z2785⟩,(R (R Z4204 u15 15) u79 79)⟩,⟨⟨(R Z985 u84 84),(R Z6054 u24 24),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z2122 109),(R Z6835 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7545 u40 40) u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1355 u92 92),(R Z6332 u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2358 109),(R Z7119 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3564,(R Z7851 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z460,(R (R Z5283 u15 15) u79 79),Z460,Z460⟩,⟨Z1553,(R Z6500 u92 92),Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R (R Z7345 u40 40) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3881⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5700,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1854,(R Z6736 u24 24),Z1854,Z1854⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R (R Z7466 u40 40) u80 80),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R u29 Z1044 29),Z6102,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2187,(R Z6873 u64 64),Z2187,Z2187⟩,⟨Z3206,Z7588,Z3206,Z3206⟩,Z4915⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5177,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1407 u92 92),(R Z6372 u40 40),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2411 109),(R Z7173 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3647⟩,⟨⟨Z499,Z5434,Z499,Z499⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),Z6548,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨(R u113 Z2614 113),(R Z7406 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4086⟩,⟨⟨(R Z718 u80 80),Z5968,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1946 u40 40),(R Z6780 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2979,Z7495,Z2979,Z2979⟩,Z4348⟩,⟨⟨Z1134,Z6156,Z1134,Z1134⟩,⟨(R u44 Z2244 44),(R (R Z6938 u40 40) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u96 Z3294 96),(R (R Z7662 u24 24) u40 40),(R u96 Z3294 96),(R u96 Z3294 96)⟩,Z4954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4961,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1146,Z6180,Z1146,Z1146⟩,⟨(R u44 Z2253 44),(R Z6948 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7688 u92 92),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5208 u15 15) u79 79),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1415 20),Z6386,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7191 u80 80) u92 92),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3677⟩,⟨⟨Z505,Z5447,Z505,Z505⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R (R Z7411 u24 24) u80 80),Z2628,Z2628⟩,Z4120⟩,⟨⟨(R u8 Z788 8),Z5978,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1951,(R (R Z6785 u40 40) u80 80),Z1951,Z1951⟩,⟨(R u124 Z2987 124),(R Z7502 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5027,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R Z6248 u24 24),Z1200,Z1200⟩,⟨(R u109 Z2314 109),Z7022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3413,(R Z7733 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z293,(R (R Z5230 u15 15) u79 79),Z293,Z293⟩,⟨(R u93 Z1489 93),Z6430,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R Z7234 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩,⟨⟨Z547,Z5550,Z547,Z547⟩,⟨Z1761,(R Z6620 u40 40),Z1761,Z1761⟩,⟨Z2768,(R (R Z7432 u24 24) u80 80),Z2768,Z2768⟩,Z4183⟩,⟨⟨(R Z931 u84 84),Z6014,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R u39 Z2001 39) u40 40),Z6812,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u124 Z3033 124),Z7522,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5068 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R (R Z6308 u80 80) u92 92),Z1327,Z1327⟩,⟨(R u45 Z2331 45),(R (R Z7081 u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,(R Z7793 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u8 Z355 8),(R (R Z5256 u15 15) u79 79),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u29 Z1510 29),(R Z6472 u24 24),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2530 49),(R Z7298 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3861⟩,⟨⟨Z573,Z5620,Z573,Z573⟩,⟨(R u44 Z1827 44),Z6692,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7451 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R u20 Z993 20),Z6068,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u44 Z2151 44),Z6844,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7560 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5133,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R Z6344 u80 80),Z1368,Z1368⟩,⟨(R u109 Z2363 109),Z7131,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3591⟩,⟨⟨Z478,(R (R Z5297 u15 15) u79 79),Z478,Z478⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6514 u92 92),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2586 49),Z7364,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4050⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5800,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1865 u108 108),Z6748,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2895 49),(R Z7479 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z6126 u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2199 44),(R Z6882 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3232 u64 64),(R Z7622 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4923 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4974,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1171 u24 24),(R Z6192 u92 92),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2264 44),(R Z6960 u92 92),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3320,(R Z7699 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z244,(R (R Z5213 u15 15) u79 79),Z244,Z244⟩,⟨(R (R Z1436 u32 32) u60 60),(R Z6402 u24 24),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7200 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3686⟩,⟨⟨Z509,Z5472,Z509,Z509⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6578,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7415 u40 40) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4130⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5986 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1964,(R Z6791 u80 80),Z1964,Z1964⟩,⟨Z2997,(R Z7507 u24 24),Z2997,Z2997⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),Z6274,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z7033 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3430,(R Z7743 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z5237 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1493 93),Z6440,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R Z7243 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3767⟩,⟨⟨(R Z559 u79 79),Z5570,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u39 Z1770 39),Z6656,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2778,(R (R (R Z7436 u40 40) u80 80) u92 92),Z2778,Z2778⟩,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z936,Z6024,Z936,Z936⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6818 u24 24) u92 92),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3079 124),(R Z7531 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1333,(R Z6314 u80 80),Z1333,Z1333⟩,⟨(R u45 Z2335 45),Z7091,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3533,(R Z7810 u40 40),Z3533,Z3533⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),(R (R Z5271 u15 15) u79 79),(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6478 u24 24),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2550 113),(R Z7308 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3874⟩,⟨⟨(R u44 Z578 44),Z5636,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1834,(R Z6708 u64 64),Z1834,Z1834⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7457 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨(R u20 Z1003 20),Z6082,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2172,Z6851,Z2172,Z2172⟩,⟨Z3158,(R Z7575 u24 24),Z3158,Z3158⟩,Z4731⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5159,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R Z6358 u92 92),Z1380,Z1380⟩,⟨(R u45 Z2383 45),(R Z7148 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3620⟩,⟨⟨Z486,(R (R Z5305 u15 15) u79 79),Z486,Z486⟩,⟨(R u93 Z1594 93),(R Z6524 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z7390,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z671,Z5868,Z671,Z671⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6763 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2942,(R (R Z7485 u64 64) u80 80),Z2942,Z2942⟩,Z4318⟩,⟨⟨(R Z1118 u24 24),Z6136,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2235,(R Z6906 u92 92),Z2235,Z2235⟩,⟨Z3237,(R Z7629 u64 64),Z3237,Z3237⟩,(R (R Z4928 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4990,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1177,Z6216,Z1177,Z1177⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6983 u92 92),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3326,(R (R (R Z7711 u40 40) u64 64) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z5220 u15 15) u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1475 29),Z6410,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7205,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3729⟩,⟨⟨Z522,Z5489,Z522,Z522⟩,⟨Z1736,Z6586,Z1736,Z1736⟩,⟨(R u113 Z2719 113),(R Z7420 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4150⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5994,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1971,(R Z6795 u92 92),Z1971,Z1971⟩,⟨(R Z3023 u60 60),(R (R Z7511 u24 24) u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5058 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),(R Z6292 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),(R (R Z7070 u24 24) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R Z7765 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z5242 u15 15) u79 79),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1497 93),(R (R Z6452 u24 24) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z7261,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3829⟩,⟨⟨(R Z563 u79 79),Z5588,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R Z1813 u103 103),(R Z6672 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2782 u120 120),(R (R Z7441 u80 80) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4200 u15 15) u79 79)⟩,⟨⟨Z980,Z6034,Z980,Z980⟩,⟨(R u109 Z2115 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7542 u40 40),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,Z4652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5108,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1350,(R Z6326 u80 80),Z1350,Z1350⟩,⟨(R u45 Z2339 45),(R (R Z7110 u24 24) u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3540,Z7844,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5278 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1534 93),(R Z6494 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),Z7323,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3878⟩,⟨⟨(R u44 Z584 44),Z5666,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1848,Z6727,Z1848,Z1848⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7463 u40 40) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R (R u20 Z1010 20) u24 24),Z6094,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R Z2184 u108 108),(R Z6857 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3182 u64 64),(R Z7583 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4908⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z5172,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1402,Z6366,Z1402,Z1402⟩,⟨(R u45 Z2394 45),Z7165,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3639⟩,⟨⟨Z496,Z5429,Z496,Z496⟩,⟨(R u96 (R Z1654 u92 92) 96),Z6536,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R u113 Z2605 113),(R Z7402 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4070⟩,⟨⟨Z696,Z5962,Z696,Z696⟩,⟨Z1924,Z6775,Z1924,Z1924⟩,⟨(R u124 Z2973 124),(R Z7490 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4334⟩,⟨⟨Z1124,Z6150,Z1124,Z1124⟩,⟨(R Z2239 u108 108),(R Z6932 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3261,(R (R Z7638 u24 24) u92 92),Z3261,Z3261⟩,(R (R Z4935 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5000,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1184,(R Z6232 u64 64),Z1184,Z1184⟩,⟨(R u45 Z2305 45),Z6995,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,(R Z7723 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z282,(R (R Z5225 u15 15) u79 79),Z282,Z282⟩,⟨(R u93 Z1485 93),(R Z6418 u40 40),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R Z7216 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩,⟨⟨(R Z538 u15 15),Z5508,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1755,(R Z6608 u40 40),Z1755,Z1755⟩,⟨(R u56 Z2748 56),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4163⟩,⟨⟨Z908,Z6006,Z908,Z908⟩,⟨Z1975,Z6802,Z1975,Z1975⟩,⟨(R u124 Z3029 124),(R Z7516 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5063 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1311,(R Z6300 u80 80),Z1311,Z1311⟩,⟨(R u109 Z2326 109),(R Z7076 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,Z7782,Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5249 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1506 29),(R Z6460 u24 24),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),(R Z7292 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3848⟩,⟨⟨Z568,Z5610,Z568,Z568⟩,⟨Z1818,Z6680,Z1818,Z1818⟩,⟨(R Z2786 u120 120),(R (R Z7445 u40 40) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4206 u15 15) u79 79)⟩,⟨⟨(R Z986 u84 84),(R Z6058 u92 92),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z2128 109),(R (R Z6838 u64 64) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7552,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,Z4668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5121,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1356 u92 92),(R Z6334 u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2359 109),(R Z7124 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3566⟩,⟨⟨Z470,(R (R Z5284 u15 15) u79 79),Z470,Z470⟩,⟨(R u29 Z1564 29),(R (R Z6502 u40 40) u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R Z7349 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3882⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5701,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1856,Z6742,Z1856,Z1856⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R (R Z7467 u40 40) u64 64) u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨(R u93 Z1070 93),Z6108,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2188 u108 108),Z6875,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3207,Z7599,Z3207,Z3207⟩,Z4916⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5182,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1408 u92 92),Z6378,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2420 109),(R Z7187 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3649⟩,⟨⟨Z500,Z5436,Z500,Z500⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),Z6550,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R u113 Z2615 113),(R Z7407 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4094⟩,⟨⟨(R Z719 u80 80),(R Z5970 u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1947 u40 40),(R (R Z6781 u24 24) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2983 124),Z7496,(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4350⟩,⟨⟨Z1137,Z6162,Z1137,Z1137⟩,⟨(R u44 Z2246 44),(R Z6941 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3296 124),(R (R Z7663 u24 24) u40 40),(R u124 Z3296 124),(R u124 Z3296 124)⟩,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4964,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z6184,Z1148,Z1148⟩,⟨(R u44 Z2255 44),Z6950,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u96 Z3306 96),(R Z7693 u92 92),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5209 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1416,Z6388,Z1416,Z1416⟩,⟨Z2469,(R Z7192 u80 80),Z2469,Z2469⟩,Z3680⟩,⟨⟨Z506,Z5449,Z506,Z506⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6566 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R Z7412 u80 80) u92 92),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,(R (R Z4122 u15 15) u79 79)⟩,⟨⟨Z790,Z5980,Z790,Z790⟩,⟨Z1954,(R Z6787 u80 80),Z1954,Z1954⟩,⟨(R u124 Z2988 124),(R Z7503 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5028,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),(R Z6252 u92 92),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2315 109),Z7029,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,Z7735,Z3417,Z3417⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z5233 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1490 93),Z6432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z7238 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761⟩,⟨⟨Z548,Z5552,Z548,Z548⟩,⟨Z1762,(R Z6624 u40 40),Z1762,Z1762⟩,⟨Z2769,(R (R (R Z7433 u24 24) u64 64) u80 80),Z2769,Z2769⟩,Z4184⟩,⟨⟨(R Z932 u84 84),Z6016,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2067,Z6813,Z2067,Z2067⟩,⟨(R u124 Z3034 124),(R Z7523 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5071 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,(R Z6309 u80 80),Z1328,Z1328⟩,⟨(R u45 Z2332 45),(R Z7083 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3528,(R Z7796 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z5257 u15 15) u79 79),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6473 u24 24),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2531 49),(R Z7303 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3866⟩,⟨⟨(R u44 Z574 44),Z5623,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1828,Z6694,Z1828,Z1828⟩,⟨(R u39 Z2807 39),(R (R Z7452 u64 64) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨(R u20 Z997 20),(R Z6072 u40 40),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u44 Z2152 44),(R Z6847 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7567 u24 24) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4692⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z6350,Z1369,Z1369⟩,⟨(R u109 Z2364 109),Z7133,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3594⟩,⟨⟨Z482,(R (R Z5298 u15 15) u79 79),Z482,Z482⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z6516 u92 92),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2587 49),(R Z7369 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4052⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5809,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1866 u108 108),(R Z6749 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7481 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z1095,Z6130,Z1095,Z1095⟩,⟨Z2209,Z6896,Z2209,Z2209⟩,⟨(R Z3233 u64 64),Z7624,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4924 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1172 u24 24),(R Z6204 u40 40),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6962,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3323,(R Z7702 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z247,(R (R Z5215 u15 15) u79 79),Z247,Z247⟩,⟨(R u29 Z1468 29),(R Z6404 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7201 u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3688⟩,⟨⟨Z510,Z5475,Z510,Z510⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R Z7417 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4132⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5988 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1966,(R (R Z6792 u64 64) u80 80),Z1966,Z1966⟩,⟨Z2999,(R Z7508 u24 24),Z2999,Z2999⟩,Z4444⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5049,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),Z6276,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),(R Z7038 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R (R Z7747 u40 40) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z298,(R (R Z5238 u15 15) u79 79),Z298,Z298⟩,⟨(R u93 Z1494 93),Z6444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),(R (R Z7247 u64 64) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩,⟨⟨(R Z560 u79 79),Z5576,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1789,Z6660,Z1789,Z1789⟩,⟨Z2779,(R (R Z7438 u80 80) u92 92),Z2779,Z2779⟩,(R (R Z4195 u15 15) u79 79)⟩,⟨⟨(R u20 Z941 20),(R Z6026 u64 64),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6821 u24 24) u40 40),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3080 124),Z7533,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5095,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R Z6316 u80 80),Z1341,Z1341⟩,⟨(R u45 Z2336 45),(R Z7095 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3536,(R (R Z7811 u40 40) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5272 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R Z6482 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z7311,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3875⟩,⟨⟨(R u44 Z580 44),Z5637,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u44 Z1838 44),(R Z6712 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2835 u120 120),(R Z7459 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R u20 Z1004 20),Z6084,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2180,Z6852,Z2180,Z2180⟩,⟨Z3175,(R Z7578 u92 92),Z3175,Z3175⟩,Z4732⟩⟩,⟨⟨⟨Z141,Z5160,Z141,Z141⟩,⟨Z1382,(R Z6360 u92 92),Z1382,Z1382⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7158,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3632⟩,⟨⟨Z488,(R (R Z5306 u15 15) u79 79),Z488,Z488⟩,⟨(R u96 Z1641 96),(R Z6528 u92 92),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u113 Z2602 113),(R Z7398 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4062⟩,⟨⟨Z682,Z5954,Z682,Z682⟩,⟨(R u109 Z1905 109),(R Z6764 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2946,(R Z7486 u80 80),Z2946,Z2946⟩,Z4320⟩,⟨⟨(R Z1119 u24 24),(R Z6140 u40 40),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2236 u108 108),Z6911,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3258,(R Z7631 u64 64),Z3258,Z3258⟩,(R (R Z4930 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4995,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1179,Z6218,Z1179,Z1179⟩,⟨(R u45 Z2297 45),(R Z6987 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R Z7718 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z5221 u15 15) u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1477 29),Z6412,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z7206,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3730⟩,⟨⟨(R Z534 u15 15),Z5493,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1737,Z6588,Z1737,Z1737⟩,⟨Z2731,(R Z7421 u80 80),Z2731,Z2731⟩,Z4152⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5996,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1972,(R Z6798 u40 40),Z1972,Z1972⟩,⟨(R Z3024 u60 60),(R Z7512 u92 92),(R Z3024 u60 60),(R Z3024 u60 60)⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5059 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),(R Z6294 u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2323 109),(R (R Z7071 u80 80) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R Z7770 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5245 u15 15) u79 79),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1499 93),(R Z6454 u24 24),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z7280,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3830⟩,⟨⟨(R Z564 u79 79),Z5591,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1814 u103 103),Z6674,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2783 u120 120),(R (R Z7442 u80 80) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R Z983 u84 84),(R Z6042 u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z2116 109),(R Z6833 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7543 u40 40),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩,Z4655⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5109,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,(R Z6328 u80 80),Z1353,Z1353⟩,⟨(R u109 Z2356 109),(R Z7112 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3543,(R Z7845 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z455,(R (R Z5279 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1535 93),(R Z6496 u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z7331 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3879⟩,⟨⟨(R u44 Z585 44),Z5675,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1850,Z6732,Z1850,Z1850⟩,⟨(R Z2839 u103 103),(R (R Z7464 u40 40) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R (R u20 Z1014 20) u24 24),(R Z6098 u64 64),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R Z2185 u108 108),(R (R Z6862 u40 40) u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3183,(R Z7584 u92 92),Z3183,Z3183⟩,Z4912⟩⟩,⟨⟨⟨Z176,Z5173,Z176,Z176⟩,⟨Z1403,Z6368,Z1403,Z1403⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7166 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3642⟩,⟨⟨Z497,Z5430,Z497,Z497⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z6540 u40 40),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨(R u113 Z2612 113),(R (R Z7403 u40 40) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4074⟩,⟨⟨Z714,Z5964,Z714,Z714⟩,⟨Z1943,(R Z6778 u64 64),Z1943,Z1943⟩,⟨(R u124 Z2975 124),Z7492,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4336⟩,⟨⟨Z1132,Z6152,Z1132,Z1132⟩,⟨(R Z2240 u108 108),(R (R Z6934 u24 24) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3263,(R Z7643 u24 24),Z3263,Z3263⟩,(R (R Z4936 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R Z6234 u80 80),Z1195,Z1195⟩,⟨(R u45 Z2310 45),Z7003,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R Z7725 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z283,(R (R Z5226 u15 15) u79 79),Z283,Z283⟩,⟨(R u93 Z1486 93),(R Z6420 u40 40),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z7218,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3738⟩,⟨⟨Z541,Z5514,Z541,Z541⟩,⟨Z1756,(R Z6610 u40 40),Z1756,Z1756⟩,⟨(R u56 Z2749 56),(R (R Z7428 u24 24) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4164⟩,⟨⟨Z926,Z6008,Z926,Z926⟩,⟨Z1976,(R Z6805 u64 64),Z1976,Z1976⟩,⟨(R u124 Z3030 124),(R Z7517 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5064 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,(R (R Z6302 u24 24) u80 80),Z1321,Z1321⟩,⟨(R u109 Z2328 109),(R Z7077 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5251 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1507 29),(R (R Z6462 u24 24) u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R Z7294 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3849⟩,⟨⟨(R u44 Z569 44),Z5611,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u44 Z1820 44),Z6682,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2787,(R Z7447 u80 80),Z2787,Z2787⟩,(R (R Z4214 u15 15) u79 79)⟩,⟨⟨Z988,(R Z6060 u92 92),Z988,Z988⟩,⟨Z2133,Z6839,Z2133,Z2133⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7556 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,Z4671⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5122,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1357 u92 92),(R Z6336 u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2360 109),(R (R Z7127 u64 64) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3575⟩,⟨⟨Z471,(R (R Z5292 u15 15) u79 79),Z471,Z471⟩,⟨(R u29 Z1566 29),(R (R Z6504 u40 40) u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2574,(R Z7351 u92 92),Z2574,Z2574⟩,Z3883⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5754,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7474 u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R u93 Z1076 93),(R Z6110 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2189,Z6876,Z2189,Z2189⟩,⟨Z3208,Z7602,Z3208,Z3208⟩,Z4919⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5185,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1409 u92 92),Z6380,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7188 u80 80),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3671⟩,⟨⟨Z501,Z5438,Z501,Z501⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6552,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7408 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4096⟩,⟨⟨(R Z720 u80 80),(R Z5972 u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1948 u40 40),(R (R Z6782 u80 80) u92 92),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2984 124),Z7497,(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4352⟩,⟨⟨Z1140,(R Z6166 u64 64),Z1140,Z1140⟩,⟨(R u44 Z2247 44),(R Z6942 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7673 u24 24),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4965,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1167,(R Z6186 u24 24),Z1167,Z1167⟩,⟨(R u44 Z2257 44),(R Z6951 u40 40),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R (R Z7696 u64 64) u92 92),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5210 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1421 20),Z6392,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2475,(R Z7197 u80 80),Z2475,Z2475⟩,Z3682⟩,⟨⟨Z507,Z5466,Z507,Z507⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6568 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2662 124),(R Z7413 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R u8 Z792 8),(R Z5982 u24 24),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1962,(R Z6788 u80 80),Z1962,Z1962⟩,⟨Z2990,(R (R Z7504 u24 24) u40 40),Z2990,Z2990⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5036,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z6264 u40 40),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2316 109),(R Z7030 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,Z7738,Z3422,Z3422⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5234 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1491 93),Z6434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z7239 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩,⟨⟨Z554,Z5554,Z554,Z554⟩,⟨Z1763,(R (R Z6628 u40 40) u64 64),Z1763,Z1763⟩,⟨Z2770,(R (R Z7434 u80 80) u92 92),Z2770,Z2770⟩,Z4187⟩,⟨⟨(R Z933 u84 84),Z6020,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6814,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z7525,(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4604⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5072 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R Z6310 u80 80),Z1329,Z1329⟩,⟨(R u45 Z2333 45),(R Z7087 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3530,(R (R Z7807 u40 40) u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u8 Z364 8),(R (R Z5268 u15 15) u79 79),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z6474 u24 24),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2532 49),(R Z7305 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3868⟩,⟨⟨(R u44 Z575 44),Z5632,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u44 Z1832 44),(R Z6700 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2828,(R (R Z7453 u40 40) u80 80),Z2828,Z2828⟩,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R u20 Z998 20),Z6078,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2156,(R Z6848 u40 40),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7572 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5156,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,Z6352,Z1370,Z1370⟩,⟨(R u109 Z2365 109),Z7139,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3596⟩,⟨⟨Z483,(R (R Z5301 u15 15) u79 79),Z483,Z483⟩,⟨(R u93 Z1590 93),(R Z6518 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z7376 u40 40) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5842,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1868 u108 108),(R Z6753 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4252 u15 15) u79 79)⟩,⟨⟨Z1114,Z6132,Z1114,Z1114⟩,⟨Z2229,Z6897,Z2229,Z2229⟩,⟨(R Z3234 u64 64),Z7625,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4925 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4985,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u24 24),Z6212,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6974 u24 24) u40 40),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3324,(R Z7703 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z5216 u15 15) u79 79),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u29 Z1470 29),(R Z6406 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2485 u80 80),(R Z7203 u24 24),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3725⟩,⟨⟨Z511,Z5476,Z511,Z511⟩,⟨Z1733,Z6582,Z1733,Z1733⟩,⟨(R u113 Z2708 113),(R Z7418 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4134⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5990,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1969,Z6793,Z1969,Z1969⟩,⟨Z3018,(R Z7509 u24 24),Z3018,Z3018⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5050,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z6280,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z7049,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R Z7758 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z5240 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1495 93),(R Z6448 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),Z7259,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3826⟩,⟨⟨(R Z561 u79 79),Z5580,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1800,Z6664,Z1800,Z1800⟩,⟨Z2780,(R (R Z7439 u80 80) u92 92),Z2780,Z2780⟩,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨Z962,(R Z6028 u64 64),Z962,Z962⟩,⟨(R u45 Z2084 45),(R Z6823 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3083 124),Z7537,(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5096,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1342,(R (R Z6318 u40 40) u80 80),Z1342,Z1342⟩,⟨(R u45 Z2337 45),Z7098,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3538,(R (R Z7816 u40 40) u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5275 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),(R Z6484 u24 24),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R Z7312 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3876⟩,⟨⟨(R u44 Z581 44),Z5645,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1845,Z6714,Z1845,Z1845⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7460 u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4229 u15 15) u79 79)⟩,⟨⟨(R u20 Z1005 20),Z6085,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2182,Z6853,Z2182,Z2182⟩,⟨(R Z3180 u64 64),(R Z7579 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z5163,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1383,Z6362,Z1383,Z1383⟩,⟨(R u45 Z2385 45),Z7159,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3633⟩,⟨⟨Z489,(R (R Z5312 u15 15) u79 79),Z489,Z489⟩,⟨(R u96 Z1647 96),(R (R Z6532 u64 64) u92 92),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2603 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4064⟩,⟨⟨Z694,Z5956,Z694,Z694⟩,⟨(R u109 Z1906 109),(R Z6768 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2965,(R (R Z7488 u64 64) u80 80),Z2965,Z2965⟩,Z4330⟩,⟨⟨(R Z1121 u24 24),Z6146,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2237 u108 108),Z6927,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3259,(R Z7632 u64 64),Z3259,Z3259⟩,(R (R Z4931 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4996,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,Z6220,Z1180,Z1180⟩,⟨(R u45 Z2299 45),(R Z6988 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,(R Z7719 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z267,(R (R Z5222 u15 15) u79 79),Z267,Z267⟩,⟨(R u29 Z1483 29),Z6414,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2496 49),(R Z7207 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3732⟩,⟨⟨Z536,Z5501,Z536,Z536⟩,⟨Z1749,Z6592,Z1749,Z1749⟩,⟨Z2734,(R (R Z7422 u64 64) u80 80),Z2734,Z2734⟩,Z4155⟩,⟨⟨Z883,(R Z5998 u40 40),Z883,Z883⟩,⟨Z1973,Z6800,Z1973,Z1973⟩,⟨(R u124 Z3026 124),(R Z7513 u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5060 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,(R Z6296 u80 80),Z1304,Z1304⟩,⟨(R u109 Z2324 109),(R Z7072 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R Z7771 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5246 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1500,(R Z6456 u24 24),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z7285,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3831⟩,⟨⟨Z565,Z5592,Z565,Z565⟩,⟨Z1815,Z6676,Z1815,Z1815⟩,⟨(R Z2784 u120 120),(R (R (R Z7443 u64 64) u80 80) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R Z984 u84 84),Z6052,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z2121 109),(R Z6834 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7544 u40 40),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,Z4656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5117,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1354 u92 92),(R Z6330 u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2357 109),(R Z7114 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3563,(R Z7850 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z459,(R (R Z5280 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1536 93),(R Z6498 u92 92),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2556 113),(R Z7344 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3880⟩,⟨⟨Z593,Z5688,Z593,Z593⟩,⟨Z1851,(R Z6733 u80 80),Z1851,Z1851⟩,⟨(R u56 Z2841 56),(R (R Z7465 u40 40) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1042,(R Z6100 u64 64),Z1042,Z1042⟩,⟨(R Z2186 u108 108),Z6869,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3205,(R (R Z7587 u64 64) u92 92),Z3205,Z3205⟩,Z4914⟩⟩,⟨⟨⟨Z182,Z5176,Z182,Z182⟩,⟨Z1406,(R Z6370 u40 40),Z1406,Z1406⟩,⟨(R u109 Z2409 109),(R Z7169 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨Z498,Z5433,Z498,Z498⟩,⟨(R u96 (R Z1656 u80 80) 96),Z6546,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u113 Z2613 113),(R Z7405 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4082⟩,⟨⟨Z715,Z5966,Z715,Z715⟩,⟨(R Z1945 u40 40),(R Z6779 u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2976 124),(R Z7493 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4344⟩,⟨⟨Z1133,Z6154,Z1133,Z1133⟩,⟨(R u44 Z2243 44),(R (R Z6935 u80 80) u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3291 124),(R (R Z7661 u24 24) u40 40),(R u124 Z3291 124),(R u124 Z3291 124)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5020,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,Z6244,Z1196,Z1196⟩,⟨(R u45 Z2312 45),Z7004,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3341,(R (R Z7726 u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z290,(R (R Z5228 u15 15) u79 79),Z290,Z290⟩,⟨(R u93 Z1487 93),Z6426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z7224,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨Z542,Z5516,Z542,Z542⟩,⟨Z1759,(R Z6612 u40 40),Z1759,Z1759⟩,⟨(R u56 Z2750 56),(R (R Z7429 u24 24) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4172⟩,⟨⟨Z927,Z6010,Z927,Z927⟩,⟨(R u39 Z1996 39),(R Z6806 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3031 124),(R Z7518 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5066 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R (R Z6304 u24 24) u80 80),Z1322,Z1322⟩,⟨Z2329,(R Z7078 u80 80),Z2329,Z2329⟩,⟨Z3510,Z7789,Z3510,Z3510⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5252 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1508 29),(R (R Z6464 u24 24) u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2527 49),(R (R Z7295 u24 24) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3856⟩,⟨⟨Z571,Z5612,Z571,Z571⟩,⟨Z1821,Z6684,Z1821,Z1821⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7448 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R (R Z4215 u15 15) u79 79)⟩,⟨⟨(R u20 Z991 20),Z6062,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2136,(R Z6840 u40 40),Z2136,Z2136⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7558,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5131,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1359 u92 92),(R Z6340 u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2361 109),Z7128,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3585⟩,⟨⟨Z472,(R (R Z5293 u15 15) u79 79),Z472,Z472⟩,⟨(R u29 Z1568 29),(R Z6510 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R (R Z7352 u64 64) u92 92),Z2575,Z2575⟩,Z3884⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5768,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1860,Z6744,Z1860,Z1860⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7477 u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨(R u93 Z1077 93),Z6114,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2197 44),(R Z6877 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3209,(R Z7604 u64 64),Z3209,Z3209⟩,Z4920⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5186,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1410 u92 92),Z6382,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2435,(R Z7189 u80 80),Z2435,Z2435⟩,Z3672⟩,⟨⟨Z502,Z5441,Z502,Z502⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7409 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4114⟩,⟨⟨(R Z721 u80 80),Z5974,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1949,(R Z6783 u80 80),Z1949,Z1949⟩,⟨(R u124 Z2985 124),(R Z7500 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4362⟩,⟨⟨Z1143,(R Z6168 u64 64),Z1143,Z1143⟩,⟨(R u44 Z2249 44),(R Z6944 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u96 Z3300 96),(R Z7679 u24 24),(R u96 Z3300 96),(R u96 Z3300 96)⟩,Z4959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24748 ok24748)
