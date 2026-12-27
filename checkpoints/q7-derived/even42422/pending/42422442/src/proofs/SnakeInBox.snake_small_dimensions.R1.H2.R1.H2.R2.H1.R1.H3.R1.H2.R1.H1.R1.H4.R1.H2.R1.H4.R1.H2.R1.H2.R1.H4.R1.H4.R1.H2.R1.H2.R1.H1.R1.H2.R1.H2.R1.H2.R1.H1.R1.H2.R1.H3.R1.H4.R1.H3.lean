import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s20771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 684626313969074192) (lf 57349) (lf 57349)) (node (lf 88859811120685952419553314) (lf 90169483231246) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 57729259986953) (lf 208914457788476)) (node (node (lf 79790579942186610048679940) (lf 6715398552731947221016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318524510375) (lf 134152767569976) (lf 97318524510375) (lf 97318524510375)) (lf 663629) (lf 3522863)) (node (node (lf 1224988445433233416) (lf 810743593928343582) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 7674737355146901635140) (lf 135802102669479) (lf 135802102669479)) (lf 53332555800657) (lf 3424633)) (node (node (lf 1253401) (lf 819754094670823476) (lf 1253401) (lf 1253401)) (lf 12685058205) (lf 128108541542600) (lf 95668450738206))) (node (node (node (lf 872488965) (lf 819734300642836496) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 107762072190996) (lf 31338833174537) (lf 31338833174537)) (lf 128107132035271) (lf 3416479)) (node (node (lf 900803498022609028) (lf 918817892639277080) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702673) (lf 118761215164496) (lf 11879702673) (lf 11879702673)) (lf 114912656949392) (lf 3195205)) (node (node (lf 936845489248256136) (lf 900825483422728222) (lf 936845489248256136) (lf 936845489248256136)) (lf 31339772715033) (lf 1990891) (lf 684626310546522128)) (node (node (lf 101715094462601) (lf 900825485033406528) (lf 101715094462601) (lf 101715094462601)) (lf 1441187619047702584) (lf 909359) (lf 109955995164712))) (node (node (node (lf 13221601413) (lf 819734302790434832) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 140749300744214) (lf 11745452171) (lf 11745452171)) (lf 8560226109437932765320) (lf 3277077)) (node (node (lf 13758472331) (lf 85768349745180) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864357) (lf 135256305746036) (lf 64325255864357) (lf 64325255864357)) (lf 48934106488855) (lf 3359055)) (node (node (lf 10268876947) (lf 918834384642424872) (lf 10268876947) (lf 10268876947)) (lf 106115288703129) (lf 16443580645) (lf 734172511369134104)) (node (node (lf 10478164998020038606860) (lf 101164197019656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1153027620231119024) (lf 135256306770098) (lf 864790095440904244))) (node (node (node (lf 10134560903) (lf 702645111196188696) (lf 10134560903) (lf 10134560903)) (node (lf 846773498378748044) (lf 13154779204) (lf 846773498378748044) (lf 846773498378748044)) (lf 130305886822541) (lf 3178789)) (node (node (lf 25840603750407) (lf 819740899860201500) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759956) (lf 1153049059096592422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510288969) (lf 3473761)) (node (node (lf 47830433718279) (lf 7084369475098456277038) (lf 47830433718279) (lf 47830433718279)) (lf 1548467) (lf 16577798375) (lf 107212853018652)) (node (node (lf 1400995) (lf 7305793433487435923464) (lf 1400995) (lf 1400995)) (lf 8412634141899923931268) (lf 7986913369) (lf 109957605818403)))) (node (node (node (node (lf 1204357) (lf 6641530507245635469328) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 108861181181966) (lf 100617059360903) (lf 100617059360903)) (lf 48933166948361) (lf 2105583)) (node (node (lf 79791760605869320014209030) (lf 783709903817916440) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403519221927) (lf 114362363281476) (lf 131403519221927) (lf 131403519221927)) (lf 794705) (lf 3522871)) (node (node (lf 97316511015053) (lf 918829986595848222) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925158) (lf 8560226106682844512324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556802128) (lf 3187075)) (node (node (lf 31337759301641) (lf 864790090944610356) (lf 31337759301641) (lf 31337759301641)) (lf 4362592303) (lf 16040960235) (lf 105557411520542))) (node (node (node (lf 1409392645) (lf 6641611572038928285712) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 17181081620) (lf 57728185999397) (lf 57728185999397)) (lf 119311039013061) (lf 3547567)) (node (node (lf 5033271307) (lf 783712100156686364) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 17181573200) (lf 1466419) (lf 1466419)) (lf 16443449541) (lf 3342661)) (node (node (lf 10134659219) (lf 109957605818398) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 1990819) (lf 107212047630352)) (node (node (lf 119307280490633) (lf 918844281589432392) (lf 119307280490633) (lf 119307280490633)) (lf 175926223028280) (lf 7449976937) (lf 810743593928343587))) (node (node (node (lf 7231862348606289805445) (lf 864770299735310352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906250923) (lf 127554355527716) (lf 15906250923) (lf 15906250923)) (lf 630859) (lf 3424537)) (node (node (lf 13758505101) (lf 7379481341585722294300) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337364) (lf 1153012775078117412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426780905495) (lf 3359063)) (node (node (lf 99516339658901) (lf 918839882200645672) (lf 99516339658901) (lf 99516339658901)) (lf 105565532897432) (lf 15906676933) (lf 107212584501272)) (node (node (lf 103364630315148) (lf 135249057988616) (lf 103364630315148) (lf 103364630315148)) (lf 581699) (lf 958565) (lf 98966986031156))) (node (node (node (lf 11208351879) (lf 819738698689265688) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877562298508) (lf 15570698344) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 129756332400780) (lf 3326245)) (node (node (lf 96216999387271) (lf 864776896805077020) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508503) (lf 140750643134532) (lf 65424767508503) (lf 65424767508503)) (lf 14564270233) (lf 3162467)) (node (node (lf 30238650327047) (lf 819750796135940142) (lf 30238650327047) (lf 30238650327047)) (lf 1466539) (lf 16040911015) (lf 810733699330375708)) (node (node (lf 88255274414891845003001860) (lf 1153029265873731592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 109964519030918) (lf 7852597337) (lf 112156629106723)))) (node (node (node (node (lf 1335431) (lf 79167521800208) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 129751902421006) (lf 819750800901554310) (lf 819750800901554310)) (lf 57729796874249) (lf 3162371)) (node (node (lf 84122371432581) (lf 810731501582188568) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971431) (lf 134153572876356) (lf 131403384971431) (lf 131403384971431)) (lf 6510223437) (lf 3375425)) (node (node (lf 114910844559503) (lf 900818886352863262) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653868811560468630) (lf 8560262136579375169606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925349) (lf 3416479)) (node (node (lf 48929945329673) (lf 98962489655348) (lf 48929945329673) (lf 48929945329673)) (lf 4228243487) (lf 893035) (lf 112155286855710))) (node (node (node (lf 4630683653) (lf 783705506442493968) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 101165136543766) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 119310502109321) (lf 3326217)) (node (node (lf 1155085) (lf 900805692213149724) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 129757942218856) (lf 12148170899) (lf 12148170899)) (lf 16376332484) (lf 3293511)) (node (node (lf 1220629) (lf 810743593928343592) (lf 1220629) (lf 1220629)) (lf 3825639449) (lf 7047258149) (lf 864780748316999696)) (node (node (lf 972878684850667668) (lf 13153894427) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115557171377) (lf 1657385143260479568) (lf 95663283355683))) (node (node (node (lf 2617319431) (lf 918813495263854608) (lf 2617319431) (lf 2617319431)) (node (lf 12685025445) (lf 101166210285606) (lf 12685025445) (lf 12685025445)) (lf 44535388872717) (lf 3490077)) (node (node (lf 7526974222789667537028) (lf 6715425576528734748700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 1098975077108449316) (lf 99517816152213) (lf 99517816152213)) (lf 12618104419557713690646) (lf 3359067)) (node (node (lf 12147957909) (lf 112156629106728) (lf 12147957909) (lf 12147957909)) (lf 499755) (lf 7449944167) (lf 83568655622168)) (node (node (lf 10551816850382935736334) (lf 792724803009429512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1630403) (lf 134706416615604) (lf 107214598307894))) (node (node (node (lf 13356032135) (lf 83569326407704) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 16510222454) (lf 61026049810471) (lf 61026049810471)) (lf 7449747471) (lf 3326247)) (node (node (lf 95667176464522) (lf 85768350122012) (lf 95667176464522) (lf 95667176464522)) (node (lf 93696104730989123407855638) (lf 1071971072335528016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 680011) (lf 3285391)) (node (node (lf 100615582834835) (lf 864786792409727022) (lf 100615582834835) (lf 100615582834835)) (lf 532541) (lf 1908841) (lf 864776894858919964)) (node (node (lf 1026919682161262724) (lf 1153030365385375752) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1646665) (lf 1693418338862825560) (lf 6443155523)))) (node (node (node (node (lf 1597579) (lf 864770297587548176) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1044931880103510030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912455614661) (lf 3260675)) (node (node (lf 7379382255801213173892) (lf 819738701508034584) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715651750) (lf 118760544075846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436416017) (lf 3506497)) (node (node (lf 792713258540826760) (lf 864791188308672542) (lf 792713258540826760) (lf 792713258540826760)) (lf 3825655861) (lf 1925351) (lf 3539325)) (node (node (lf 10330573028832560988168) (lf 900819987475267638) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12819292335) (lf 15906676941) (lf 6442999838))) (node (node (node (lf 11074084997) (lf 810727103535677456) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 127553416003606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 128107132035209) (lf 3408145)) (node (node (lf 9887797105876965343236) (lf 783712100156768284) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 135255768875116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16376168596) (lf 3375437)) (node (node (lf 29139004497941) (lf 864790088797028392) (lf 29139004497941) (lf 29139004497941)) (lf 3825541145) (lf 7852564549) (lf 107212048089104)) (node (node (lf 237595) (lf 82472499068936) (lf 237595) (lf 237595)) (lf 869299194305118384) (lf 202317388120144) (lf 95663954616366))) (node (node (node (lf 2617434119) (lf 6641530511643681980440) (lf 2617434119) (lf 2617434119)) (node (lf 15906349233) (lf 127554489745446) (lf 15906349233) (lf 15906349233)) (lf 100344237589254090412032012) (lf 3440927)) (node (node (lf 2080514063) (lf 810733701276532764) (lf 2080514063) (lf 2080514063)) (node (lf 134702591025301) (lf 972874287676063782) (lf 134702591025301) (lf 134702591025301)) (lf 6510288983) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 7379508373079091216430) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516123) (lf 7986798663) (lf 89620666892316)) (node (node (lf 352291) (lf 1071953477465128968) (lf 352291) (lf 352291)) (lf 11953940561512599404548) (lf 16577880247) (lf 105559559266368))) (node (node (node (lf 22541129293829) (lf 900803493189976088) (lf 22541129293829) (lf 22541129293829)) (node (lf 11142328842320922066958) (lf 114361557975096) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1504262754050588686) (lf 3359023)) (node (node (lf 9346855575561) (lf 105557411561502) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 140753327489132) (lf 101717107957927) (lf 101717107957927)) (lf 6510321693) (lf 3506547)) (node (node (lf 100065759912082) (lf 918829987267182638) (lf 100065759912082) (lf 100065759912082)) (lf 12953559221) (lf 7047028777) (lf 85768349704220)) (node (node (lf 56628003282983) (lf 127552744914956) (lf 56628003282983) (lf 56628003282983)) (lf 57729796874311) (lf 1693417238545760312) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 684626314640162832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 91268994875406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729796874309) (lf 1711431637323710524)) (node (node (lf 79791760533807327459983364) (lf 7084333434206809341976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318524510351) (lf 135252279214136) (lf 97318524510351) (lf 97318524510351)) (lf 5436448785) (lf 3424565)) (node (node (lf 1225023080250851340) (lf 819750793317302302) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968418983) (lf 7969885260326791331908) (lf 135801968418983) (lf 135801968418983)) (lf 1585320401323098192) (lf 3449251)) (node (node (lf 13745439023113) (lf 7379562419573154644020) (lf 13745439023113) (lf 13745439023113)) (lf 1548445) (lf 128108541542600) (lf 107214061027358))) (node (node (node (lf 1409359877) (lf 900799095143464976) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 127553281785876) (lf 57728185999399) (lf 57728185999399)) (lf 114912455614601) (lf 3449251)) (node (node (lf 1138699) (lf 918817893310365720) (lf 1138699) (lf 1138699)) (node (lf 106114751783057) (lf 127557308317776) (lf 106114751783057) (lf 106114751783057)) (lf 14027423888) (lf 3227973)) (node (node (lf 936845489248239752) (lf 918839882200645662) (lf 936845489248239752) (lf 936845489248239752)) (lf 3825655849) (lf 1925315) (lf 702640711203520528)) (node (node (lf 119307280507017) (lf 918839882871832640) (lf 119307280507017) (lf 119307280507017)) (lf 1441187619047702584) (lf 16040943791) (lf 112155286634531))) (node (node (node (lf 11074183301) (lf 819734303461523472) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 91270471270436) (lf 15772016811) (lf 15772016811)) (lf 8560262138234951729288) (lf 3162391)) (node (node (lf 9731940485) (lf 6641611578635998052380) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864341) (lf 17181868148) (lf 64325255864341) (lf 64325255864341)) (lf 65426915254295) (lf 3408207)) (node (node (lf 99516339626131) (lf 100061329932328) (lf 99516339626131) (lf 99516339626131)) (lf 105565532897460) (lf 15638241477) (lf 878287699444989976)) (node (node (lf 103364630315148) (lf 107761266884616) (lf 103364630315148) (lf 103364630315148)) (lf 1153027620096901296) (lf 2007157) (lf 900818886352863267))) (node (node (node (lf 11208302727) (lf 83565568311320) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965000868) (lf 13288996934) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 129756332400836) (lf 3195173)) (node (node (lf 2080497671) (lf 819740900531290140) (lf 2080497671) (lf 2080497671)) (node (lf 9002857884217955877012) (lf 1044936280431722552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287234073) (lf 3490145)) (node (node (lf 47832447000599) (lf 7379517380278345973806) (lf 47832447000599) (lf 47832447000599)) (lf 1548459) (lf 15638257863) (lf 783712101566103580)) (node (node (lf 1466531) (lf 7674728314962298044424) (lf 1466531) (lf 1466531)) (lf 5839069255) (lf 7986913337) (lf 109957605818435)))) (node (node (node (node (lf 1597573) (lf 7526974222785304559632) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 114358739402766) (lf 127005875364007) (lf 127005875364007)) (lf 57729259970569) (lf 17248936127)) (node (node (lf 79791760605869320014209028) (lf 783709904489005080) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 105015240155279) (lf 118760409858116) (lf 105015240155279) (lf 105015240155279)) (lf 6510223377) (lf 3359035)) (node (node (lf 114908697059469) (lf 95663283355678) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 8560262135479863541828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556769360) (lf 3219847)) (node (node (lf 48929945346057) (lf 900818887963639860) (lf 48929945346057) (lf 48929945346057)) (lf 4362592287) (lf 15906726059) (lf 105564055535646))) (node (node (node (lf 2483134469) (lf 6715398548333900709904) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 9002893894868871446548) (lf 57727112224777) (lf 57727112224777)) (lf 128107132035269) (lf 3178761)) (node (node (lf 9597722763) (lf 810733698323562524) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 127557845188696) (lf 3691421747) (lf 3691421747)) (lf 14564237461) (lf 3162439)) (node (node (lf 12013707411) (lf 112155958018078) (lf 12013707411) (lf 12013707411)) (lf 4362543157) (lf 8929278100447367282850) (lf 89619861667856)) (node (node (lf 119309428007049) (lf 109957605933128) (lf 119309428007049) (lf 119309428007049)) (lf 175926223011896) (lf 7449976913) (lf 819750800632234030))) (node (node (node (lf 1105927) (lf 900799096083251216) (lf 1105927) (lf 1105927)) (node (lf 11476967565) (lf 135250937036836) (lf 11476967565) (lf 11476967565)) (lf 876619) (lf 3375389)) (node (node (lf 10537246853) (lf 7527055294175667142684) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740197) (lf 972874287541846052) (lf 101716973740197) (lf 101716973740197)) (lf 12618104419557713788998) (lf 3408215)) (node (node (lf 10537345173) (lf 105558888153128) (lf 10537345173) (lf 10537345173)) (lf 105565532881048) (lf 15906676901) (lf 783709901133471768)) (node (node (lf 1288046537603203086) (lf 17180983304) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 614467) (lf 958517) (lf 98962489499700))) (node (node (node (lf 13355835527) (lf 864774695634059288) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877964951692) (lf 15839133804) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 129756131000460) (lf 3162407)) (node (node (lf 783705509597364358) (lf 900805693824106524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 30239992635415) (lf 140750777352262) (lf 30239992635415) (lf 30239992635415)) (lf 14564262040) (lf 3195235)) (node (node (lf 47830836371463) (lf 7379562416274619760686) (lf 47830836371463) (lf 47830836371463)) (lf 104466222563498) (lf 16577781959) (lf 819744752848519196)) (node (node (lf 10773348927598900822020) (lf 7674737322161552801800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1035937878814244998) (lf 7852597305) (lf 112161125564492)))) (node (node (node (node (lf 1597575) (lf 783705503086919696) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 130851414065166) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 57730333745161) (lf 3187075)) (node (node (lf 110510650499205) (lf 810731502253277208) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458746023) (lf 135253084520516) (lf 131404458746023) (lf 131404458746023)) (lf 53331750395921) (lf 3408193)) (node (node (lf 97316510998665) (lf 918833285130780702) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515577) (lf 1153049061244076102) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3441021)) (node (node (lf 48932092846101) (lf 7527136373262611120182) (lf 48932092846101) (lf 48932092846101)) (lf 12953575607) (lf 893029) (lf 5771911198))) (node (node (node (lf 4630814725) (lf 6715425569931664982032) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 108861718052886) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 3178765)) (node (node (lf 15944059559947) (lf 918820090991067164) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308936883) (lf 135255500439656) (lf 16308936883) (lf 16308936883)) (lf 14497120404) (lf 3342663)) (node (node (lf 15944596496403) (lf 819750793317302312) (lf 15944596496403) (lf 15944596496403)) (lf 35737953443865) (lf 7852630117) (lf 878307490117713936)) (node (node (lf 7969822186296669536392) (lf 14496235547) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 141300197728441) (lf 202317522370664) (lf 95668451065902))) (node (node (node (lf 4764803079) (lf 79171280355344) (lf 4764803079) (lf 4764803079)) (node (lf 11879620749) (lf 108862791794726) (lf 11879620749) (lf 11879620749)) (lf 59928820162573) (lf 3522845)) (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 140749300858916) (lf 103916265447589) (lf 103916265447589)) (lf 12618104419007622332438) (lf 3391835)) (node (node (lf 99516339626117) (lf 6443155496) (lf 99516339626117) (lf 99516339626117)) (lf 499739) (lf 7047274567) (lf 107212584960024)) (node (node (lf 1335331) (lf 1153012773199069192) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 2023543) (lf 900825483422728227))) (node (node (node (lf 7305658333200028598407) (lf 810731499300388888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 2097328) (lf 61026049777679) (lf 61026049777679)) (lf 7449665551) (lf 3424553)) (node (node (lf 95667176464518) (lf 95660598951966) (lf 95667176464518) (lf 95667176464518)) (node (lf 93696104703966975552176150) (lf 1107999869354557520) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1558296054108602394) (lf 3408241)) (node (node (lf 100615582834823) (lf 7527172397661583638574) (lf 100615582834823) (lf 100615582834823)) (lf 4094074909) (lf 860263) (lf 878307490923020316)) (node (node (lf 1368103) (lf 8560226073697495678984) (lf 1368103) (lf 1368103)) (lf 48933166964805) (lf 1693418338862825528) (lf 13087014998)))) (node (node (node (node (lf 1335443) (lf 918813493921300496) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 1153035863346249742) (lf 31338833174565) (lf 31338833174565)) (lf 128106595147973) (lf 3293443)) (node (node (lf 900799099506311300) (lf 864774697110732824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651726) (lf 127556637229126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6510223377) (lf 3522881)) (node (node (lf 936828446616682632) (lf 918834384642424862) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558569) (lf 1990887) (lf 3383707)) (node (node (lf 10330573028832560971784) (lf 918834385313693750) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1564855) (lf 130307833233612) (lf 13087014942))) (node (node (node (lf 13221568645) (lf 810727104206766096) (lf 13221568645) (lf 13221568645)) (node (lf 1433771) (lf 135249997512726) (lf 1433771) (lf 1433771)) (lf 128107668906121) (lf 3457297)) (node (node (lf 9731940491) (lf 810733698323644444) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 17181802604) (lf 1482805) (lf 1482805)) (lf 48934106587207) (lf 3391821)) (node (node (lf 29139004465157) (lf 98962489376808) (lf 29139004465157) (lf 29139004465157)) (lf 106115288719541) (lf 7852564517) (lf 89619862126608)) (node (node (lf 253979) (lf 90169080578056) (lf 253979) (lf 253979)) (lf 9445602264933595545776) (lf 7852679251) (lf 107214061436974))) (node (node (node (lf 4764917767) (lf 6715317487938654404632) (lf 4764917767) (lf 4764917767)) (node (lf 15906250893) (lf 135251071254566) (lf 15906250893) (lf 15906250893)) (lf 100344827939109294114947084) (lf 3473695)) (node (node (lf 3154255887) (lf 7084369465202851627036) (lf 3154255887) (lf 3154255887)) (node (lf 134702322458773) (lf 1044931881714122790) (lf 134702322458773) (lf 134702322458773)) (lf 53332287348761) (lf 3375457)) (node (node (lf 1237015) (lf 7527082325669036064814) (lf 1237015) (lf 1237015)) (lf 417835) (lf 7986798631) (lf 85766403506204)) (node (node (lf 417827) (lf 1098975075229401096) (lf 417827) (lf 417827)) (lf 13758963909) (lf 16577781943) (lf 107215269396544))) (node (node (node (lf 22541666230281) (lf 83568655400984) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 118759604551736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1504262754050555918) (lf 3408175)) (node (node (lf 44531361898509) (lf 109955994943518) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669491) (lf 1108016362028974190) (lf 135802102669491) (lf 135802102669491)) (lf 761933) (lf 3252619)) (node (node (lf 819738705199775878) (lf 918829987938271278) (lf 819738705199775878) (lf 819738705199775878)) (lf 1581245) (lf 7047028777) (lf 85768349966364)) (node (node (lf 56628540153895) (lf 135249326424076) (lf 56628540153895) (lf 56628540153895)) (lf 44535120453641) (lf 208914994790492) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 1106053) (lf 702640708720492560) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 11812323342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 44535120437257) (lf 17249001711)) (node (node (lf 79791760605864921497911300) (lf 7379481339386699038744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015240155303) (lf 17181376568) (lf 105015240155303) (lf 105015240155303)) (lf 6510223433) (lf 3359031)) (node (node (lf 1225023080250851336) (lf 864786790262095902) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968320663) (lf 8560181070686570725444) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401323098192) (lf 3506553)) (node (node (lf 31337759301653) (lf 7527136372163099492404) (lf 31337759301653) (lf 31337759301653)) (lf 1564735) (lf 15638249672) (lf 98966985670686))) (node (node (node (lf 2483101701) (lf 918813493921382416) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 129752305074196) (lf 57727112241161) (lf 57727112241161)) (lf 128107668906183) (lf 3482023)) (node (node (lf 1006739467) (lf 83569326866456) (lf 1006739467) (lf 1006739467)) (node (lf 12953460881) (lf 130855843250256) (lf 12953460881) (lf 12953460881)) (lf 14027391120) (lf 3260741)) (node (node (lf 1543675923) (lf 105558888153118) (lf 1543675923) (lf 1543675923)) (lf 3825655833) (lf 1925283) (lf 89619861585936)) (node (node (lf 119309428007063) (lf 918839883542921280) (lf 119309428007063) (lf 119309428007063)) (lf 1441187619047702584) (lf 16040911023) (lf 112163272884264))) (node (node (node (lf 13221666949) (lf 7527136352371890192400) (lf 13221666949) (lf 13221666949)) (node (lf 11879669925) (lf 11812503588) (lf 11879669925) (lf 11879669925)) (lf 8560262142083443769480) (lf 3277079)) (node (node (lf 10537279629) (lf 6715398554930970476572) (lf 10537279629) (lf 10537279629)) (node (lf 64324987297813) (lf 17181884534) (lf 64324987297813) (lf 64324987297813)) (lf 65426781003847) (lf 3457359)) (node (node (lf 12147925139) (lf 100062001020968) (lf 12147925139) (lf 12147925139)) (lf 864792845495992472) (lf 15638241445) (lf 83565232767000)) (node (node (lf 12617752724) (lf 108860778528776) (lf 12617752724) (lf 12617752724)) (lf 1597507) (lf 958579) (lf 98966985949236))) (node (node (node (lf 13355786375) (lf 783709901133430808) (lf 13355786375) (lf 13355786375)) (node (lf 1062946280492531852) (lf 13960085584) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 114362968211596) (lf 3260709)) (node (node (lf 3154370575) (lf 7527136358968959959068) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 1098979475960266808) (lf 1499191) (lf 1499191)) (lf 6510288921) (lf 3514795)) (node (node (lf 30238650327059) (lf 7527091332868290822190) (lf 30238650327059) (lf 30238650327059)) (lf 1564851) (lf 15638257831) (lf 878297595318222876)) (node (node (lf 1351717) (lf 7969876220142187741192) (lf 1351717) (lf 1351717)) (lf 98531217821732469624815622) (lf 7986815065) (lf 109964249792584)))) (node (node (node (node (lf 1138823) (lf 702640712478588944) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 118756785979406) (lf 127005338427527) (lf 127005338427527)) (lf 57730333810761) (lf 140753999085758)) (node (node (lf 84122371432583) (lf 7084360455804573614104) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403519221903) (lf 127556503011396) (lf 131403519221903) (lf 131403519221903)) (lf 663569) (lf 3391803)) (node (node (lf 97316511015049) (lf 95663954444318) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076626847213796245654) (lf 1153049061109858372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 106994141370981130044981282) (lf 3375485)) (node (node (lf 48932092846103) (lf 918833285802065972) (lf 48932092846103) (lf 48932092846103)) (lf 4228309039) (lf 130857723322538) (lf 105557613084702))) (node (node (node (lf 4630618117) (lf 7084333429808762830864) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 91269531746326) (lf 57728185999369) (lf 57728185999369)) (lf 114912455598217) (lf 3211529)) (node (node (lf 11476787339) (lf 819740897712521244) (lf 11476787339) (lf 11476787339)) (node (lf 7717937171) (lf 135254426697816) (lf 7717937171) (lf 7717937171)) (lf 16443449493) (lf 3211591)) (node (node (lf 12013723795) (lf 112156629106718) (lf 12013723795) (lf 12013723795)) (lf 31339638497305) (lf 7315726437) (lf 878297594512916496)) (node (node (lf 828746454143238280) (lf 112156629188684) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115691389105) (lf 7449944145) (lf 864786796906020910))) (node (node (node (lf 1006706695) (lf 900799096754339856) (lf 1006706695) (lf 1006706695)) (node (lf 15906201765) (lf 17181212708) (lf 15906201765) (lf 15906201765)) (lf 1679437) (lf 3391773)) (node (node (lf 13758472325) (lf 783712102841171996) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740181) (lf 1044931881579905060) (lf 101716973740181) (lf 101716973740181)) (lf 12617969311018801217558) (lf 3424599)) (node (node (lf 99516071190661) (lf 105559559241768) (lf 99516071190661) (lf 99516071190661)) (lf 516157) (lf 16443547813) (lf 819738698689306648)) (node (node (lf 1288063580369010710) (lf 792723703497785352) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 680003) (lf 7852564533) (lf 107214464090164))) (node (node (node (lf 11208417415) (lf 918817891967811608) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 15973351534) (lf 1433647) (lf 1433647)) (lf 7449747527) (lf 3211559)) (node (node (lf 79174434898054) (lf 918820091662532636) (lf 79174434898054) (lf 79174434898054)) (node (lf 93694038668630720082395158) (lf 1044949474571255888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 761939) (lf 3309923)) (node (node (lf 47832447049751) (lf 7527136368864564609070) (lf 47832447049751) (lf 47832447049751)) (lf 4362575925) (lf 16577781927) (lf 819740898585133084)) (node (node (lf 12148056197) (lf 7969885227341442498568) (lf 12148056197) (lf 12148056197)) (lf 1035937878814244998) (lf 7852466233) (lf 112156629106755)))) (node (node (node (node (lf 1204363) (lf 810727101253795856) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 135249460641806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 99135754527527676485877828) (lf 3195139)) (node (node (lf 110511187435657) (lf 7084369463003828371480) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 17181474884) (lf 131403384938639) (lf 131403384938639)) (lf 5436448785) (lf 3440961)) (node (node (lf 114908697043081) (lf 98961818288158) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558581) (lf 1153051260938453072) (lf 35737953558581) (lf 35737953558581)) (lf 1876163) (lf 3473789)) (node (node (lf 48932092846089) (lf 864791189785149494) (lf 48932092846089) (lf 48932092846089)) (lf 12953575599) (lf 893005) (lf 13086933022))) (node (node (node (lf 9463472261) (lf 7084360451406527102992) (lf 9463472261) (lf 9463472261)) (node (lf 3154468875) (lf 114359276273686) (lf 3154468875) (lf 3154468875)) (lf 128107668971721) (lf 3195149)) (node (node (lf 15944059559941) (lf 85767678574620) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282388627) (lf 17181769832) (lf 12282388627) (lf 12282388627)) (lf 16376332436) (lf 3424585)) (node (node (lf 29139004465171) (lf 864786790262095912) (lf 29139004465171) (lf 29139004465171)) (lf 4362543145) (lf 7315693637) (lf 918823943845543952)) (node (node (lf 972878684850667656) (lf 140753058463771) (lf 972878684850667656) (lf 972878684850667656)) (lf 141300197728433) (lf 202317522370640) (lf 95663954444323))) (node (node (node (lf 1543626759) (lf 702645106767003672) (lf 1543626759) (lf 1543626759)) (node (lf 15906250917) (lf 114360350015526) (lf 15906250917) (lf 15906250917)) (lf 59928551661581) (lf 3359007)) (node (node (lf 17043571204103) (lf 7527082315773431414812) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973625493) (lf 1153049058962374692) (lf 101716973625493) (lf 101716973625493)) (lf 1777753) (lf 3440987)) (node (node (lf 10537312389) (lf 6715425586424339398702) (lf 10537312389) (lf 10537312389)) (lf 516147) (lf 7047274535) (lf 83569326710808)) (node (node (lf 303139) (lf 972874285662797832) (lf 303139) (lf 303139)) (lf 97926681079912863791333380) (lf 7986896983) (lf 918839882200645667))) (node (node (node (lf 1122313) (lf 819738698689347608) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 107764488110136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1504262754050588742) (lf 3457321)) (node (node (lf 95667109314694) (lf 98959536488478) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 1071984266475061352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510321741) (lf 3457393)) (node (node (lf 819738705199775878) (lf 900815588757667886) (lf 819738705199775878) (lf 819738705199775878)) (lf 499765) (lf 860233) (lf 89620667351068)) (node (node (lf 30239724216359) (lf 8560262102494514708488) (lf 30239724216359) (lf 30239724216359)) (lf 57729259987013) (lf 1693418338862694456) (lf 5756068777307456864272)))) (node (node (node (node (lf 1597587) (lf 79170608807952) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 11812372500) (lf 22542605918217) (lf 22542605918217)) (lf 110514274869385) (lf 3326211)) (node (node (lf 900803497552822404) (lf 864774697781821464) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 135253218738246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 114912724066449) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 100061329932318) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558553) (lf 1892547) (lf 98966985793588)) (node (node (lf 84122774184073) (lf 918834385984782390) (lf 84122774184073) (lf 84122774184073)) (lf 1564847) (lf 1957999) (lf 105564055535656))) (node (node (node (lf 10000375941) (lf 7084369458605781860368) (lf 10000375941) (lf 10000375941)) (node (lf 1400971) (lf 17181098006) (lf 1400971) (lf 1400971)) (lf 8560262142083443769540) (lf 3522833)) (node (node (lf 112709673787531) (lf 819740897712603164) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 135255903092846) (lf 64324987412501) (lf 64324987412501)) (lf 65426915254355) (lf 3457357)) (node (node (lf 10182836929063844724740) (lf 864791188308672552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 101717107974297) (lf 6778560549) (lf 79171280199696)) (node (node (lf 1286173) (lf 91268592222216) (lf 1286173) (lf 1286173)) (lf 1153027620231151800) (lf 13651122103080490516530) (lf 819754099167117364))) (node (node (node (lf 4765048839) (lf 7526974227183351070744) (lf 4765048839) (lf 4765048839)) (node (lf 15906349221) (lf 17181229094) (lf 15906349221) (lf 15906349221)) (lf 130306155323589) (lf 3490079)) (node (node (lf 25840603750411) (lf 7379517370382741323804) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 1098975077242667046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401673) (lf 3408225)) (node (node (lf 30238650343447) (lf 810743596210094126) (lf 30238650343447) (lf 30238650343447)) (lf 11584834534455200006170) (lf 6912794663) (lf 107212852936732)) (node (node (lf 1351843) (lf 140749300629512) (lf 1351843) (lf 1351843)) (lf 125907840344261) (lf 135805928259766) (lf 918844288233209928))) (node (node (node (lf 40134926016521) (lf 83569326489624) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 127555697705016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1712209) (lf 3457327)) (node (node (lf 44531361898505) (lf 5771690014) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015777091751) (lf 140753998577782) (lf 105015777091751) (lf 105015777091751)) (lf 6241755165) (lf 3375481)) (node (node (lf 100065759912070) (lf 95663954772014) (lf 100065759912070) (lf 100065759912070)) (lf 12953559197) (lf 128108541542600) (lf 107212853477404)) (node (node (lf 56628003266567) (lf 17181016076) (lf 56628003266567) (lf 56628003266567)) (lf 57730333745223) (lf 208914994790460) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 1138821) (lf 6420169578360718196752) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 101164599672846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 57730333745221) (lf 2105591)) (node (node (lf 79791760605869319544422404) (lf 7527055291976643887128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 108864805060676) (lf 97318524477583) (lf 97318524477583)) (lf 663625) (lf 3424567)) (node (node (lf 79724190736521) (lf 900815587817930782) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1153030369411907652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520556802136) (lf 3539321)) (node (node (lf 48929945346069) (lf 864790090273521716) (lf 48929945346069) (lf 48929945346069)) (lf 4362592311) (lf 15638233288) (lf 98960543219742))) (node (node (node (lf 4630585349) (lf 79171279978512) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 135249863294996) (lf 31338833158153) (lf 31338833158153)) (lf 128106595147913) (lf 3514795)) (node (node (lf 2885787659) (lf 85764591566876) (lf 2885787659) (lf 2885787659)) (node (lf 105564995960976) (lf 135253889826896) (lf 105564995960976) (lf 105564995960976)) (lf 114912656949392) (lf 3293509)) (node (node (lf 5570224147) (lf 105559559241758) (lf 5570224147) (lf 5570224147)) (lf 35737953542185) (lf 1990851) (lf 79169333739536)) (node (node (lf 101715094446217) (lf 105559559422016) (lf 101715094446217) (lf 101715094446217)) (lf 175926223028284) (lf 131407344877742) (lf 13087014952))) (node (node (node (lf 13221798021) (lf 864770299064221712) (lf 13221798021) (lf 13221798021)) (node (lf 11879669901) (lf 101166076067876) (lf 11879669901) (lf 11879669901)) (lf 8560262142083443753096) (lf 3408153)) (node (node (lf 112710479126669) (lf 7084333436405832597532) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 792724804888477732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 47834326425623) (lf 3539279)) (node (node (lf 86321931657349) (lf 900825483422728232) (lf 86321931657349) (lf 86321931657349)) (lf 101717040857240) (lf 16443613413) (lf 83567380250648)) (node (node (lf 12617752716) (lf 127552476479496) (lf 12617752716) (lf 12617752716)) (lf 565315) (lf 7852679221) (lf 98962489376803))) (node (node (node (lf 10134610055) (lf 810731499300306968) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965000844) (lf 14496956504) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1062963875027648652) (lf 3309861)) (node (node (lf 96216999387275) (lf 864776896133988380) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772698647) (lf 140749837828152) (lf 31339772698647) (lf 31339772698647)) (lf 5973286937) (lf 3539297)) (node (node (lf 47830836371475) (lf 819750795464851502) (lf 47830836371475) (lf 47830836371475)) (lf 1564843) (lf 16040911047) (lf 810737553593761820)) (node (node (lf 10773348921001831055364) (lf 8560172030501967134728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 126457260597442) (lf 7986815033) (lf 112163272966220)))) (node (node (node (node (lf 1204359) (lf 702640713149677584) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 127552879132686) (lf 127005875298439) (lf 127005875298439)) (lf 48933703852041) (lf 2105536)) (node (node (lf 110510650499207) (lf 7527082313574408159256) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218744414351) (lf 129755526299716) (lf 96218744414351) (lf 96218744414351)) (lf 5436448841) (lf 3350935)) (node (node (lf 114908697059465) (lf 864790088797028382) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 8560226107782356140102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892581) (lf 3391869)) (node (node (lf 31337759285257) (lf 918833286473154612) (lf 31337759285257) (lf 31337759285257)) (lf 4228309023) (lf 1941613) (lf 112155286593566))) (node (node (node (lf 2483200005) (lf 783705505771405328) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440740) (lf 11812388886) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 128107668906181) (lf 3293449)) (node (node (lf 93468018966667) (lf 864776894657314844) (lf 93468018966667) (lf 93468018966667)) (node (lf 12282405043) (lf 17181638744) (lf 12282405043) (lf 12282405043)) (lf 16443285653) (lf 3260743)) (node (node (lf 97866602414227) (lf 6443155486) (lf 97866602414227) (lf 97866602414227)) (lf 3825639465) (lf 7047258181) (lf 810737552788455440)) (node (node (lf 972861642219094152) (lf 9932333076) (lf 972861642219094152) (lf 972861642219094152)) (lf 141300197744825) (lf 7315726417) (lf 918829986595848227))) (node (node (node (lf 1543577607) (lf 918813494592765968) (lf 1543577607) (lf 1543577607)) (node (lf 15906201741) (lf 11812519974) (lf 15906201741) (lf 15906201741)) (lf 59928820162629) (lf 3473693)) (node (node (lf 13758603405) (lf 783712103512260636) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025331) (lf 1071953479344177188) (lf 134702591025331) (lf 134702591025331)) (lf 12618104419557713788950) (lf 3539287)) (node (node (lf 10268876933) (lf 109957605818408) (lf 10268876933) (lf 10268876933)) (lf 499763) (lf 15369543845) (lf 918841536568459288)) (node (node (lf 1288063580369010702) (lf 1153011673687425032) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1614019) (lf 16443662517) (lf 100062001127478))) (node (node (node (lf 13355901063) (lf 83568655319064) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 16376004724) (lf 25841409253391) (lf 25841409253391)) (lf 5436399631) (lf 3309863)) (node (node (lf 783705509597364358) (lf 918820092333621276) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 1062963873080770640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 761931) (lf 3342691)) (node (node (lf 84023517546404981246148614) (lf 864786791738638382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4362575901) (lf 15503777959) (lf 864780749122306076)) (node (node (lf 15369412773) (lf 8560181037701221892104) (lf 15369412773) (lf 15369412773)) (lf 126457193447558) (lf 7047159865) (lf 112163273048140)))) (node (node (node (node (lf 1335435) (lf 819734300642754576) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 17181032462) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 99135754527527676485861384) (lf 3219847)) (node (node (lf 684626317392527492) (lf 7527091320773662916632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7010555477762724118670) (lf 114362497499206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510223433) (lf 3473729)) (node (node (lf 114910844559497) (lf 98962489376798) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772813353) (lf 1153052362060709992) (lf 31339772813353) (lf 31339772813353)) (lf 1876131) (lf 3506557)) (node (node (lf 10330573028832560988180) (lf 864791190456238134) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1581247) (lf 15906726093) (lf 10939531294))) (node (node (node (lf 10000343173) (lf 7527082309176361648144) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 118757322850326) (lf 7181033515) (lf 7181033515)) (lf 119311039013001) (lf 3244301)) (node (node (lf 42333143965709) (lf 85768349663260) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 134156257230956) (lf 16308953267) (lf 16308953267)) (lf 134154915709076) (lf 3457353)) (node (node (lf 15944596496389) (lf 95663954444328) (lf 15944596496389) (lf 15944596496389)) (lf 4362543129) (lf 7315693605) (lf 79170608848912)) (node (node (lf 972878684850651272) (lf 78074452492296) (lf 972878684850651272) (lf 972878684850651272)) (lf 141300197695665) (lf 202317522337872) (lf 95668451147822))) (node (node (node (lf 2617368583) (lf 6420169582758764707864) (lf 2617368583) (lf 2617368583)) (node (lf 12685025421) (lf 118758396592166) (lf 12685025421) (lf 12685025421)) (lf 100344827939109294114947140) (lf 3408159)) (node (node (lf 25840603766799) (lf 810733700605444124) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 828759099599945766) (lf 134702591025317) (lf 134702591025317)) (lf 53332287348809) (lf 3490139)) (node (node (lf 12147990677) (lf 7084360467899201519662) (lf 12147990677) (lf 12147990677)) (lf 516139) (lf 7449927719) (lf 107212585041944)) (node (node (lf 319523) (lf 1044931879700856840) (lf 319523) (lf 319523)) (lf 11953940559313576148996) (lf 7986667575) (lf 105559559241763))) (node (node (node (lf 13745036271623) (lf 864774695634141208) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 108863999754296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1504246260973486094) (lf 3162411)) (node (node (lf 1187857) (lf 100059182333982) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 140753059053672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 794717) (lf 3482023)) (node (node (lf 83573018345606) (lf 900815589428756526) (lf 83573018345606) (lf 83573018345606)) (lf 499741) (lf 860201) (lf 107212853395484)) (node (node (lf 25841275035655) (lf 1153049057083326472) (lf 25841275035655) (lf 25841275035655)) (lf 40136939708425) (lf 1693418338057388088) (lf 684626310210977808)))) (node (node (node (node (lf 7158066364012550996100) (lf 79171279896592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 101165002326036) (lf 57727112241189) (lf 57727112241189)) (lf 119311039013063) (lf 3350935)) (node (node (lf 900803498022609030) (lf 900803494800850968) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953460911) (lf 17181491270) (lf 12953460911) (lf 12953460911)) (lf 14027423944) (lf 3178821)) (node (node (lf 936845489248256140) (lf 100062001020958) (lf 936845489248256140) (lf 936845489248256140)) (lf 4362543159) (lf 1892515) (lf 112163272884259)) (node (node (lf 101715094462613) (lf 100062001283126) (lf 101715094462613) (lf 101715094462613)) (lf 1581121) (lf 7449927727) (lf 109962102112296))) (node (node (node (lf 11074117765) (lf 7527091316375616405520) (lf 11074117765) (lf 11074117765)) (node (lf 1925291) (lf 828759098526203926) (lf 1925291) (lf 1925291)) (lf 7969930299079227113608) (lf 3178773)) (node (node (lf 10537246859) (lf 918820090991149084) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 17181818990) (lf 31339638464533) (lf 31339638464533)) (lf 65426915254343) (lf 3490125)) (node (node (lf 99516071190675) (lf 900819985864507432) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719513) (lf 15906709733) (lf 107212048171024)) (node (node (lf 10478164998020038606868) (lf 11812274184) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1153027620231151792) (lf 16443662515) (lf 864790088797028387))) (node (node (node (lf 9597689991) (lf 702645110525100056) (lf 9597689991) (lf 9597689991)) (node (lf 15906152589) (lf 12349472824) (lf 15906152589) (lf 15906152589)) (lf 114912724033677) (lf 3522847)) (node (node (lf 2080497675) (lf 7527091322972686172188) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424759972) (lf 140749300875302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5973401625) (lf 3440993)) (node (node (lf 47830836387863) (lf 810743596881182766) (lf 47830836387863) (lf 47830836387863)) (lf 1564861) (lf 16040927463) (lf 89620666974236)) (node (node (lf 1368227) (lf 8560117987306438590472) (lf 1368227) (lf 1368227)) (lf 13490495621) (lf 7986913385) (lf 109964249710664))) (node (node (node (lf 40134926082057) (lf 6641611576436974796824) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943849737030778894) (lf 129754720993336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6510223437) (lf 3506479)) (node (node (lf 44531361882121) (lf 6442778654) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 1153049060304551992) (lf 101717107859607) (lf 101717107859607)) (lf 761885) (lf 3408249)) (node (node (lf 100065692762246) (lf 7527091336166825705524) (lf 100065692762246) (lf 100065692762246)) (lf 1548469) (lf 15638249700) (lf 4496621598)) (node (node (lf 88858040197222780681601030) (lf 82472901722126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 48933166964745) (lf 208914994659388) (lf 7526956208386795044880))))))
set_option maxRecDepth 524288 in
private def p20771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31362b1857c87d7158c1e8806507d5312e00a80f4989306a4623c037013931161f8857c98870fc42c2468b8e361a2c1ae4c41848e046a61fc3b7054d30f621d858498770b9c60d4c39835200dc04c4c3787a2158c21383ea986b067404e4c3386f60982618c5110b4d05f6219817c8c8700c409283d702de1a7c384864288c30f3c020846087db158c1e8842507d930be1438bbe982b09b407746b1982a1ac2230c46107c11bae38586eb0a1930b62b1841b02f910be2178584985702ac08480ee811714fc2bf4089873a0daa000c0890002022a614c3c7004e0f5a613c5890b4d30962b0857e984714fc60e4be78c26195a350cbe70d4130860138c12983f150460ec5650afd306e0eb855d04092f0e2b28bc29833077c10b42578356027a123c257048e0daa60bcb930d59305636c866e98270f1c29c83d6975b01c45d645598ab213241f2462f810e0d9636c862e861f068c030809c861b0c341b2830e973707545cd4c11872e2dda607c009000a05d25f6c00502ed1bc60eb822104062fb404343e787a20f9a322c6f10c89303603583ea972301c45c84c0b885605f62a1857c82f305f40078178981330246058a49044e29f2605c22b045a291a604c9c7138208a44dd4c0787162832602c339066a2232601c12902b1300617d836a97ff0e641834af1825205da0f3c1d50056079a577c0ab01d52bb65778af10b522bb25edc35d17b61c32334c3950cd12c562ca8b148d0f1c0c3434bfd815603425fdc0ab01d92fe60f0823d003d2fde1ca83b897eb00442954bf3879201741f24bf1855e0daa5f7c1df0ad214aa5f6c66b0c552fae2b4806304292fa602f80ac8cc702143318be78e1618b2355c6ab0e1218aa5f2c23b052d2f8e2af857e97c315dc53e4bdf86ee2cd25eec0030cc21c243084bdb8e361a2a5ecc57514d12f5e1c483a497ab0dbc1d247018e2617d4311c6230e011c3e27b85fa8c43188438785fa87ab0f1c1ea4bd38e121aaa5e8ca4514d2087c5274bcf83aa079a5e6c06101312f2e40087fd02da1fda5e4c3750bf92f1e2af857c978b0f1c297840307a92e762d3823b06d52e6e15f8531005e07a2056c23b015a03aa506ca0d0a0d29e61ed846494c706ec1c7815d039929560dd839101ca073a529c389168128b62848a0d874e282637186e50d3119a611d829f0535185e27d859516690f0e26783c1971619621afc1dd0072153416b81f081430f0c1af83c0813f0284002809e8c2b18b400186170c29192614f8b78860b1c0c32442198a8a1602079c04f00a2014c026804b01e628245198a6314a60a1c0ef8bbf153608642b68a9d0bce29dc17f821084332efc54d81df1786086453b83050bce2a721f4c53103cd03ce07b804f00a2013402583e913fe28b4517828701e50fa607f8051009a012c1f48a6514162954143856f177e2e6c5e18aa3060a29e42f38aa687d303dc028804d00962e741f4856f0cd22f0c5e280f3177e28345074bc58ade2f0c3348287178a283650685ef140d2f0e0ef8bc28cd30f443344b9d87a22e745274bc5850e2edc5074bc385fe085a5e0c39b0c192efe0ef856504292ef6056828f01d5295e2a0857e8ad70adc1b543ef855e0c221f4c04b07d20fbc52b43e987a20fa21f7c04b176e29641e883ef0ad6179452d4bbb88362e32353c6d90d4d2ee6385866287d3107c1f44bb788422e362b18bb28cd3107c1f6461f8c3e19a2140c28505020daa32acb8d0ca92ed61e883e897670f441f54bad87a22eb2314c65f0a1218a43734ba5974a19525d8c6250cb52ebe5cb870c975b15bc1f54bab83be0862096c12d02e92ea60948174974f0e0c1d546c18d822e9638d86da829f05040a7801e97470f441f74ba1971e14225cfc3d1173b15bc1f74b9b83be15bc10c46fb86fa0efa31bc6fb0c6d2e6629785350b712e5e38d86c0972b04f435286418de219025c9c70b0d412e462b782168d931c6c36446c58c261b72312c6250d892e3e59886dc971b1c6c3864b8b8c461b325c4c37d038d2e1e35386d90ccd2e161bd8b729707172c1ba85fe8b0f08ec14c45858b0a143c2c34b818c4e1c5a5bfc0b10b1e2dca5bec07b137d1bd631286f496f72cc45b44b7986f60ee25b4c37316d12dde1a08b2696eb07840f1836a96e708ec1334b718aee16da5b7c21f14952db61958b6b86de0ea434986210e1e2da627f85cb0bfd2d7e27f8b5e8cef189431d81028c9b1a4c309c7110c9908e6309867704712d9e1658b5296cb2ccc2dc4b638bfe04c42e184b496c3055c0e24b5f874a2d765a6860096b703645974b598716172c5abc3a5169a17fa5aac2af16a708ec1bf836a96a306e427f81be969f17f45a6cb310d252d2e1538266969307d45274b4785560bc25a2c4ff0bfd2d0e2a0857c96830dc41d34b3f8cc219ae384866a967b039459dc5a114252ce606c8371165d03c6078800d01e51a6e314869a8d0318a434046e98c261ba4286467d8dee19f233cc71b0cf12cde094801e966b16d43008b338de62cc6388870e965f06ec1c583a7039e2cb63488b2b8e36195232ec6e50cb92ca60588266964f0de41dc4b2586fe098a591c0cf0ca30e0c0e346278c4e194231cc1030c9a1c4431c4b21891214221d5c14b03890ea61d5834d07512c7e0dc84f906de06fa58ec1bb0716073258dc5a10b6d2c6618e83870751) (ReplayFast.packedGroup 6 0x13dc5c14d5380d208426a8c7150aee353e37a85b899e305240e1427b84f633c423c4d138262344a6a6c4fb0c01352e0728d2a8cbb197413d467f80da084232ec65d0cfd35261be81c49a8f0aac18c82c69a8b172c5e44d43818e2e2222dc44908b52ffe1048bfe9a8316543004c79872631e269fc6bf0e0933b61c18cec9a73030c69c4d3d84760a841ce829a9a770c9c1d14d398176007a69bc2af05c134d63868b2b03a11a3634687169a671654224860108af1a3c22b4d318892115a697c5770bed34b60ad81ae85930dd41644d2b871e05b42eb81d105e234a634386589a4f15a41094d2589f617fa56dc21d15b5348e10480e9052d051e06281c304ce09840a38d1c9a4303940e84d1f84c234762a581f085930b2434187130bfd346e2bb85b89a330ddc27f858f0c01345e0a482e09a2b1bd42db4cf786f60a7c67b4d138b860b82688c1f505dd343e22484789a1b05441704d0b8aee17ca684c069003d33961b582b90a263392683c05f01e9341638b86bf0a05340e26c850a9a03163c1334cff827206fa67ecb31170533ee1b4826299f30e5c1de4cf7872a0efa67ac16305e133ce2b2821299e31a04363468f8d1e1c5a677c7150d7a116a676c0c5038d33ae1308ce9847e166a673c5470ba23396290859a964f0e4c19d8b2699c701bc5da4ce18c76196a1f2c05107fe157404386ab07c92bc60ce8af0966f019c59b4cdf8aba080a095c12b0571312e0338c4b02fd3376012862d17720fa2000c08701e6000266dc06b16a933662af8218989f009c0ca8c4f18250f5e0118c550d420f5a14ac0690529335e011840918b1117e214845e998f010c6634cd58a7a31fa669c00503e1324e2a780471925334610a82911831333e36584ca999b009c0434c578042013462b42db80860b6c6524ccb85ae07c2332c66503d133261438c2a8083150c21580408daf011c64a404180821b5a65bc543196d331e2a28cc585aa07c2660c2c11981330e29e83d4981b158c6064cc18a7607a2378c53d0de132fe2a2857e997b0abc18546658cca04f265dc557040524fe18682e7127d32e621a8584981b10846064c5d8ac610942c140ef822203ba140c25118ba143c0f882cb048a0a041b582fd042132de20d83e0996b15bc10a4cb3848a0daa145c251048a0b2c1b5828b075a0a9a658c545183932be3558082995b18445e6c6330171068e0d18bcc995700e404d4ca980620afc0f44ca780b20b9c1024ca58a9a07c2651c37f16e5119e0648466994305c45fc4c9f80c2068404e4c9d8072018c64a4c9b806614f462c82bf19331aa430f81e8992f14f45e78b8718b132562b285451927306410a829103e132462a781f0991f0dec1dc836704cd323621c8580991701840d08096991300ec04d4c8780c6025a642c065084e026a641c065186d128622684a08ccb190433244a7807610cc04d445f88be129a640c28d185531fe0198c5898fb1554112820298f718b45dc8bce982b01441128c548e3719ac3718c1b002a1c6a371c55d00ba19ac60a8202852b0a5437146d580b61b5263cc33f077131de28386190db931d615782dc98e715b410a4243848614aa638c5190b35309e2af8c2698df14fc5f14bc5889e2f12636c39b06d531a614883489877184c58f4c1789ca1364400471b85ca05ea0a2c145025d1bb601686ec8e23018c04e470b8a862f1a384c06301351c0e60b83e48df3018c37246f780ca2ed2378c45107a91bbe29f857c8ddb11445e246e585121b8e2b48214800719040014643830e190a36cc0510de11b5e1e78c6c8da7017c63445598792156234ec05d18750fa60ea83e8837f06e40df41cf8376073a0f5c1d503d507a60ea81e8838306e40e043d9878e0f620e8c1bb03a107360dd81cc839706ec0e5420783ae081a0ffc1d703fd0f961e483e48407075c101420183ae0802344c69d0d11197e34e865e8ca71a74329463d8d3a18f2346c6e50d191afe37286e28d1f1b9435f461d8d1e1872318c68f0c61186e36c861a8d7b1bdc35e46b78dee1ada33ac6f70ce918ee37b863a8d6b1c0c35a46838e061a0a339c7030ce51866388861886bb1c441ae46bb8e221aea279c71b09e51a1638d86848c6b1c2c31a46118e1218422dec6f90b791436377850c8da31bb428644f38da213ca346c6d709e5186636984f286bb1a341ae40038c32000a308c6110005186e30d80028c3b187400143e78ace0f9a60dc05d183530361e88c0c83cf14dc0f34b9b84522e6a324c3950c912ef60348bbc842b077c10a421383be084a0f8c1dd03e108460ef82108573078c15c4b4586ee2d121f0c3cf07c12f0e0368bc2985f01a46174c6d88be0f82135c01f0a3a0852132c26506c609aa635c41d176531a6086809687af101c1eb4c67821a095a5f5c06516ab159c5d944618a921182149cb53054d0a461cc8b54842f018c0ef8beb0ad20a4414982168ce31a3c3384217842e319617c836a98c700ec218830e98c3001c0774c5f83be0c042b6821298bb077c10b821505f20a021ebc3c70a5e0f5a62dc64d07411b561e486d498b30f1c1eb420583ae081217fc2ff0691315e07c80849723077c5c84c558046064404346d589820f92366c4f30d9a1c0c36a4b9185fe2e42629c06b174531462c4859a989f1a84043416f824a061c0b74c47834e311a1f6c06f07d9)) (q (ReplayFast.packedGroup 6 0xdac16e81ed17f119de33b865a85ef386445b429389f607240e780cf125901e614e82931b6a249c03c829112e2035c1c881cf0cae0abc1bf8e0909fa23a203cc927132e0e3c03c859d129a036424681cf0cb61bd45b840799c3a0e741f880790c1e183203cc18100f107ee1588b5280f3249c06c8997071e073c32c8687091a174c1ce826d129a366c03c8b53134e0aa40b682f705e207ec36c4e1d932e249c70d89709c2713fc1bb8e13037d0d6e13a835b05ed386e06b838f0b42295432d867d04fa07d44a64e1981ae0e440e74e178d121c6270aca071aa62942709cb81168938460788d59140d383e2e18de89c1b091416f4e0b8b8617fa704c37f07360abc0a4836b05ba092c0e14e0780da08520a1c14302a6007a6f2c91f1bca073a702c337063e2262701c335063e2512700c64d074d37fe59683a69bfb0e2c19b8d791b2d37ee34983a89bf32cb40e74df7866a0cdc43e429d853a37326fac389071624326e8c58904c537363078dae9863143c6184b5b891a04122eec8a502da21c21b1c36906c60b7a2c6c899133e057c48f429d9b6a0a4c14e43dd8dea1a5a14ec3dd1b9a183c11d839d06e218341488b5b1bc616342c785970b3237b42b6829d074e034c348869716561bd40e78dd111fd16365ad839d0c1a08ec2c685dd1bda158455d8abf0b522ad26f9c4fb09fe23ba2eec50f0a260e7430682910bb92d6e1b88b5b0f3537c6158801e87bb183c1ee4def81b223fa5c3cd150d2d0f766e6823b06fe37bc2cc81ef04c60a241ee844d07e22a1452e8a4d152a086c5c34def8b4616941ce82911bda1f446f787a69b9b183c6e64def86362a126f6c37f16a62dd4159852a85270a4c6da4deb87b612c232eca5507221972175c27505d607426f4c1511b9d36f62ed8dbc9bcf0a646f0829a9403280c500821f141d090e5ba824306d5379606c891e9bc70e2c1c3891e9bc301a460c4ddf8c9a0ea26eeca05129a25c44cb8d531691376e1b582cb04c135be6b782e29bb303c46ac8a169baf24dc52a88fe9b7f0dac5ba823f0a55356606d80d912192c564a880b711812b7e6bc8a628c9f0dfc1658cb285270a4c327860f162a37342cc8971129a0a9c2bb8af718de15fc612856517822b7c0fa8996962b0c4c1ce829116a6265c15489271ab2269a327c2930c1e36bc1bf839d04762d4c165848d04d202c458a8dbf11d2364c327863b0206375606c8926962b2c544d24dd3937e293c166c06304210a4e149860f0b1e0dc418983a90d261a5c59886f50bfa18042e184fb0b1e36bc1ce829116a60d241668dcf12a237462468d1a96cf08ec1bf8b6704c109de1ad82768527183c1494dc981b2073a149cdaf18d20e7411d8dc91b9a0a4c16782cd1b9f0f6c27484b69b9b128c6e5c48d155137261bf82631b8f0b2c1b54dc582ae07226e1c2d504c937062d2852a9b7f08ec1bf80cf16a60b2c1344dbd8bb214aa6ddc3db09d212c26dcc33512752c562518b148907120c22d4db78d360e926dac98906e22d6c48b4db38262170c25b4d5b89d2356a6d8c383019e099a6d7c2a714e536b60ae81d08b1b168c2c64dab8d360e9a5b0c38116c136a60b681cc96cb165424a8b651a99369e1bf8157019e07226a6c5951a99369605881c69b230ccc1d44d6f86d209a217ac3f505e935b60178d908d631574358453b80a235ba015c02b1ad90f5e20383d683d314ec0f44d6388fe358a68bc3811a2d33fe1b98cfe800300840004c1588263052378c02b0de1325e0198c968473076411c4d9386ee364a664c0691991330e0198cc299bf017466f4da388123082578c06115e10eae1be83aa9a2713d4248850882ab05540e444fd86ee13fc3098b31037e344c5a240b789fa02da6d0c0c519e1367e27c85069b3b0cdc1d443c3878607326cdc1cf19c204126ccc3810755000e05280290005365e0af81cc9b2b0a941df4d0985320a6c0558d0899f70dfc67d82de9b2713fc0e04d878b960b1a381c495020502de05b81c085eb009c29782f506ab361c04342f58aa6009c29784df0e063162179c2f506aa0bca6c8c2c5027931f60288c7c99532e4c66a43eb88660faa0bdc061025206740bd46b18daa1ac465341e9858a07a264cc06701e92e1e29e8b86982714f40198c12970f00cc5c34c1398260b1464c4bcf806614f45e74c458aca31125fac01317e92e1e1ea8b87179d1176215845c988b14fc622462f9952063c3178666995314f46544d8f883211726c6cba10c01362e0ce8096989b14fc6264d898866161262ac6a118a9332e2a68cca9b0f18b45c98c588ccb14ec1628664967f2cfc5e746638cc62f3a6c2c28d01e1360e10e80849b03001407a4d7f80d203d26bec4ff06ee18026bdca551af32cb41d24cb580e232d26bbc4ff0c01000e001813c87cb062c26083e49aeb10e42c24d73967e080a657c00b0a552fbe2c48bee88bb152422e4559995e15626b8c1ed04c1117622e83e09adf08840ca80869adb35b40f34b55883e2d526b6c66706ca0002135c1df04d535ae1c583a49ad3057c0e54c938ade01c46494d6789f233fa6b2c3cf08c5358e27a845a9ac3111c21f85631745357e06c848b039e35765d2850a8c7b18f43734b0f839e2c265d2850693e72c244f983f7161d33c61c08cf08d1b1a343004d5b829612ca6acc0d91a55355e2b682129aab) (q (ReplayFast.packedGroup 6 0x26ea4e9c5d719e9196632c8305032d1fae3f587ef003d05d6033817493a32d341d349cf969a2d124e6c44f198526e619c81988cbb168432e46158c2a021a174c65305d126de19b87568207036c081420d841a2b3456d89d6841b0834112822b158d25a6702812d12991c0e2518a648db305cc5ff467b9bee253419c889c85270dfc1658292841b273410f89d0825b0c8c19c889881a3035c0fa83231c2901e60fa8e1480b301e41ce8058816f0ddc05b405980b201e41cb8971124e0e6c70d40ad86ee2d4203cc0d1015a016403c8291132d01e60688059124e253415d838f1b92196c31d807901b22d6a03cc0f700fa01ec4d080791139034609680ad04760a7c0688e25033b03dc2518db481a304b40ce80ad053e03dc0688569041a19a45fd8b6681a302b414f80f7025a0cec0ce823b1832379c00980d11451180e1fa89ea833b04b419d8341015a0a7c056823b052e161c1bf80f70b4616940ce801300ce180c6f681ef17a2022c131460381ee23fc4a2887d0c060574591848d094628d2068c005001a0dfc0f7826304c21664068460391fe2514460838f06ee37246518656833b08ec1bf80ed17f6006413081ef145104b632480ad80b204b40ce80ad0c0607cc1a0833b059a08446a9806d1372374c5028e2101ae01ec438460392e2253449380d706fe03dc6ee8a05055e0cf41b5889d17d22df2056c12d14e602b430742f786ee13fc17b42e98e32180a149c24d06d502b60ce812d015a0cec1a0829312d219ec02f8a051c42035c5a4891e852701840338702815b0dfc19d834101ee26dc174829304c2099405686d912d325a44458e2312191b661848a0518de2f44710429381ee2bbc14986d9137324dc4b4888b121a01ec0ae89b885d30d0419d89b701ee07b404b82e90cf719ec43e89451c4623fa4dbc0f7181e05d404b801501d61c0e17486d98cf63884502467b96922df444c435b812e0a4c01b81c28613293c502827314d90ba649b8b7d11150a4e01a809684eb07d41918ad684e30da4130419d80b204b40ce837f077225c43ed80f7129a297c13882af06d609d4185856d042a01a450280d7124d09d652f8271055e01b410a856514d208a41168a45137e07b46508dae84e307cc1098dd30aca08b4534419d86fe0ee44b8837f07721f6c07b894d1692297c527899704420abc18389bf00c236bc0b886d8825b04b40ce8e2f18be0cec1db8d270c1909264e789d2833b067409680f7054e0edc52e864f035b293410f821d156a272c2c284391b9506760968059129a0edc6b9412d825a06b412482af06fe03dc0ce830b0ada0854031827105be307c6044271855e0dfc659419d855e0dfc0368bbf06d609140ce8c8718110676157837f033a32cc604419d86fe067465982dc84930abc07b89371c4223fc1c881f306fe0dac1198249177a09d4508867b0b2a13f44a88b23118106b609681f31aae354c108806d035a084c2b282cd052635644db822d141d06b671089451c2a27fc1748a14825b38bc1bf812d077a0abc3038308825b09c40d680f7025a25a448f889901ae01ec19c8a071382017c6308096825b03dc191835b14a207d4445807b02ba27045188061025a36ba343c57f17c6158430641ad84e21a1c501815b123e25a406b8151035a01d43818e189407247c4b480d701ee280c48f89690722035c0e8870304420a4a381c65b0c762d6a343c32305250d6e704890c84e30dfc07b8e21128a23fc138887d02ba0c945188a0700ce04b4716427191fe2514710893704e229441ad816d12a50d6e1c681d10cae196c32c8b310c7619f4343870306b623042f18b4484e323fc0dd8945126e0e347108dd706fe195c32d8613166218ec37a870311820ddc58a84fd168a2d4415485c302620d746e78271129e12642ba85b68e072c8c678895101621c0a718ce31044e08845214e31937a086c4dd4e279c4e088c11089c69c4f296411689bc9c1307d47134b1586ee06f458a8b811c1138be07b82a6940703c45014daf86fe01846d78096990f0dfc6438daf83da36ba0a9c37f03da054c16e4e1b9c36265a5a5c37716951b661bf836b0db205345fc4e2d940e0dac03380ac99f707bc67d4e2b85360a5c2b48e2980c63062713c32314a101661cf805894530e745144e2586fe071406782d504c1273e4e7821f13ed388e0ae8a2e9b5f00dc16e40599b5e0a4402c4e118c1e29ca02cc059069236bc14880591c0a37963078a849b5f183c07b8dae9bb30dc42ff4d7381ee3762514c5a50b4637b2177c48d1b92036433b42cf8aea17e214ec57714d10a4e07b8e1080b303dc14982bb053a183c539837f054e08ec136831307521a443428b2b0b0a0cf40a8839d06d6193c15482cf1bc637945148ab5149a2b0c2ef802f0a620bbc17881eb0aaa087c02c8d729c4324dc06b88fe9c3f1a445958dc88b7315d42dc4e1d866a0ea2705c1e31be138266a689509b6b123453242f78c022e046c9429385260a4417b4ca39662184c27f8d930c0202c42c78ca285ef183c17b4b4b9662184c1bf84ff09fa364c300836901622d2a6cdc23f06d50bae0dd8b2b0cf20bac3454d1780be026a17bce0315090a4e6cd8d59055e37d41bf8371074e1a443498b2b166213f417b81491a2e0a4c70542f785ee233a5a5c58f1695366e07b860f054e380c57346d986fe) (ReplayFast.packedGroup 6 0x2f160138bc4985314bc2058c288043008407f80849c6311541ea4ccd88163332655c063195538be248859519f538b61be81c29c430b440954a43937608ac1128a4284df0e2c1b682ab074209bc3484e098936035c6c14df3871628b26c1c4f71399316606c848b1421294618f8a50969b009c29a8c5885af0b5c5a646b184361ac261ac061006e30d2366c0251b05134e36684d297e715745f94df19c022c7a6f7c0630429375606482a504c9371e272850a9b8b05741c78acc9b7f01fc20b4d9589fe140c5c78b4497cf02b45f381cc9b1b15dc19185f89a1b0abc19e8d0c9b0b1bd4370460d873a1832694c36d1a5135de26c85068cbb039432e4d7386e606fa6b3c069177d334e10982110a1e334a17ac05305e9344627b8df283d300bc0f44d0986e6359a63dc02f18f533761128cdc8e37019c38d49eb93d63422346c3710d19051e1c181468c870f1c3214cfb89ee36325eac36f17a933d636e8d9e98b7150467d404983da01225eacc5b0381196606b865897670e2c6cb4b2989fa364c1b48b28965f0e2c5ea45cf8b9e204a4fac06f176527b6597850893cb2b644f289ed13e932be2858ca394120ea213fc1f504fd2c0e0ee8b02888b13a42224bf786f22fda636c3811b892c464df8a69044a293a2e0c2b30b812c2e27e86dc95b32b6458583f716212c0e0f0826293db0fd44f64ad98802102c5814acb89c2232216fc5410a8a0b7a4eacacb15b208744ea41438702382c17082df03ba050a600c3711ad52fd60ad8acc978318a40e542b187360c1a0a2c2b102892c2658481ca8b9f20ac5f4882e8b83173c2e040eb800e00140754b8786fe36fa317c62f066a0c7c47b4049829a01225b3c06519552cbe5d281cc95df28145778a64959b2c240e64ac3871637e2169c2d31b8d2a561578c6c94372dd46f8836a93a30dc44e88dd8838f031c0e34a11871627362848ba5039d19661c88b0e8c5f23e419189188bbf0e3468845dd87162c3a2edc4e50bed09be1c881bb04dd133e1cb84ce8b1b0e446cb44cf86f6365218bc4cf17050c0e13380431a390bee1bb86131662364c6bb80b11c110a0e26f815f0cb2365a137cb2b0d0a1a2c0e8826f05d905f602c817d073a35ca0bec3030b1a05f418b8e2082fb05f4141819d96460672141c3030b1a176c0be8383060603dc153823b06d62a1417d828316462f0424684a30b3a286c6ea8577170e0ea22edc32f066a26222c6c3030b190c360b98209061916fe19a8ae68b1b253447f893b1bde0db459743bf86d60be414b430382fa0df41cb8303077d0a0e6c2828318022f022adc14b0391081e103858c8a9b009c317422999ea16fc29541758bb605d2103ca110bb905f60be8a72835b001c00280ec82fb03dc181822916ce0a9c02c834305ca0e7411d826d062606b43068ac50b3a1694144828d0b46297450b855b1baa015c10383a90cda1a5c5c986f502fa2934128825306d627f42a680fb1586177c2db417d843a087c4e58ab50b6e16cc0be8499139a2a520d6c30105f629741b582510359176e00a800f01d50c0e14f8d7284532d9c114825104a6091467c80f7054e0e740ee805906d62a1418b8ca3056a0c0c30685a505120a34566830d015e00e40b9801f0a2a07c2181c5db06062b3452e8039044607c42a28ab484532d9c07b8e2d054e2a1452682270452086c4e58ab514ba1614611828908722aec55f85ab155116fe5fa801901d515360ee85bf199615346574e2d86f633e24ebcb7b13ad0bc61c782f084ef07d419182771a21389e0dc81bb116d38961c181c49b5305746d44e238b0a2ad2710c343150905561c180cb02a9377e1b8860096d72cc46a64b6796ce253402c893b06562dac4604d578652377c67f4c8786e6355a5a8cc8716a1317e2358c5f08d1386e13085890a96166a6c3c1e51b0d38562ba8aa299eb005c00880ea8ae7167c2b985b698bf0f6c2524b6799ea0a7c1bd88c111fe317c67a88c109fe016449d829f072e2d9a67accf5118138262c782649c0b16fc2e840b786ee02da6fbcb7f0d2536be6fb8daf131137de1958319132d37b62528aa89a0308cc6804de186ea35326eec32918b633fa6dbcca11b6d2d9e5bc833f16ce21f26ebc2b50615372e27f8b669b8303646b44db58b4211e26d7c31f130136a61c78d598d0a2cac17681d103e6034c14b4d5796f61a4c694c32b074932861bb8ca099eb016449d8b690e1a2cac6eb4cf18a9609f2670c23b16e6098c01fc03f06af15140f8427d807207c213cc27d06ae09e2659c5410afe146c2e84ca58a8a09925b3cb6716d1328e1978339112532863098b3116a20b0c5a24c918aca3782643c2c51689317e4a28c0996fe275e32b89d696ff0ddc27f861316622dfa5ffc03702b102de05b8b811a992fa61c78da896ff364c5bf8600977b011c64842f182da0bc469481cc96fb08cc3454317862e26041938996862f0c5c18d898896cf1c5c3138cfe96b70024007809685d313fc1bb82e91b252d3601f8ca4962b0f3c2584aef81fa26fa56dc5a31b812b5e14d829900d22fea566ce31197e389a563c0d90395133e27684ce94a30e1c1d04a1182c605744974a0399c207424ffc3db09651a26344870693d707840ef82988cef0364246867713ad26f64de806d052d275e1c78dc8937b0a6c14b8569183126ee4e389bd043e)))) (q (q (ReplayFast.packedGroup 6 0x2a4291851501321df4063837106ea1f6c3e68e4b1a860314152859b035228946e18c8e818f02643be801d0026002c00c83c5018e350c3f581a91a9a1c5435e84fb01321df45c480b108b7120422d40c78fb60f1404c877d0bfa1f3406387190d360ea46cc89b6818f35343f780c718d917f63ed83c501321df419583a90d262cc406283cf0b9635342fe84650fdd15ee2e58ab6878b392c15d80990efa148c28a85270ba2172c591859b03522ada054c3c50af61e943be800b00261cfc04e83f101511cfe39f87a68f4b04c41e784b90a2a149c5b085d08e7f04c41e7873f057612e43abc5150a4e174239fc73f0eae1df45b087cc8eaf15ec3ab81391c951cfe2bd875707a20f3c6b2873f00fe1f94220849d0a2a148c2cd81a915611cfe6b2857b0eae0ce44ef80990efa2d842bd81311a920d2a2c1c3790ca515ee3d287d10fb61cfc4e3857b09d21f922bdc57b07a20f3c3f3832b0f9a36643dd457b8a3a145404a87e50f4e160c2bd833514f9271e3d284e90356147428a83d1079e1f943d385830af62a3454d87f387ee271a39fc7a50e7e1fcc0d584e90f4e147428a87e50b0601f42bd89c68fe7392c3e887db06560aec28a85270ba2172c54047e7938229d41fb8a7685e30aac18c85d705e11f461d587bb81321df23d2c3cf07e61f946ad87a48e9f0f441e7874e8f4b0fcc054877c8f370dc45ab474f8afe110a38fcb6b0db9194e157833b05c10c1e157833b07260c1a323c5770bb5181e3a1877702be1d72301c0ed0cd1179e14f8b848963166c132446386822fda22bc39517c90fce23184b107fa0fcc1e78457151912c61f983d1079e2a1a1f9c46307e6101c1e884571535118e1e88a9907e2147428a8583079e2aac1fa8a8a88ab2b641ff841308122c121c2c3f307fa279a0d4c5950fdd068e20389ee822b0e3c4f6409981520fc41e883cf08c6115c04c8a87151a10041fe89c31516045428586dd16622d140d181ab0bd629d20d1c0130016027208ac099079e0f4454380a908c6115c546840113862a2408a8e4b022e298208ac099079e0f4454380a908ae2a341fe8a8b0802270c0de82bb0346288409c81150eae06ac53a41a3803a002c0d48158822b0aec28a8527079e0b0c2e88a90813302a4231845707e2004c25883f707e60fd45518aab138e179c53e8099016204546c98c390c26194c51186dd0e32142c5a282c31c95026605484b107ea118c22b83f107e62aac1fb89c70bce29f400e8013001600644fc802d08aa181c61c81a30132288c51c8181024a180c36e850b1c961fac15d83848c0732845ca86028c0f02a4231845709620fd41fb89c71546045c534460396622d1429c83d888ab148c28a844d08aa166c55845e78026002c71c44b18152115c1f883d10026002c54d840b080e271454c84b11c7229da258c0a907a2115c54d8a9f0bce181c54e445787e2147428a857c8777102c30143858a2a149c2e883cf097211ac098858f170202b21aec1d903b60d72174c3911c11058627f84571af902a605482e906ee0074009816109d21d5c3f98dcb0f9a392c722879b02ee195c5f48dfd1b2e29543e887db070a1eec19d837905460eec3038cbc878b15dc3d34161879e12cc7238b148153118c27f850902c202a41e784b082c3191c0b086dd0c262cc46c984551af9058623184ff0a1102a623184ff0a12191c23182e909fe06e41e786db0dba1b7c5cb861316620c1431180ad1b2635f40188e3118ca1a7c35184d509d218dc3a787e702c202e405280a90f4a11dc23c84f3067216a426285f682c302b40998d930e3e0f14059861101e605844dc87a494570ddc717464788c6191c5158131015a184c32986dd0e32142c5a284d50b862c52515c3cf14561c5c35f850b09aa12ca515c3cf1c862d12323ca2b08c60ba41e883cf151e34cc21f8c6500ea025432387571c9e1e9a547c4ff0a2a149c1e7873f1c9601645c185d10e2e12dc3138131015928ae23182e90a2a149c5478d330e7e392c02c85cb0ba213a40de801d00160f3c3ab813902b228aa699c37709fe0074009800b0032127469987ea951f118c1e78a8888c739242448a8f08fa118a547c44d1ca21c5c3138d9308a6148c28a83cf0b362a3a728c3771a99392623e8e490912118e23187ee9c9f0ce472681310336137c3f94e4d879e12ca21ec3cf07a210f2725c73f00b21f326d9c3d108fa0f3c21ec43d1acb147428a857e98cb184c5988c6485d31f946b284ff1b661b74284847d05d21f7623f87dc9c93114422782f697032e046be4e478b8604c47094d6589aa35943ee83771c5e1f92722c3cf0c262cc40568b450262390e2e184b89acb118c23e87e5079e142c258c6dd0c262cc46c98d7d016211962c7846a88c70f3c6b284650b1e02c417b42e9879e12c423184650b86163c05882e89b672cc430983cf18cb2d146d980ac8b170bf463245898b12162c14d4e41809a03f420880849c7f013c71f466380a600943314e3f804a062411380868ab3013c2ac4e318a6a38c2519ce3f1466130c54e4e3f898212fc51d4bdd824a2f72385c4330e1538f62bb8575129d38ee36e8b2096bf0ddc5af4e39835602726c5c0611b1538de1368c7c96cf108c08b8b669c6300b4718417b85ca05ea71ac0530046063c0434cc58086331204fc117013d38ce02781891999) (ReplayFast.packedGroup 6 0x28f239acb230e691d065b78a5a8e3b0dbc1c587e5074e03ec6fc45b394aa1e5a081c48b02050b1637a85770b650a6e29285170f29074e1bb84f71be20b144e8400380061f02065c4d71b3d000e06587410005032e18887c90ed613e43c2838b00060c4c2f68bf50195000e3e483110ed61e141c584f90e3a0dbc0e98a8f17aa37c4603829b024a139402a80028ed713e455587170d7e35dc3e2475986de273a3a0c32b063e1ef2188c77506221d041b88dfd0eb10c46188876b06e21dd4528869116562fa43ac476789ee1a561b8832b16b10c463ac8aaf067a1d9c2e5875f06260e2c1b881df03c62a3c6b5815b0d2a0e6c31183110ba6342a561c4f715562ade5c78d76956313645664aaf86e2032c0ad838b151e0cd43af4aab89ee37624e7c9cf07492a9626f85d70be92a8e27280988f0b172c3c24a59885a10dc25b49db95a22b7410e89da9493147c28b81df03ba15fc5e84a438b961cba4e5c011003605da4ddca431376296410e8a488583147c28b81df03ba293452e821f043a2ad464689ca857f293454282bf0581291e3098b3119422d4452343cf8a4a145c59183830b362c0a160c2c11c250ac627b8d7685372b0c1d440cb83be078c15840bf873208ec14d838306d60ad415b83cf017e032c00f4a9f8902343a3e8c29b0fa20a5a31ec48919f50416082863d0a112a6602c884c93c30e144f04a9182da0c642eb838f168d2a3e6bc81cc85c30abc19e82e095170f8c23d4a8982be136c5664a77965a295253ac63d0209298626d850694730dc45ae83a6879f08ec1e74a29847608a415083cf852e2dcc1e78260944b2cac58e4a2386da13fc6ee4a218c262cc45b180ac94372cac52a425d804a08740288b3f04090936126825d06d5285e055803d00151d260c187488d4314f43a486a118fd03f65538a1501fa2722504cd83069a33ea4fcc0ad0006364a2b4c5690512162c109400b80162cda0a1c00b028527d60058b8693e3002c70549eb8016286a49cc00b15b521de0058a288487002c1214873801636f23f3c00b13d51f460058bee829f002c0a74783801634e23bbc00b17f114ae005852a803f002c00f4081809e06240404559804e0fdc2ac477399ba181a087c10f1a2d1d760328c6a8eaf010c64a475398aa335a108cc73061608423a4c025009e021a3a1c70d17911cce38b86271a111cb60318c488e53159471446cd8de21a84010460780a21b32301c21f004a0fa2089c11304ad15be2b789f48ba3122c284457d87160dbc27c8e010381153619487ea8a4f126c51645238a4621dc19588728a470cc419b8938879f002c2a58bee829700245f6400b80160f3c3ae40a989f20e2c009c36f1419002e009874f0015004e05480130d321afc04cc4890a15004e26a80130132148c0a58e4c8a4702a426c87768a2b0db469d44b186de2942005c00b079f2d8400985150a4e17441e74013802602a2005c00b0ea5004e04c8013096213943a144b18026135458a801309aa1d5c0ab8e4c8027002c25880130e66126c04c87730c1e1ce4554451d893632ba258c4890a161b9c34d8d9d0fb61d2222bc3371946371a1e8c49b0a150f1661d86dc845308ec150829a81db0db419483a4803b0dc46034019844e1532009c013078a0f4455f8a9f08da2aa42398a17022229ca009c60f0017004c0058018802713dc054400b872e004c15285230a3a1454005801d16ee15fc0f88bd108ae03146a184b0803303b400c875c81db33b400940198afa02a428486db165603b4069801881db0f1433487d080332f0404c8606802708a405483c500260064394848901da19a439687830722360a114c60304511d9603d81048c070f1400c801301da02a424483d11646128c5058aa508e62a5a114c3c500260064301822901521d943f3875d13df13941c88d5e93bf0e4c4ef426b86760fba114c229003b0f1428e801d072a0a7c11d87611bcd007600e8013001600641354229878a27b43b283c513da148c28e85150a4e08a43c183c5167527b61ca829f0b0d09ce52d8abd04e628524f4c0c504c1279e0ae811493c71b746e349df867632f24e3c249043a08ac57049b79706136468247df8b9636523eec37d18f11e56591859a8f071e5439680d90f051e5607280db0e51085e1bd82168ec30cfc32443cf879e052c25c45e593d217944f843c5815212241e2474f87162d022f2c3f513ed0f161e285e5072e148c28e85a7053e182437d45e5878a179467687399646128a2f2c60f1551115e04c8760878b026405483c509aa167427b85030dc21bd45b88760842f115c10b8648887b0a7c22b43f386fa0ee21e2c3c501520fcc30487df09b22aba1e2c3c5087a1274291851d0b4e179414680a90c122abc50b84d90e7203643ca45e58c1229ca21ec43d0afb122405443c581520fcc1e28db30fb90f161e28609155d0f1628e843d093e14543a780a9136e0f1221ec51d0a2a2a8421e857d15462aa42f28605154d26de2518095093d1fbe1b88d4c8e7f13e439f47eb97662cb46b547e781321d0a3f2c4f906de37ca3edc4f706e237ca3e8ca550ecb02643b247cd8802278a3ddc6bd0dc11e9e50483a48ebb02643ae47a58a061df667e86dc8ea702643b9473f8a0a1b1468443bd86760ef22fec39706d50f1627284d90ea506a6240844919dd031e2e58a6e8153)) (q (ReplayFast.packedGroup 6 0x28c553804108ba27ec55c853703ce00ac330825d0cc6060433582e501ee03e466f8a1504da05d2051c025005e011c55984ab155a0f9451d846f142a019c055409b942e27ea023c02f095e2b04023804b8bd22ab2023c4ab005d00ee6718a3a805f026c0178a8301462c54559402f94e2028c559802f0aa610b454e402f94e203bc52d802f1496011c1288c9305022a740348245142a15a4207402f813603bc52d8a71007627240518ab300961b9455e802f085210ba017ca7101de296c04d803b1392012c3728abd01462acc115802f13f61184570404b81462acc1158a27013601c40368a9d147610043a4862d1772106201dc03b086206ac388402f805e012c560402f94e203bc52d809b01462acc017820307e2100407f402f944e07a4333836503aa03bc52d8a71005e27243a48001158a28ec0c083b705fd03be0eb816f1496028c559821f01de00bc4e4809b07f227ec209805101462acc10f8a27013607a433383650c0e008407b8aa7085212921fcc1d702de292c0518ab3043e03bc01789c9013629c4513804b158207a433383650c0e03dc12d8ab90b5e117c553404b8952026a017ca27005e026c538803b086212a463381ab18c6027408987a11582285451d804b13f607a40528bdc81df05bc525809b14e2028c55980ef0407272401d83f881df0fc40518ab3043e07cc04d8a7100a210042088a9d154e0ff4003800516aa10cc330866b040609b4077827288672cdc04d441983d2104e2548ac087fb363c55c80a315660f9c2d48abc87f30fc40d5809d013e019455383f9153905be53880470a9e07c432782551572028c0b78ab283d716bc553416f958a16a43058abc8137028c5598aad07fa2a0c0f580a315662ab404d89c9144e14c4115816f14b631ec60a416f81462acc04d89c9045629c40b78a9d07fa2a0c5138aad0322104c5c88071035e1b9443c8abd083210be2d68aa6885b15542a88a5b157a01c437243fd81462b74559416f955a028c5598ad101462acc5138aad013627240b781eb9496011c665842e82df014c0c88413004614c41158c7b010d026e5568a7101462acc5138433149614c41fe809b153a17bc5418ac5085a0edc35686af0d662ee4322867102de28ec0d082ff0692296c172821f183505be017805b098205bc1728343057607aa216c0a31566154c01d8a710daa28ec64f8c8b085a0434238caa7083b11bc50a440d975a296a04dca71007610743158aa700ca026c3ae810d0ace28542388abc87fb00ec53880a315660fc41fe840d153a2a9c315c065022e026a219c0a315662ab4568835f085f17a456043eb8c122b1207fcbad1539028e538842f014628542a180ff13920fac2198bc70c69106e50a83eb153a150c219841a81ff028c07f8a150a8618ac2158bc7185a18d655e8473153918ae50a8aa708de18aa07fc0a3142a03fc51d806f153a114e14585430856106e5e3840f88e62af207fca27155a0644051807502b606bc03a8aad01fe292c2298a5b00e608742b1841b10f2302c2078aa688a728542b2807118160a3654e828b88de2a9a07fc00500ea2ab450a825313f603e407f8073146615944008c0b023503fe12982550ac632dc60584688147289c051800500ce017c03580691476272454e8a5b0306008c3328a4b14e20d5c2178aad155e0ffc14586ab17e5028e051842f1559028e3718a4b17762a7436b8a5b008e289c6c489c9004606441ff8a7104aa094c1ab8ab913f60a2c31686350f3e2a9c07f846d08a62af405c828d014603d23cfc42b0b090a2e028853b01062a0c07b828a8dc71b8c52d8773985e29c2371c6e3153a106c66d8c0d157a2a9c2d58c4d15711b8e53880ab154e044421584a4821332e455640ab94e2129c4e4821d01560fec07b81090c0e11b44fd862d157a2ee41468c2703ce2ae2332ca71094e272410e802500ce01ac51d8a9d07ca2ab425584a9144e2b040c181250cc918ae5dd8a9c81571dcc55980ab08362a743b98ab30a8611b45f18abc81571dcc5598a71094e272410e8b2d004a0144411879f01fe27ec0558b8d153a1b8c3158661010e28a455684ab166f12a451381e915812cb62a183fb081e2a7462e8aac894f017c08684a68ee729c43b989fb04b616bc55c4773965a272420880ff0ee52cb6538805f021a16b455e828d191210c45568a710bde2a0c61f8ac4962b12a42f58ac088472a9c2118abc960b30b454e4b038cce1a9c66a417b8aba0174654866d02f60812570c5a915712b762f78aac95b717bc2f48a8315820d7c56ccc9714952b462f78a828d9b1b3400c89fb157f285c5134aaf80ce01ac5194a298322062c5138a1714751c0627b85cb0e022e0a1aac02706a927a62048c4e93a710d427549cf8b2a0bda15bc39906c20ad415b878314511f9634c86bf16411f261b88dfe830f0dbc34886931656184c58e8187037d051e6d081468a9b0db42a6438587fe0e123e2c22d1c650eee20183ba8f8300dc6c5426b872609aa396c43b0e5909f62a2827c8847108c5f542eb871a0baa1dfc399077d09de1c682768f7b0c944e947b38a7e316a3d5c38909de11e413d86c706a236aa3d3c7a70a0d1e5650d86da8bfb07840f185fc8f0b0e0c4f4477584da149428f85a70b422afa00dc39d0736006a3b5c4f71641006e3d587810022006c0bf87b302da) (q (ReplayFast.packedGroup 6 0x2740d5804a80630094549802b14960064559802f14e2095455c803113f638c434f8bd30072088c5418c9f1476155436a8aad0067095c633811708e100c60158a4b00322acc017822315060d7c5608a710226012a017c02b149600bc0158a4b007200645598025152616bc5388aa716ce045c0878a9d104628540188b931c62094c4fd40318cda036c66f402b80322acc0158a9d00622ae42d785a9084500c600c8ab3043e29c40158a9d00ca00cc2c78031155a17bc5418ac5076e251c1d48371169d00c600c8ab3043e29c40158a9d00ca00c433681f31892289c01b8a8318ce285402b83eb008500de00c8ab3004a2a4c5818b9a806700945498019156617a46098aad1892289a018c02519522a4a015ca71004a2a4c01980191566087c0158aa7022e00c41f4402b94e20064559821f091a208c086841c803300644e48a7100be289c01b802b034e1b4c50a805b188e027c032828c80b729c400c89c900be289c01b802b034e1b4c50a8439084e0a32015c05f144e016c5258c43003227240158a5b004a2a4c541821b00e22ab40378427153a1ac40bd8a3a80df016c525802b14b62a0c10d805f144e310c00c89c9186a01ba038c05b149600ac52d8a83043600644e4805f144e00dc621843b061e01be49f8a3a80bf00ac52d805b1496310c0128a9300be2a0c10d8c9a80bf00ac52d805b149629c4621801913920094549806f155a335434f8bd30b0a10e42138aa7153a11bc5f98a151466017c08681a116b605da037c019187a272202dc0191392016c6ba8aa680b732fc2af8abd00322724641846d1539011e12d89fa803329c400c804581562a0a00cc02b14b601440128a93004e088400c80450cda19bc5c983650a76021c556818f00b5006600c8a4b004a2a4c1f883f7153a158c10c40458056296c1108051004a2a4c01380450d3e1aa4318853b010e02145568181031203dc0238a3b07da1c6c54e40458032292c0128a93004e011454e8071147601bc5db8aa7010214d4017c02f15710206012809b152501c600c8a4b0056296c1108051004a2a4c1738ca703fe155c1368abd184e2ae471889fb04a629c202dca27095a308456040478032292c0158a5b0442014403a80fd008610d466c40458056296c1108c1b05ca337c136869d1476011455c8c27189609ca022c025169a2a4a017c25514e100660128a93005e01c400c404394b62af41398cba803300ac52d8051004a2a4c0178019144e088401380750a7638fc0438085155a28ec0c080f700862a9c07e89cb0d99010e0128a93086a00c46608035895a2b02018c6670d4e1284661402f8056296c11080251526009c1f883f70812101454e8aad154e158c1f68a3b16862b04660866706ca020407b84a480570094549802b144e00bc4e48031149629c46178a15009a00d45418c43003100d60238031149600d401789c90056289c5e180a3183e28ec3528ac1024a19046b6403194e200c401789c9185e094c50a80f913f500c60238035005e27240128a930056289c0188a71185e285402680430c5a2e4c05140439886020a01ac02f139200ac513818f03062a0c5e18a3a805f0094549802b144e00c464e8a4b005e27ec3b98a15014a35d4553845101f629c437c8abd017218dc35185ab0de2311455c402f804a2a4c64e8a4b0a7a018c5df85651c520e64172802b144e00d40178c2f052a0a3c08387e7190a1c2404b8a9d07e210ec0b88aad1476016c021402f942a018c0178c371539010e5198642805f29c423986f9157900ae017802b13921cb46418aad15e228ca015c02b154e00945498075004e10140218a3b009e01145258cc70eae0b6c54180691582062407e8539010618b45c9809b87aa113c2288ab904be27ea022c043147600ac55380750aca026c5418a71185e011410982fd05f22b146208c3e8137009454984050312089c35040438aca01b40218ba31539010e036875714962f0c54185651c0e010c0128a9300562a9c202802700ea077c02986cd01fa0214038cca90c5900ae0178565004a2a4c07f89c9005610d42108aad153a28cc0298bc31c0e2a0c02189e914ae2b02015c10901fe27240128a93005e2eb454e83f70aca1bbc55c81df14662f0c0368e0715061d5c0388043032a292c50a802b013503fe017872d0872320c5568c35146500be01780ef94e202ae56283b70c1d028e0128a931972307c5568da31581011e55380a31ace32d402340a3954e29c4022c289157a16ac022402f805e1612038c0a301fd00be01789c915060fc40558a9d084a01c465a8aad0eae010c5258773004a2a4c29e89c9032a28540268354815700bc4e48a830aca02ac6b38e07142a28ec0c4828b086a06d444480e510dd02ae3b980a31429010e1138a4b14e2010c1ab828505a22d4a051c473157a0a24538402f83be018c01b8bbf005e30d409487c10872109c00f80e7154e011e20e8a9c805f018c5df85651c520e64185802f0872109c5538a9d08de1dcc50a404598462ae2017c03703be018c2b28e29056a007c5df870901ce0ada012c047156600944e48a71094e106a012c02f008e2acc25580251496331c5568a83095e17b45604025808e2acc58280471566009410e8044804b011c5598025008b296c3b98453142900960178047156612ac55683ff004a01141f2855d1476) (ReplayFast.packedGroup 6 0x57c038806f0f1a0f1c1e683cb09ee0dc463b8109136226cc0c284ab135d043627b8ab7170504261e683cb0f4e0d6463b406f86fa07140af83c7079601bc6a1879109ea2e24058810d021d01be098815f073e1c9c5b08b890f0e02c4089806f0212142a037c6df060a01bc3bf4113878e0f2c27a8493021f141c3dd845882131e443c68d4309361c9a077c07107920f342668b8b0dbe0262038c77b0f3206ec077815f00e21f64367865f02122b1c39e410986fa071c08487ec821b11fc3cc40fb879a0f2407d410989f6027a07fc2a5164d027e1e683c9013d03f60b68be90782133207dc057199d03be03883c1176502fe2ce8d3c81570dc424085a10c2d013602681c481470d3c3de405187b601442e18dea813f015c36584cc813b06ec1e683cb09be186436580708137165451c40978b1e179a041c37103760f341e584f30d221c346b585ed1bb1020604a81b280fb0dc41c58dd90bc60e92038c3cd0792057c266406f80f60cb40cd406584960b4a031cc6d02ae0e0412582dc80bf017c58683f71625017e2058401160d016e06c81cb174a340a02bc3cb079a1862029c37719f5014670981310965013e54c898a804b0e7415085868007000c012404d8006285a023c003017d002e001800a808b000c49c4043800621ca01ec003029d00de0018782803f000c2954011803e000e0088003149100c627b84e1090a1e92013c49d024500460018e11000607840ee801106f60f3c13180b10ebe163c17b4011800607840ee8c328007000c1528010802f29dc5294011804e1e2c01880270a4a147c00880170b4e1eb407a8b3c806712242d080e50f562842018c2a10005009e00180270f2e0e2c1b883a70d222cac2d982a10f6d009e0018031006e009c019403b89121f6a018c003054200c201bc4f906de1f941d34035891213dc59a4027853607840ee80c5004d00ce188876e80630e241c58780805f271c1248ac9044a2b5200dc4f70ba1000e00180310c1d000e018802f006605f424d8aa905821e7455482c103ba29340ef8a5d0a3e145c29481e306221dd400d8b75048e27d412c89fd00062aec0f382bf03a6198418983870cd60ea410086970aaa155c68a403387061dd400d8b7480630dec2fe402f806200bc39883ad07622dd2017c031062600bc1c58724805f0dc41d186990d7e00bc18884ff16421cea017cb61005e13ec39a40318e5600c4398837103ba00cc1c1837f06221cbc1938a471bf500ce01882a70a3e145c29481e3073a090a018c031076a17f2018c03106f233e2018c72b0e5e147c28b857f0aee0cbc57f402f8e5e290c015c32b0f35009e1c18268804b053c5d440218af201f420b401983da27c2000c02515260064559800107e20fd4201840b153a2a9c4e4802114e22eb45b387408043006455980251526000420589c908062a9c1fa8a9d0042292c5b38a70804303bc541800107e2009454980191566100c55383f5153a00bc20589c900ca101c5568a71175a045c52d8c39144e2e6c330866b194e00ea000c025152600645598045139229c40008aa7004218b45c98bc50dda011c55c402180320094022802b000211045538a931392009c0218ab31c822854035802100a22e7c52d4021803200940228001139200c45418a9315661f1451d802700862a9c7208a15010e00840c0818f13f6272c55f4031808a272400c802b004a00042208a7100662a9c55985ad0b5e2af455c80350c5a2ee40184035803200ac0128045000211045538a71152627240138043010a008407e89fb00d63202000ca71004a2a4c02289c9004e010c0008a9d00a601340438085030203dc5628035006e2a0a01ac0451392000454e8043004a013400c8ab30056110c71a85eb006a289a01bc3b7069631a41534001804a2a4c02289c900322acc00080370cd90006015841f155a00645598043008a2724538803d142a0444035804d009e27ec000819503162a0c51d8b9114b631f413680f0809f29c402289c900322acc6648c2b1c6e296a026c025152601144e48019009e2aca01ec02b083e2ab400c8ab3004a2a4c02289c9185201144e4804300322acc0128a93009a0f5c51385e915821aa4318861f18ae33344fd8195031600f45418a3b19962e44525860314b5013e01b862c809702c408c404594e20064559804b157207ac021802b00322acc01280451525012e02180251526095456c4045886e2b6c5564043803215dc559402f80322acc2aa840c805700645598025152600ac4e4802f006f2e4c614403180322acc0128a9304aa292c1158bce805f00ac4e48019156619b45388031045a08941158a8314b6292c5d68a9d006e2af40178d2704a209142c5403788e611b450a8aa7050e04440348c61050100c6538866d0c5a00ac4e4802515260064559852f00622ab417a85e90bde2a745608a83158a10b41db8033199a1d4c0c0818b144e28ec16c8b91068a296c1728204806701440278a5b172228ea018c62d004a2a4c01589c9004e13ac0c0808700a2013c0298a5b147615bc54e402f80322acc136828918fa296a015ca7100322acc0158aad0bde0112015c02b14b600c452580631892289c0178037150500be0178033153900c6655801915661be408b842f157900be206802b80322acc0158a4b007200bc1118a8306be2b040188a9d00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x170c161891506fe0b820e4c01b00e22c8c27b8371093637cc717892a806b01c424d837109ee28b200dc035039203bc038801b00b226442e5839506f608ec14f83ab11e22dfc05b8b691c261bcc4d687170262189c6c980b10bce09842c78599049a38146e789ab093216e200dc0ef00e20dec14f82010432126c00d84f71742075210cc29f08c5080614f80711646126c38141f3843208b20e4c0ef0c1e07244d38071093613dc28486dd16622e0c591898711ce2d140a885c31296373c0e9c5771c4507264d380710936268c2ca81c91249071e274805080f3184c5944035840203bc0e38071006a01e40be41b18caa295203cc07100b226442e58375125e25f406b8391164623c45b48e130e1a1c4c38b813116561a0c311862703a2364c0ad80b100f20cfc0d8895309aa063e2bb832f0bf101e61bd897d133e0bac155831904660b1c0f28261076e01e44a94035830201c41bd8b2304a2063c038849b049207cc05883771216168401a858f18bd063e129833f093613dc17485090dba2cc40e9818e84a7126c27b82e90a121ec44b386dd071e04543098b311b0605a40b28b6900ad092606c80db1215071e03889a7038e2492101c6291c310806077807104920eac10089ad016e23c2100c25104060ba41004251919a0ba445a4249934602dc5d388e683c70e2c0f1405780ae27e2123c0570c29091602b861c8487015c308422d80ae1b42111c0570dd5087e02b850c8437015c374421980ae186a109c5750bed08162ba8e22840702dc4bc4201816e24aa0ffca55124907ce31c8d9283d7170c2fd41e9816231b200dcb7f0dba006a0f0c3db09d507761ba8e2e81df01c407781dd114a269c497805913220e2c70f80ec83bb03bc03884f703c231640ee41e7863a2b7a0eec07101de07740f084f71136126c28486db0dba2cac3098a63132a0364504859513462c8c4738d090522261a0f0c92503c221ba0f1c3871239078624d845683bb077403884f718b2071a0eec071124a242c52986990d7e006a0e3c2e912dd068638e857c81df03bc03888a500b226441ba8dcb11e22c8c4d68b650aee254a077c07101de071c0ee829f0c922c8c0d088a103bf126c2ca81c981b228220d0c1dd09ee068424d81c90a12250c4cd86e10aee16546a741dd86f60a7c27b849b0a121b745988b7f1706235c42f8b27034223820eacb8311ad071e03880ef10de126c0e381dd1169071e24d837b053e2dfc4f1412996fe1b72077c07109ee04a40e380ef06fa075424d850916461b6c36e897916562cc42ca8e2f14c61c3c1ba89670b862574593833b055e383454a41d585d201c2077c1c709ee0ba4466849b06ee142436d86dd1656184c5988a63037e33fc5a28967026203bc4ae412990de126c09481d51169077643781d589ee371c36e8b3116c22e0c48a41299216126c437837b11fa01ec094891d064207d46e385770dc219d411841299b96371c094891483a70abc27e41c989ee126c28486dd16621b6c595837d067608ec1df80d31412073c2c78595069a36c42ff85cb1319071e17488888343057424d8114833713946e2419589ee1df4551418f97062572015c5cb0055062e2d080e514aa2ec454f407180e220720c4c37b152a0cec02181ef06c5060e2438579163505ee19b87a682ef0e24516416f89ee2c840abcb7b0db9053e1bc8129855e0cec585407190a601c44068129108e0dc47178b23109d04a604f882f09ee0eac4008c171546371436e884116620a445c1883880e31cdc038884707161f2458e81cf00aa13dc59080df022f020c36e407186ee027c41784f706f60a7c5bf86dd1c5e14242838071109d044e36e85950c41042602a80fb81ba020e3098b310105027e1c8848901ca360a04ec6910db61c341d280990bda2aaa038c49700e1020e02b837709fe02b40e08d4d024a00a4656407189aa0144425406f82121a6202bc06f00e213e40dc80571c750206274808080fb0dbc0b68a8e80e31e6403784ff07960f340dc84f30e1a1a4403887d9010601f407d87f080e301bc27f87f100e21d5404e879880e31fc403881130f9d01c63f8879907960f3403781b909fe186432b833f00e21cf470c86490f7101c619f806f09fe06e41e683cb09e61c34038815b013e174c07d84d509ba06d404a87e2813f01bc27f89df17061f2a038c06f09fe0f2c1e681b909e61c341bb8071013e17842ff41138bae1e640b6807180de13fc0dc83cd07920f2c269406f80e21dec03787f109be2e9c3aa410f8c1e05f207ec383018a0722038c4f70912043c07e8b210b3a168436d8763172e0e7403880d3021e0f341e584f306b20d4c11486690e46149c3b840fd891203f2087c06f174e139426c875081fb2c8436080fc81df170c2c1406f80de1fc4077879282131afc1e840fd87920f2c23a407187920f2c23b406f82121d6c08480710ee20e5c0dd810f00de0f341e580fd02b605b43b6833f01f613cc2e9870d197a2e0c3b440fd821e027a038c1090ef6045c07e876d021e0e6c1c583cd07922b34283807102b61b6c18986c90996174c089411782121d6a089ccbd06561da2087c10909ee1dea084cba700dd03be0dd80ee81fb0f341e480fc81df0f2c1e684f718ed01be037875509ee1d543a383cd079606ec63b406f81de057c037875a80e30dc4084406f81de) (ReplayFast.packedGroup 6 0xfac4b64189930a2ecc1ea4185934623b40c2892a82271394089414f855e0cec27e409789ee03fc0a78097031222cc1f583bf11950626157833b06f22c2c530409789ee03fc0a78a610dba2cc430983d515120fac1a683b10312070405880970c01062607f8188829f13dc47684e51b96141c0a7898c83d3136c2a683290a3a206a0eac38f0bae0f0a0c4c10d11a9054e1c4831c8227141c373869b1b39028e1c380a314a103fe1e580ff01ee044c00d849309ea07a427a84db0926141436d8b2b1b81045603d89b88227044c07b801b171202c427a84db0926141436e86bb0b2a120a089c11301ee124c25181151416085c06d80d907e904560d680f117fa0d62089c0f709ea006c26d84930a0a1b7459882dd06c903fe07f8113022a13d40bc815309b60d240c48919127a057c19c8a30831337140b188f906420d24518411596c2045427a807109b6141c36e8b3105ca39444024115822a0a940bc818902c628ba0c4c4f509b6141c36e8b3103122a241a68d40831339444564115822a0b9c45a411381fe13d408982950312136c676883d1b8a20620c4c3ff0529054e27a847f07e1044e07f81530226062418184f509b6141c36e8b3105ca378440a4189822613d416e83f8822701c4181811282a703fc0c4815319da0b8a0c4c0ff02a60fe427a84db0a0e1b7459886db16560fac1d1415380e233b4089c115116a2454399836481ff075414881d509ea03fc089815305fa20b41f5881882a70bf4038411381fe044c27a84db0a0e1b7459884f51ca2231c1f588ae822725bc24884e50a161b6c59581fe81ff075415b80ff0286170c27a84db0226141a0a1c39b06fe0abc1b5823d1b360cec0a981890286277c03683ee81ff075415b80ff06fe0cec27a84db0a0e1b7415782e509fa2012172c4f505bb2a241a68e2e856f075407f807083ab13d415b81d505ba05540ee883485bb0f14023807101a6136c28386db0dba2cac5988d6905b907560ea829587da13d426d85070dba2cc417241d5856e075427a84db0a0e1b741bd829f07ee13d426d85070dba2cc436d8b2b04760dec14f839b06ca35a40698297052a082401b82b5011107561de86dd16620752171c4f505c50ade15b83fd07fe33b4086883487ff33b403843fd87fa13d41ff82e389b6141c36e8b3105ba0fac17143ff80e20ff60628b8885cb394417243ed91ce261c272847f0e7d0ade1f682b707f313d426d85070dba2cc41b242b789ea136c28383eb0dba2cc415b43ed877a1b6c36e8b2b0c260fb448a8d0911690fb623f84e514aa0fb20eac4f5145607521e6c24107990f960b183e48417082c4f643f796622dfc6aa880887eb22a405b881287e324944f38994822b13d41f8815d092204521f8ca2b11c10fb64ae873f11990fae1c88a8887d3125c28541878912115a0c2c36f09f20e2c0c385070f4e061456643e580f60c840cc43d792fe342446f43d5916633fc48943cf86e238ba1dac3b500890f361cc8bf083270e0c06282a116e6064c2cd43cb8922115a0c9c38304760314145418d81ce03a40084155870608ec06282a102aa1e1468e8b72830f0dbc0c981871ad6192c0c68a2483272c7c1b78187032635aa1e4c3490c5e2a121e3c2a114e50d2e1a58a850a460cb46024303854608ec1e08302878b0a8c593823b06050f060628358861705741c7830a85cf139424882e6877f0cec1ad43bd89ca0eee248850a876b00dc145430386fa03143c283031c590ec64ad8cff11950eb60588b8886cb0d946a643a385d2298c72888c486cb0ddc1ba88aa856f13d472882b6830b06141e240cf8706033a03ec38f00f9008624c8020830f13e40c3436389362822031c36900c50d6e14f8bf686b3192411d8395053e0dec6ed426f862a09ba1aac38b151d0d4e1928aa4866f0e241c58908864f12c442a431d86e213dc0bdc4e502f50c4624587fe861f13e41b787a6861704e45f342ff8b2a377a17ec0c518d90be60f78b2483d3142436e8b310d76165472881dd1ac622bc0f4890e85eb1b8437a85b70aee23e2175c6e70d36294a174ce5110ad0b9e28583770e3d0b966aa88d280f32cc403c42e39aaa20a216ecd5510290b6e1c983bc858f122412340799a3201e2146c2c70b4d033e71280cf05190b663bb826085a3151c17142c7847e3742023c29f087a082402342c389ee371210bc29f0cd2085c57742c18a7e329215fc369025e1dda15cc34707710ade5c188c2854f0a7c11d837b1a3e179a14dc50f18e10a561ca823b06f6179c14585890b350a3e6758264851b0984662828b84ce152c130428980c20d6a143c56b003d0a163ca8b208503036406d890484e712246f642699a521a6435f876a84bf2e3c590425d97f60334060425986962a12126c24d04b20fd43f942599536102c4e2424d950e2a3420089c2818309340608010813b0dc404e425794aa20b2044c23b0111095628785130a220ae45ce42538572146c60c401f8b32165c00f424d849a0042128c9f307761f34580405f80be1792126c777015d09265d68cdb0b0d091e27b85a10a0636145b8422d84c2099429f8ce8840303cc12341e38b422a7a0e4c373038100d65b48b330b6d006e038801b006a2ce449740358392006c03884f706e203bc24d80351be6078c45a85d10dba1b9c3098b310d3602b455583a90262)) (q (ReplayFast.packedGroup 6 0x13640d841039a7e17da079c88301fe25b2043c4f90936142437086f50ae6136431d86db172e1afc06d85a102060b945b885b70b6a11e40fc80b3016a03cc04382010a5a13c4225862d044617142ea82ad0b7907f60fe827885e715e42db42c38c262cc46c98d7d01620b0a173c3231a5d0b9624580db14ea06c2009c4d900250b461b784f905a10b8e27284d91111014626a82e31112014426b888485c7135426d84e305bf01444ba42dd87c61052168c48902ed0b1627b837109b22832135c4f906de149a009c4f9002506c624585028223172c2fa86fd0dfe1b24598831680ef0e446904029854a00a201ac1b116d100a60148077054225c44a6803502222c8c064826b0587163c234426b8b4223a46be82c50e2900d60148077164623a41508971129a26242d0826b08fa12744d08579006909ae01482a112e2249c07285a104d6163c03b894d0192046c2338bbd14261be43858a0084d700a403b8b23054225c44748d7d0e1a2cac52a8926830705c46eb41098716294c34886931656073c08481cc805300a4150826a80530a846fa807705422c8c1b683a70d262cc434b86f50c261a4433c8b2b089a03dc713835d058613fc6be8b451b2602b46ab85910b26171c0148135057a1a2c05380b90c66090c10d823903fa167c13c80e111fe060c43842c3919e295445b41db8aee076a159c1cd039e09ee06f80550105060e48688b7168a170c6dd8183125101de15280770302183c1a5426f800e3602135c95f1312005c48b4159800a05620b9c17302e200da11bc2a518f104be15a8141025d087e49d82ab128906de04a84e9036d084e19d82af05be15fc60e856104d5079e1c381e683f3121c54541f3893a13a41ed8d6083a313741094147865636e2042c36905661f4201ec03d035d01de02e8077010a24b2095c2a10476051a042c9a503a22674042898f1b420dfc477812b0542066418d8950810b07444ce89a5071607cc4bd8085190e23ba0f9c2ab134a0c541c581bb06e21fa407b8bd70d221a4c3458235174e09bc4778169010507464d2838b025608ec15081471a220a444e885cb131d04ae4d2801712f5049e150823b16e60984678811880ef017403b84fb0b2a1124240894d024e25c411d82a1028e23a4713894d0c1e15dc6be870d0e261c5427986230dea16c42ce8d3d004a183407489a70ada087c6688988824f1f5c0958927005b168424084490b2a13ec0dd8391153e09ec36186c706a208d411b86bb1662186432f868108b634c469281d104f200b429c85bb024e07dc0fc81f28387078c5d78de08257039449340778b2a01dc47f83711a9a12046a84085870636840c98085018a148409581c2856f1454460429581ca078a0a6c32b17ad04fe09f814d002109162c28a68843f0cbc2e585770be612f42fc42178c9a2cba03ec31f00f9076e2fc84c30be507660ec81db0d1507fe42a816d10b507a61ba837710b106b60f68010833337dc600419786ee28820c4c66915ae06b4153415593ca11544f04113888e158c21f405d9146017440180591126378438a86f5092a165468d887c80bb33b4451805d10c221c41bb859505ee02c405b8803054a3944389868302260e5c1bd83b9062608ec044835904c20aa46c38892824b172c1978ae48227062c44540ef851e0da4168405d913a228c02e87190d361d3c43840a3824a015a042c383011101de27d838b147101763f7889c808f03fc011805d01de011c27b8a610dbe1b9c182869b00ee136c58c884507ca252203bc9931b22250202ec09716c2008c07780ff008e017427b8a610dbe0c1426d807710160f9445f407781fe011c01180ef00ba0c9426d84f714c21b7c182816303321b745988b451afa14cc30980ad0266364c01486230db61a1404283e5016601dc3d182450b22175c2e285db043e15541794085904a175c323405d89ee298436e8b310c26237c41f8d931afa02c42c785e712ca250403d848b01b60412011c02316c2025a011c0f7008e03fc042815502260c940b184f714c21b9c34d86df0c460c1436e8b310db61b2434284db032e066401183530146175c47287d509a2176c1798d7d0b8a172402e411381fe011c27b80850226264a0aac99b11da268c272832501db0e1c187408589ee03fc02380ed14c21b7c31183050dba2cc430986db0d921a1426d80f702aa06246e2878f11660ddc05685ff1afa175c19281370b8a172417984d10bb6066402ec55d00ba100411280850c5a1644111418989ee298436e8b310c26246c46f8d7d07d6364c2c789650162179a076c99b09ca37144954097812e006c02380ff09b60434076418583aa13b46e2417b8bae1c020aac16302be246a076c97f0586244a04bcced008e03fc27b809709b6298436e861307aa37141eb4097933623b4495830b1319011e04b8b61008d018e0318a94808f13dc07f809701da011c53086e70d3605ec489892314a607a40aa890882f7298436d8b2b012e03fc5d981ff02aa370442240ed808e268c495898d09ee0e2c3f280ec808f061427b8a610db62cac0bd83eb1ad2034c086804712b506160ca898c80b7122c02d417b821a244a04bc0ff09ee025c0c28a610db62cac0bd88e5176622ca0bdc4f701fe025c0c28a610dba184c67f86db165606241bb829114c21b6c59581ff12460cdc0bd41ff9766) (q (ReplayFast.packedGroup 6 0x21a2022c2bb00c60a440224011873a07ec1bf80110111011615d8063008a183c1ce81fb008e0dfc0448011003605e451e815f079100461bf823b0542032405e80fb04ce0a2c0428010808b0aec031839d03f6011c11d829f19ee0d6406687e70c0a16942e08045003e0be2089c38b071e2252073c113088e15fc2a08dea817b090407380bd015d055624e8a78810b03a404241538b2a116a0a7c4f909ea21720a4c9e502aa11541c281a281ff124418840458c0a170402240fb854208ec1bf8d7080ff13dc2bb84d90bae0c8c2fb86fd0dfe1c1433c868516621afc13b85df0a0616ac1a7860080c7020427b8063174a35da031c021010201fc07f814900c629540a7811680c70cec157837905621b6c36e8b2b00c6054c1c88e19039a073c39087f502d603ea0a9c4fd10a9018e19d837900c505260a480ff010200840b284f7022e0e445b0815302da2ac208bc86d1c5e0ddc08b416581fe01fc04080211a86053c1c8815302c72fa40b68b2b0db6340c6bb84ed0a0207520a9c74d10b6136427b80e2829f350c27b885509b235dc36e82c308fa091c431414981fe0204010814f02922cac36d82b0829f2d843a287f7010e21520a4cbe91c321ff208ac37905b503fe040807f004203fc26d84f714c205240238da7055e0de436e833b09fa04520a4c0471b4e05e427b8a610dba136c0a488ad058611f412388f68293058c1928143947a28c41db8a2e822f2d8442a407f8102008403f811707120b1208bc09f10d501fe0a984db008e045c27b83eb14c222bc36e86e106ee184c59886b703821804058858f08d623e41e983db1242125c03f8579082d047e4358be91129045e591804681ff13dc1f540818042008c04f801b022e24ac04080fe822f006c15280c9182221bc47e801b054a15dc19c8117067624740fa8a4f14d20b0460e411791fa15dc1bc8ae30f66084c60e8275123904562448247114d03fe07f886e81e7011c45040e386ee2c3c56685070d8a015a06ec11f1a0e048a016c0e5005903060648264814b13e41c88acd161e141c02a80dd022d028e023889a8047008c04bc09f0041023627c828480df29542448d5c804700845b088b505a22492010c01d12021ea4011806f01ee02341bd823712aa025c461895d09b2008204bcba70045023600e890112ae0e2c27b837112ba13643d38335126101be00e80231052006c26c806f12ae023446184f904021b74370861316621adc24d8d95016e364c0568d7d0b86256c05881310b1e11ac6e783d312b215d416e408d8756008a037c01d1052006c26c806f1201009e04a802680f311f408f4021871e13dc2838acd161e1b740b48613010602946c9401d804600740408023003a01e41d5801b09ee35dc36d8b2b17d21b8435b86dd1662184c26c834106f202341bb84fd038235f45a282af0162163c2e18933105602dc4b28de908d6258c1e98020811b006c27b8d770db62cac5f486dd1662136440388c51a1a170c2ff834d1abd01e603c8081854a304203cc34106f213dc00d84d91aee1b7436f8623075622a427e82af11e6088c481405780aa028c0df401d804636640718097003a135426c84e106fe01e41c583710f9207340e78e2f02b6034c0a8814500ae0cf463a8081036607b44b9808d0181015e0c0805705be233202bc05506e2232c4b287af14a20594349861300ad007627b85070dba2cc400e860f118e39445a2896d0b8636ec0e9893481db029404140e3812e038c07684f70a0e1b6c59586dd06fe006c079833d1a1a2d2c2e18ac3118d03ce00d8be9118a173c0d0896081c7025c07180ed89b2006a071c4f70a0e1b7459881490702038c19e8d370b862aac3878595164625b2071c4f70a0e1b7459886db16562c8c00d8be912c20bfc4b24097920a025c26c890a812f3664454837f012e240c157833d09fa33d204bc31f01d901e626c896e80df01bc3a7405b89b6016a011c02310fe139404b844d00f224043d4895d02be13dc5518b090dba1b7c309830501e603dc6a188c3015a364c07180df028503ce011887f1202057c2728829022a24c203cc02310fe061c4ab405b81e63702011c02300b62d84171885709f2008c1bc85070dba01e40a7888080f313e443285070dba184c3a5838f159a2c3c0b2816900ad016e02d804700f2139427b8aa31b8a1b7437086b7054a2c9c0648b3109ca350c4628d7d0b1e11ac49983d307b615dc4b184891b7d050e09981370133090c5e6407989ca0e5c04c84e51a8622a406482a506f21b74370807905f61adc14988f308d615dc24483d307b636fc48340f3974a06c202dc05b008e006c43288871a2613d436d86dd16562cc45f4888105d216540f5814280b7369c1bc801b05c6061402d87f910ae126c6cf8d950db61b742e18b2b0c262fa405688810262194a02dc1851b4e0b8c00d837902be016c157833b15461b7436f830509fa201c08a88b880b703cc0af805b105506166d3801b05c6219440988a909360f446ca86dd0dbe170c3098305015a23cc09883e50b06240a079c15f09ca0612028c211060d008e6e6805101e6008c1e7888680a3183c07b80c9055a369c4fe818710ca1d2c42b838b0f922c740e78055014a020c36e805101310ab6064860f11062a8c36e8b311b4e231c6be858f126a11ac2bb83db1c45088e2eb82e68403) (ReplayFast.packedGroup 6 0x29614f837b072e2dfc03c88bb0b3a2dc204ec01b053e0dec40a87fb02c6340c41986dd0fba2dfc0d0408d867e0c340c1825d00ff08ec1bd82870bcd01e611d829f0311015e02b818100c601e401084f709ca0a1416388f480f3065402bc4f700ae074c010405780ae018c27b81d3013e219a02bc3ab00f2015c010407989ee01e403f849b0a12080c36d86e10cf21bd406d85a1020a16dc13c8225114d01fe03c801309ee006c24d85090db619e406d85a1010e075c13c4079802601e404f880480f313dc009801b06ee027c24485090dba184c59881bf168a04c42e18057102a160c40b807f1021015e009817a80ab1bdc5da806b023100c60098047006203cc05181dd112100c60238013014600c400980a3008e38bc67681e880630434447402380c6219a00ec6dd0c261b6c5958b1d07160dbc27c805500ad004e018801d0542004c04e837b0432008c03c84f906ee2dfc71786dd1aee2632040c39904760a8404a812f0102023204ec60f078e0072046c11d052e082401b408181d20254274812f031a0f7c6b0405586e61b746db86e6803b01e400e808d0061007603c8021002600c427c801d054a0e5c011848916ee244c2ca85a117bd007603c8021006213e400e81a30061008e15280c9004d007624485a105ea2c82009c01d00260a8401884f900460dec5bf8e3a8047008c150803109f201e402a898316420dfc0944055806213e40c080f706de0e2c02a809d01da2cac5a28b1d0bda085c02b407982de00c2011c2a1006213e459086dd16622da45bf837f1221004e0098031003a03dc011808d054a07ac01884f9024e0e445b4870d0e2e2cac31386bf039e072428480d3016201e2011c0cb004202043e98983014a13640114081804202a426c80810f860422046c08d0041032e3b381b0812f044c3494013803a004c1528585053a23ea009c01d0062025c010891112420e240098022812f00744908103120d007600e839d019607ac10c8585012e032424b849f1c29025e1bd823b0542179c130809719e22ef4124824c8197183c102401d803a16141528bd8803b00c427c818109c2055c15d8023003a032c36e86e716621a6c0b2839101c505961bf803102ca2d142e18d0d11f201fc48c416580620dbc1c483a682af138401880f702ae02a40b280210f7e02920b2c03109f213840e8415789c20fa436e8b3102ae2da448741578dce1a6c0ab8a530041049e4ba816512c5040e1c48268807b13a401e40979c560462018cced012e07ac09380310922040c6aa85950e2a1bd468d88bc820700c427a812705560c6408185cb1aaa0b24386871302622e5c34286730c4607fc14a88a68207049c0818165119900c6093809703d60a940188177024e025c1bd82a505560e3418c84f706ea172c6aa82c90e1a1c4c09886850ce61a0c3118d4703ca07fc45f88a7019206ec5be826083ff0e342bb81f51b1a08c417684d500ea34b20bbc1270206025c0f582a5118a232c2e58d550632032438980270c462b2c16788c8824f040c04b81eb054a00841cb8b7711a222ec03f88d68063237c0648031004e2372081c1f3012e07ac32483130256086446888bb0aee049c46a88d709b2175c08183ba824f04ac0f5821911a219244558313072a0dec11d80c9024e0dac06982a91a56235a04bcba703e605dc45788d306fe025c47284f50922344c36d86dd16561aec5988e2f0b2a0d3438789cd0b86034c0ff808117d2343446d41ff86fe0a8411d8d3d10ee116c058828a812f234c008809682ef05dc0f9c4f703a505de01d88ab03e600741c484f706e238bc4e881771166170c24b8de9116107ce1b880111c5e22ca066c33d019907b61bc8212829b0db40a640fb818603ea0f5c37b046d0756010895e808b060402240638576018a040c2bb0101007615d801c808f060402341d384be2e0a0d9cd73026206ca073c09509d212741ed80e683a3055c283417189d206d2097c171025d06de04a81f2836306c44b58a550caa35520d8c4f9036212143ef84e112d506165488689030906ce27489fe83630e4407284851399068e1688020834313dc4db8808830b0c642eb81d082f7043400d4169865e342a0b2c4d9063205ea0a7c151036d04fe2eb8d2e823f195470c411789b21962076c70d0e2e2cac31380ec8227184c02b40ff91b6058c47340ed839a015e59581bb039e076402b405587160ddc0dd85070bba2b3436e80550c260d7407681c081c7141c36e81bb06ee0d7407140cf891603644e640cd855e1b641e6813e81470aec0318291014502f618d819881470aec0318085054208ec1ce80110912028c0c985190b46379a051c0a3017a01140a785090db61b9c595869b023e03345f48e1d10e9028e05e80451142028c68986e70d36387443d40bd810a0aec03183c1008a13dc150837f0022122428486db0dba2cac59880bd022e2fa442d8e51112d02f65bf885e810b0aec0318291008a006c05e808516c2053c6bb86db0dce2cac34d811f019a2fa4089885b04d61ff2066c32710d102f615d8063053e021402280ff0e05021615d80630522011400d808502f22c8c05e8a3d056207fc5e586db1656047c0d083c8817b183c042c01b008a0dfc15d806304760e541ad829f077e33dc067835915ae0ac430286db0dba0004595808517d22dfc42d40858bae)))) (q (q (ReplayFast.packedGroup 6 0x8c0ea4205864a0382101c16101ca0752100c1a301ca06fa0a3c201028e08040118335014d080601d8023033507e6079815f01c500661bf836b13d6006406181f88137032c688809a8213055c0b18d110b2a000451c4085819e059c0428129021201ba024c0c3009107fe04381f502f906162ca809e807b011410680ed01c603a40c280e0800713a425b8003007907f607680b501c6038403e80de8293052402241f986c209c20f9c1d5010e068c2a681a4800300046fa41478002051a0f4c001043d00a6000802880bb000402e404f8002013a0f1c0011c790786000820683bf000471341dd800236ba0ebc00112d104b6000812c83a7000433d41d18002378a0e1c0011c0506fe00088708363000442141ad800220c20d2c0011219068e000888a834300043da419b800221220cbc00110a1065600088e2831300044c04187800226720c1c001133105f6000899682f700044d54177800223c20b7c001134d059e000892882cb000445b4163800224b20b0c001122d055e0008926829b000440f413f8002227209ec0010fad04be00089a4825300044d0412780021f1a08ec001131d045e000883a82270004449411180022642087c0011311043600088a4820b000444c41038002218207fc001113d03ce000887c81db00044a940e9800224ea073c001126d038e00088fe81c300044a240df8002253206dc00111d1033e00088ea819b00043bc40cb800223ba05fc00111b102e6000880e816b000446040a980022542053c001104d0296000894e81470004401409f800225ea04ec001119d025e000897c810f00044b8408580021f82041c00113510206000884c80ff00044c5406f800225da031c23b1c362dca02dc0011182254405b882680b3000400e88e9000225c44938001134e00a44c480e50b422da40e1870d134a2e5c06481f9004e268202bc4ff06e22cbc5ea875916be1a4434985c70b9a16442ca867903b2184c056813502760af434580a7017218cc1218239043603842cf81fc80a700041b88b2f0d220764084897d06e20d54597816b0d221a4c0418b2b01be073a00ec00100a60cac00e88f116d21c64497869b165d00ae04a8584803b014c00085cb0656389c01584ff16d21c343898719172e188c34d801d029a2cbc494890d00ae11f424e892d0b2a1124346805908ee11d406980be80b3131c26284bb0221015e000832b16d21c6434d8b2f029a243449487130d06172c1b6808101ce378c48f892d0a2a351c2ca84490902325c0b0402b800200a445b80590002172c02b88eb07161274015405780020e2c02b40598002016447580950716048c064802b9a2200aa02cc0010716172c02bc32b003a1c1c34d82b680a7000446c8917030200ec023c38b09fe0dbc5978355012e1a42022c0011376253a01dc001028e2624197894c806700044d0832b131500c6000817c8027183c009402380020162010c001021d007626e82ce802700040be88488003008c010801d073a07ec05180330002004c00d82b10062126c373869b07521f6c31740318dce1a6c36d8b2b00622fa402b40319c3a2082011c001003a028c009801b00420e740fd8033006213dc011860f04e635dc36f86230076246431788f909b204fa01dc0a301fe1b745988e0f1689008e24485090db62cac0118923115e02dc40c403386fe0cf41e680cd055e31d436c81ac8063007400080a30026006c1bf802116460a4427b84890a121b6c36e8b2b0d76008c49185951ac602c42ad402397d220f40ef8992803b007401880c9002607cc02384f700460dc401d88ab09122c8467d80330db900760f9804709ee008c00e84890a121b9c34d804500a6219c6c888f480a7008c0f984f70912142436e8b311556170c30988ab163e04c4000860f1b9e09ca00ec01b03e6011c27b802307162a241b8852710120074590404583e6008c0228052808f33b401181f3008e2c8c029c3cf1225011e591804580460e2c0f984f706e238bc2938836804707cc000890f03e6000427b8023002600c42448b210dba032467688d300a600ce2c7819703c211aa011c1f3000213dc3df88350936142436d86dd00362cac30980cf01b2016c1a681cb1c5e05ac0b389851646234c6c980ad016a02cc121863f027900860f98045008e004c01081870045008602281f300660082023c1f3008a006c15882eb004101160f98021000201140098063121e2234272806e808b07cc0108001008e011448789ef1069011e00d804703e60084000807f0f12021c40c407f8036011c27c81f30042045c02384f9000201fa023c04703e600840008b23013e22ba023c1f30042000400d84891a061b6c5958b97008e386414081e3124501fe142882c80af3874408404784ae2062000c0570002004c01882a31a860dec064823b0022099c2c7804700fe13dc0428e3b16fe22ac0cd88d0810b07a431e407f80ae00041518031019208ec1bd82670b1e13dc1ba825f0c01011e1cb807f0b4a082a000c05700020864042400182f6122400d800109b6142c37086f50dba011c02b8b23014900060bd84890036015c11d829f013a02a4000886701b20d8c2c785951b62223a000c48900ae0a7c1cb8b2307e61bec25184d900f22a842d28605034a06ac0008a3515de13246298a968153015c0bd848909ee142436e86e10dea) (q (ReplayFast.packedGroup 6 0xfe6598125017e05840ea80b71c32047432b8b3105f635f45de803f08c9016e14f837b19c231bc29f813680a301f403883970082000c5d3805100f2016c2d28605011901f65d380b501c601f45d38003006a006c03984ff016e068404f85cb16d2384c38687130e2a1c5c09d813516561ad431186f50c4e07240d980b300de15d424c84dd0be202240e580d501f2090c0428416811312640b584c904861054042c69f17320f6203ec04101d101ce08f8b6880d719dc24685a10cba02c46808b3480a300d405a80e901c6275c0704041974e000c0118034807b0abc1c9805080070004608800300130e5c01740058002048c09080bb1afd000e0f58313000a000c0d381ab012200245de835f096d002600180950b0a07ac00282cd00022f42001c00500e20ebc0f58001174e0dec0048089016202ec064803d0242127c0358cb3197233cc0208421096e000c0cf807280d701ac1068d271a2201f404e8085013d01f62d08acf13b208ac57a406b816a01164e780a8807b032405d800101ea003c01e8ce504c500f605d80f500d6042c6a980c901860c4c000824f007a30c4022807d0a8613a421f407d9aa600041068090808b16145768487008900f603e8cb3088a00f203ec31300fa30942c28be3026602444ed85e109d22752048c0e101ce07a40718d4b01d9022600082610246046411e8d5301ea01ac044828f093a161401e408984ca16641608549093e13a42214009800a07ac0008ba706f6002408c826f03e20a2c13781df0466022405a80e103d203a4071837716d20e3c5ed408986ae334c588400983d62ef403883af06f6030c16b824b03e2144c1b58e210971001603883af03d600041bd823b012202840028267018607c428786091bcd00161bd8d1d0012001404482530c1227b2050c23b0002098413180c919ce0a6c6f3808b18a209542a48141096e003c2748c190079024611d81eb0002024203ec44500fa0f840a4407d89d201141f0820880e32e9c01884cf006b01c403e814d017200d408b80a703622fa432b8613166235f42c78d93016203ec2f381ac806b01c403e8035029a02e417881b11b962da4051870d16560cfc52a80a0814f01f401a811480fb00d40a680b90336051c038836f07162a143f5807d014606c419e8c87022d00d630780b9015e06c401a80a7022d00d601a8185015e2c9c0d840a78576372c2e580a3067e029c19781638aee071a01ac14d0172058c01a811682c702bc0d882af06760de40a680b909fa02f632b8a54815f05340b1814d017a02bc05c814d017a03ec3868b2b17d201c207dc0ad0262364c058837906ee13fc2ff8d7d0b86163c05383230aee07d452a865b0cea08bc0f28d6e817b053405e80fb02c7045c178807081f708640d640bd817205340518dcb022e0de40c281ad16fe195c53140af9436192a050c1850141018e27d81530d1e1fba008c0fb073a07ec0c6823b000200441bf80af0032026411480630162168c0c9817302fe344405e808502c502f66888085015204bc05e818682ff086402e817f02c63444042417f82fe273c0c3417f94c6195c3098d9282e703ec1ce81fb031a08ec000801106fe02bc00c80990452018c05885a30326032c05a819502ca13ec2ca838f08b6022435c86bd05521c543f780db043204b4081815d1ab104f61c781bb0d1608cc6d441078b9629ec2568a80812338ac0488107054d04de60e89ec82672ae457d85ab15e5046e08d8331065e03ca08dc0e90672044a084c16101c60cb40df40fd99ee19241518399076608ec04c80890ad6162c15a83b5053103be2bb80ab8b960cbc0e3409b9b9606fa04cc3991a45014e1bf826501de0982017c00116f1005e3f780ca800300bc15082a501ee014c22680c916460124000813f027a021c0ab80db0cba16840728a5506ee13fc11a86570cb6184c33e81c1015a09e409b813303ee0262000c0010092077c00b81bf034a05941998a530b422d7c34b858f0dea11ac1ed8167090e0bca00bc3710e9e1a443498b2b03b2005c0e781cd04f60272029c05d00a6026c19980e301ce062c054409b80020dc41d08693166202ac04d81a481571fbc00b809e80a7014c06f409b8156058a029c13d010e014c0ab40858b2a06a4728405f83a2021c1c8815680a700b4097404981c6037c00b80e6805f085c15082a5005e13a40f185850052183c1bf8da1009226d427480f7010a000402f809d034a039c19a805280bf16844fb84e9162e0f9c02f8b130952082c1fd8d0d06de16dc0e183dd17ad0126043812902de16841f18b1707ce2c4a017c02f02a200a2017c21703020a8415280fd005e03240d7817300520aec04d402f8966084c07e8049042e06bc25a82a50052183c150814f067a19fc10b8ccb0212326408d81fd085600ba084c00d002a05fa04dc109013604bc0c58086813700040e180470135012610b83df009200a2109c2a50b0a084a10bc0950b0a025415282138c1e078c55a40af847a02ec057421186620a0a105c3e302ed08262438250838f2a046598a7c830b0a7c15281ad006206b401180e70aee0edc0c281d5013a08240d6837316ca027c0e380e70b0a0cbc53e4209813a06b407381a300f6008c0ea8139065a287c4e08b5b17fd061659183b7030a2e9c0d680e70346008c0ea832d14fe096c32842079b96) (ReplayFast.packedGroup 6 0x8400d804d0302030200dc181009a03dc00d815f00460104014804f030a0e44108404f945e026c50e404d833a03dc044805d000603dc027818500fe01341be815b0512270408480d70722280c051404d974e01cc03d804d030a2e2407180b107220bba026c08706fa01e40268b88810f03dc5d380730036025404384df146d025607b8ba700e601ec0fc801a81230cc41928188810f2e9c5b084d500e601ec1be811b01d2021c08381c4810f03dc5d3807300f62d8407485cb06fa01fc0e284ad14dd01e603a807915dd01fe1db808880f303dc39c405d876e00040278b230006046c02e814300fe038c03c816080ff057c00d4077871e36b2037c01100b1018e6d0801280b3004c1a1405583a2321a018c01100b500a60188016804f00045354013815a004c019802700220072013c0330002004c307801d067a16fc02440138026009c08785cb0066000400b860f16d205bc02c87130c4608ec04c80df02d2063c2e98029097e18340db859d0121009e008803300c605bc0648001004e183c037805515d5018e0198157010e05bc19e801709fe06e409780e5089205441bf82e10b862d143868b2b172e13cc03b814f098e01fc23b403383a600b43078258806304e4020402d809e00047084017805a036c018837102ca00cc008809d002e2954595869103a635aa00bc017014200ce0188165006602fa00bc017032a00b401881650002183c520816d02ed005e018802d0002005c30781e30b0a2bda00bc02d01b60dc40ca816502b6079c0818031012a059401680db071600040318119004e034c69a801680c700c401680db0162032403180ca806300d4018802d0c1d028602780b5067a000401680db0c1e16fa019c2bb005a036c0bb801d0a9a040a016c02d032a000c081832506f600cc01a800102ca0e5c050809d0476004405f82ab0b96033c6d48742814309b40168195006600d400080b50aee29a46798b488013002401a4033804600cc001826d030a00b41ca837b057100ce0b2809d01ae008c05f80f7005a065401883190006040c05c814302ea28141db8a06805b00b405b809c805b031c01680f70062013c05f83310b9600cc1db8163016900ce01680f7009e02fc2e58a6f19660a7405a402d816a05940668033005a032a019c0350002030c1bd80b5018e172c01a80c90142063c0aa803281431bf437f8b971662172c064800104da05945c18bc9019e08f406e80e508fa0282067c0010b1e165413380c90195031e001810281872c9c05f40c18046014205ec18103c102ee6a180c5045902e60ca815d02c901ce02e80bb006a013c0df8073017102ee1cb837b021a01740008d43020606fc05d810503c202f40898b691c2e2a4205ec1bf071e01740648011034608042d080770cae196c598867d1afa163c133823304fe03ca05dc00106f602ec5938112817703f40d181bf00ba350c08180010b962da438687131656188c03b83b90626076c07940b99646040a039c1bd022600fe039803e816f0efc01f40b380de11ea035c06b03a902be3078ad2815b008401a40ab802200d2053cced006902961cf802081470eb408040a189de36d201bc001006d00a626e8028807b0cec01e401d873e007204fc0010181003e00781588137052c601408582c2049c04280be80fb077c0e883a50d22076404d807d020a288c0ca407d855601f204dc1bf1446059203ec691027a01f4081409782ae043c0be813f0616036a048c10f025e12042248de1175e11d2046cb2300b901c603881d4811300c401a4083893a00d201bc03705b1020600a800f01e901fe247802880df0f8c014404180de0084011804107220582020c023008101be01181610046372406c865b0c7612343b280e8809f008c01ac04f16c200d2027c04f006a066c08b814d16461a5427d8196809f013c0cb8035022e0df46f084fb0e2a1af46d28152809f2c8c01a403389ce00a6019812900520204000808c8053000c07f8029019e03dc6e5804e80532c8c041816700de00cc094802905760f04027406f831601ba014c07f01120204014808d83c60912044c0830b2a351438a86f5092a346c052408580fa1d3a019c39f010a0004044803300de04ac0b380cf0716321c03f837f0522070c0cc403386e20e24019808d03060c7c048403387120e7c1b88033012335ec0b3408d81120cf46d0837f055e033c27e80bd02cd022607f837102ce37f40bd40858042020203ec38b0d221a4c59582b280e30aec035807103e6025a038c06b010e2e9c5b6809c80d701ac00181a280d701ac6e58ced013901ae0d683750006068c103809d01ce2c8c2bb8b65013d01460b0809b02c900fe0c28003008200fc05a8085013901060c280e9010a075201fc1851b96068c04280f2800700fc0288041174e000c01a807100fa01ac2bb8a691966031a042c05b053901ae1bd80bf02c2062427f837700d630240ea406b83120dec035407d806a06141db829f01de0584068818880f315dc042403f80a201045d38003067e1d8401f8185006a01e42b88585196602ac03e40858b96071a03ec0bf02c202dc70c811d0cae184c05681311b9d01e601a8be1065e058406b857701e2283a01fc035007e01e42bb832f15c501e601a80bf02c2075405b80d70aee386408e8a190cae03ac30982fb1a3a364c5de80b108d5))) (q (ReplayFast.packedGroup 5 0x3241bf8261072e0b4c0174007847a0dfc0018181000e2a54020400780120dfc00d8035001a001c00a8037047a0e5c1694013803602aa008c01b004e00d2001c003001f006c0534003800601cc01140038006004c016800f002e07440ee801100aa0582008c1df002e006c02b8046801f00b400b815702fa043c5b4870d0d0a2a440b740058046009400d8035000a00c46794005804607b400d803500020094658837b017600142b2857f01fa08540078def1ace150c52b84b713a60482002c01b006a00142c2801101fa007419e812b00b1007600285850022006c01a80fd00c6006c01a80050b0a004407e860f000200ec573401180560014012856500220cfc70381708023006c01a860f004a32c40158005030215940008cb51c0e15fc0458a410a862be405789dd15d62ba402d82270ab22b9c1808afc800b000c012801b006a00146798ced00dd001600d8035004a0004002823b02560e740088c91137a077400d8035000200740ab817d02de05b451f4005803600d401287290aca00045d5806d00d200140da8119086a032424f4025804a006c01a8001009209f401c837f0096000c5938397005e16141658cc7011e05e415f836a809701242a2804b0082183c1cd8686809700ac01240498092012c0098025003600d4025858501260dec047803701fa0004593807101020c242af828c8097012c001837b004a006c01a8397005e16141a38093011e00dc0bc81448097012401280750056005c00d80350002075c1bb82fb0d26012c1ce8011012e01f4042404b803600d4000805f074a374c0ff80de8093006c01a800107060314591822c8083006c01a80010c1e074c1a48ae68047183c011402b803600ac01a403f9b960472012c03f004a010400d80351a8602a4026859516c203a4659857a8083009401f8003002e006c01a800106ee038c2c280f31b9603a459380e100821c3438b8b2b0c4e01dc6c980d30095010600d80351a9a01040544025804a00fc0244025803600d4012803f00ba157c03c807b009e183a03dc05d157501e600d80350b2a016c05485450082160202ec01b006a31bc012405b803600d42ca809f0151002600d8008809f08ec00d803500020dec02d89ed04c607bc5f1404d8536022a01fc01b006a00042c280230c1e293c4df803f043a29143048cc70a8a29b450e857f00820a6c53585ab14ca000c65c80730322299a020c001093a0324091403f949e297c11089be805301945e84023803600d40008a7280430d1c017401b8082006c01081bf00460aec014803f020500a6014804180060082014c01b0119008e01180a5021e006c00181128037) (q (ReplayFast.packedGroup 3 0x2c9c004867f000e02c4062801700520112003c0150006060400d803500022c9c607800d000e0044029800b1752018408c4011803600d40008397002a2c9c004801100060604607800d000e004c16a8ccb093e326452c81188023004c33f8007003600d4000801d00c2006406e8005003600d40008065049e00a4008401d800e001400d80350002048c0908067003201941278b110023016c0084015803600d40008b2700290036011801b006a0004593800d000606040bc400d801a08fc1b38013003600d400a803d060e0cec65e820f0bb2010c00f81ef1ba9005600180bd0286000c0c0812d0409003600d80350002) (ReplayFast.packedGroup 2 0x50002000c0c0801b006a003c00b803301fa01ac02880090222163432b865b166218947288007058611f404182030b4202ca004cdcb0005001600080030302024400283451bc900161cb8004800f000401f8002800b000c0c080010036008401a4001805a00340098005003600d40008397002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20771 : (runProg 6 (evenMask 217) (s20771,get4 s20771 0) p20771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6669 := (m.poolC false [51, 63] [12] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h111 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u125 := (R u111 (R u109 Z2320 109) 111)
  have u77 := (R u111 (R u109 Z2321 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4745 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,(R (R Z7068 u16 16) u80 80),Z958,Z958⟩,Z1828,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z162,Z4967,Z162,Z162⟩,⟨Z1175,(R (R Z7441 u16 16) u80 80),Z1175,Z1175⟩,(R u56 (R u39 Z2033 39) 56),Z3543⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5222 u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1395,Z7733,Z1395,Z1395⟩,Z2446,Z3860⟩,⟨⟨Z565,(R Z5593 u112 112),Z565,Z565⟩,(R u93 Z1532 93),(R (R Z2677 u84 84) u120 120),(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4787 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,(R (R Z7192 u16 16) u80 80),Z997,Z997⟩,Z1850,Z3331⟩,⟨⟨(R Z193 u84 84),(R Z5023 u107 107),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u86 Z1230 86),(R (R Z7461 u16 16) u80 80),(R u86 Z1230 86),(R u86 Z1230 86)⟩,(R (R Z2079 u103 103) u120 120),Z3633⟩,⟨⟨(R Z404 u80 80),(R Z5258 u79 79),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1421,(R u113 Z2515 113),Z3973⟩,⟨⟨Z599,(R Z5712 u112 112),Z599,Z599⟩,(R (R Z1627 u16 16) u24 24),(R u56 (R u39 Z2797 39) 56),(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4843 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R (R Z7342 u24 24) u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1867,Z3417⟩,⟨⟨(R u86 Z283 86),(R (R Z5083 u84 84) u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1322,(R (R Z7486 u16 16) u80 80),Z1322,Z1322⟩,Z2198,Z3680⟩,⟨⟨(R u106 Z489 106),(R Z5354 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1451,(R u113 Z2550 113),Z4050⟩,⟨⟨(R Z695 u16 16),(R (R Z6782 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1657 u80 80),(R (R Z2942 u105 105) u125 125),Z4426⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4916 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1142 86),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z1969,Z3488⟩,⟨⟨Z317,(R Z5132 u107 107),Z317,Z317⟩,⟨Z1356,(R Z7622 u64 64),Z1356,Z1356⟩,(R u60 Z2259 60),Z3761⟩,⟨⟨Z521,Z5521,Z521,Z521⟩,(R u93 Z1485 93),(R u113 Z2603 113),(R Z4128 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6839,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1761,(R u60 Z3055 60),(R Z4569 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4755,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z7073 u16 16) u80 80),Z979,Z979⟩,Z1833,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨Z166,(R Z4973 u107 107),Z166,Z166⟩,⟨Z1181,(R (R Z7445 u16 16) u80 80),Z1181,Z1181⟩,(R u56 (R u39 Z2038 39) 56),Z3579⟩,⟨⟨Z382,(R Z5226 u79 79),Z382,Z382⟩,⟨Z1408,Z7742,Z1408,Z1408⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨⟨Z573,(R Z5603 u112 112),Z573,Z573⟩,(R u29 Z1555 29),(R u113 Z2708 113),(R Z4209 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1004,Z1004⟩,Z1855,Z3339⟩,⟨⟨(R u1 Z201 1),(R Z5059 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1254,Z1254⟩,(R u106 Z2176 106),Z3641⟩,⟨⟨(R u65 Z434 65),(R (R Z5272 u79 79) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1425,(R u113 Z2519 113),(R Z3984 u79 79)⟩,⟨⟨Z606,(R Z5756 u112 112),Z606,Z606⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u56 Z2841 56),Z4369⟩⟩,⟨⟨⟨Z87,(R Z4854 u112 112),Z87,Z87⟩,⟨(R u86 Z1125 86),(R (R Z7405 u16 16) u80 80),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u45 (R u39 Z1873 39) 45),Z3434⟩,⟨⟨(R u86 Z289 86),Z5105,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1330,(R Z7500 u64 64),Z1330,Z1330⟩,Z2209,Z3716⟩,⟨⟨Z497,(R Z5364 u84 84),Z497,Z497⟩,(R (R Z1464 u84 84) u124 124),(R u113 Z2554 113),(R Z4056 u79 79)⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R (R Z6791 u16 16) u80 80),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,(R u49 (R u1 Z1675 1) 49),(R u62 (R u60 Z2957 60) 62),(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4925 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1146 86),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u86 Z1146 86),(R u86 Z1146 86)⟩,(R (R Z1974 u101 101) u110 110),Z3496⟩,⟨⟨Z332,(R Z5143 u112 112),Z332,Z332⟩,⟨Z1370,(R (R Z7651 u24 24) u64 64),Z1370,Z1370⟩,(R u106 Z2283 106),Z3765⟩,⟨⟨Z529,(R Z5527 u112 112),Z529,Z529⟩,(R u93 Z1493 93),(R u113 Z2614 113),Z4139⟩,⟨⟨Z907,(R Z6847 u64 64),Z907,Z907⟩,(R (R Z1813 u103 103) u107 107),(R u60 Z3066 60),(R Z4601 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4768 u79 79) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R (R Z7077 u16 16) u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,Z1837,Z3317⟩,⟨⟨Z178,(R Z4985 u107 107),Z178,Z178⟩,⟨Z1187,(R (R Z7450 u16 16) u80 80),Z1187,Z1187⟩,(R u56 Z2044 56),Z3614⟩,⟨⟨Z389,(R Z5237 u79 79),Z389,Z389⟩,⟨Z1412,Z7776,Z1412,Z1412⟩,(R u113 Z2507 113),Z3875⟩,⟨⟨Z580,(R (R Z5638 u107 107) u112 112),Z580,Z580⟩,(R u29 Z1567 29),(R u62 (R u56 Z2736 56) 62),(R Z4219 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4821 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1014 u24 24),(R (R Z7296 u16 16) u80 80),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1859,Z3359⟩,⟨⟨Z247,(R Z5063 u79 79),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3649⟩,⟨⟨Z459,(R Z5327 u84 84),Z459,Z459⟩,(R u60 Z1429 60),(R u49 Z2526 49),Z4006⟩,⟨⟨(R Z614 u80 80),(R (R Z6309 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1643,(R (R u56 Z2861 56) u64 64),(R Z4397 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4871 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1132 86),(R (R Z7412 u16 16) u80 80),(R u86 Z1132 86),(R u86 Z1132 86)⟩,Z1937,Z3456⟩,⟨⟨Z295,Z5115,Z295,Z295⟩,⟨Z1341,(R Z7509 u24 24),Z1341,Z1341⟩,(R Z2214 u47 47),Z3733⟩,⟨⟨(R u106 Z501 106),(R (R Z5385 u84 84) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u29 Z1470 29),(R u49 Z2576 49),(R Z4099 u107 107)⟩,⟨⟨(R Z750 u47 47),(R Z6806 u24 24),(R Z750 u47 47),(R Z750 u47 47)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2994 u124 124) u126 126),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4932 u79 79) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1161,Z1161⟩,(R u39 Z1987 39),Z3506⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5178 u107 107) u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1383,(R Z7663 u24 24),Z1383,Z1383⟩,(R u45 Z2306 45),Z3823⟩,⟨⟨Z541,(R Z5537 u112 112),Z541,Z541⟩,(R u62 (R u29 Z1504 29) 62),Z2628,Z4147⟩,⟨⟨(R Z933 u84 84),(R Z6855 u64 64),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1818,(R (R u60 Z3073 60) u64 64),(R (R Z4675 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4773 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R Z7112 u24 24),Z988,Z988⟩,Z1845,Z3323⟩,⟨⟨Z189,(R Z4997 u112 112),Z189,Z189⟩,⟨Z1196,(R (R Z7454 u16 16) u80 80),Z1196,Z1196⟩,(R u56 Z2049 56),Z3618⟩,⟨⟨(R Z400 u80 80),(R Z5247 u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u60 Z1417 60),(R u113 Z2511 113),Z3879⟩,⟨⟨(R Z590 u16 16),(R Z5667 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u93 Z1590 93),(R u86 Z2779 86),(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4832 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1065 u22 22),(R (R Z7301 u16 16) u80 80),(R Z1065 u22 22),(R Z1065 u22 22)⟩,Z1863,Z3393⟩,⟨⟨(R Z270 u22 22),(R Z5074 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1304,(R (R Z7481 u16 16) u80 80),Z1304,Z1304⟩,(R (R u106 (R Z2187 u105 105) 106) u110 110),Z3671⟩,⟨⟨Z471,(R Z5341 u84 84),Z471,Z471⟩,(R u60 Z1433 60),(R u49 Z2530 49),(R Z4028 u107 107)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1653 u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4908,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1136 86),(R (R Z7417 u16 16) u80 80),(R u86 Z1136 86),(R u86 Z1136 86)⟩,Z1946,Z3463⟩,⟨⟨(R u39 Z309 39),(R Z5122 u112 112),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1349,(R Z7571 u24 24),Z1349,Z1349⟩,(R u60 Z2248 60),Z3756⟩,⟨⟨Z506,Z5511,Z506,Z506⟩,(R u29 Z1475 29),(R u49 Z2589 49),(R Z4122 u79 79)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6825 u24 24),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1737 u42 42),(R u127 Z3038 127),(R Z4535 u112 112)⟩⟩,⟨⟨⟨Z153,(R Z4942 u84 84),Z153,Z153⟩,⟨(R Z1171 u24 24),(R (R Z7436 u16 16) u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R u39 Z2001 39) u47 47),Z3536⟩,⟨⟨Z354,(R (R Z5197 u79 79) u84 84),Z354,Z354⟩,⟨Z1388,(R (R Z7681 u24 24) u64 64),Z1388,Z1388⟩,(R u45 Z2333 45),Z3840⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z5553 u107 107),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,(R u93 Z1527 93),(R u56 Z2647 56),(R Z4169 u112 112)⟩,⟨⟨Z943,(R (R Z6940 u16 16) u80 80),Z943,Z943⟩,Z1824,(R (R u60 Z3078 60) u64 64),Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4746 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (R Z7069 u16 16) u80 80),Z959,Z959⟩,Z1830,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z163,Z4968,Z163,Z163⟩,⟨Z1177,(R (R Z7442 u16 16) u80 80),Z1177,Z1177⟩,(R u39 Z2034 39),Z3566⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5223 u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1401,Z7734,Z1401,Z1401⟩,(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨⟨Z567,Z5598,Z567,Z567⟩,(R u93 (R u86 Z1534 86) 93),(R (R Z2678 u84 84) u124 124),(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4789 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R (R Z7196 u16 16) u80 80),Z998,Z998⟩,Z1851,Z3333⟩,⟨⟨Z194,(R Z5024 u112 112),Z194,Z194⟩,⟨Z1235,(R (R Z7462 u16 16) u80 80),Z1235,Z1235⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3635⟩,⟨⟨(R Z405 u80 80),(R Z5259 u79 79),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u60 Z1422 60),(R u113 Z2516 113),Z3979⟩,⟨⟨Z600,(R Z5719 u107 107),Z600,Z600⟩,(R (R Z1628 u24 24) u64 64),(R u127 Z2828 127),(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4844 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1868,Z3422⟩,⟨⟨(R u86 Z285 86),Z5102,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1323,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1323,Z1323⟩,Z2199,Z3682⟩,⟨⟨Z491,(R (R Z5357 u84 84) u107 107),Z491,Z491⟩,(R (R Z1461 u84 84) u124 124),(R u113 Z2551 113),Z4052⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z6783 u16 16) u80 80),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R Z1658 u80 80),Z2946,Z4429⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4921 u79 79) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1143 86),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u86 Z1143 86),(R u86 Z1143 86)⟩,(R (R Z1971 u101 101) u110 110),Z3489⟩,⟨⟨(R u39 Z318 39),(R Z5133 u112 112),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1358,(R Z7637 u24 24),Z1358,Z1358⟩,Z2260,Z3762⟩,⟨⟨Z522,Z5522,Z522,Z522⟩,(R u93 Z1486 93),(R u113 Z2604 113),Z4135⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6840,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u39 Z1770 39),(R u60 Z3056 60),(R Z4571 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R (R Z7074 u16 16) u80 80),Z980,Z980⟩,Z1834,(R u127 Z3246 127)⟩,⟨⟨Z167,(R Z4974 u112 112),Z167,Z167⟩,⟨Z1182,(R (R Z7446 u16 16) u80 80),Z1182,Z1182⟩,(R u39 Z2039 39),Z3589⟩,⟨⟨Z383,(R (R Z5229 u79 79) u107 107),Z383,Z383⟩,⟨Z1409,Z7748,Z1409,Z1409⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨⟨Z574,(R Z5612 u112 112),Z574,Z574⟩,(R u29 Z1556 29),(R u113 Z2714 113),(R Z4210 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z7254,Z1005,Z1005⟩,Z1856,Z3351⟩,⟨⟨(R u65 Z221 65),(R Z5060 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u106 Z2177 106),Z3642⟩,⟨⟨(R u65 Z440 65),(R (R Z5279 u79 79) u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u60 Z1426 60),(R u113 Z2521 113),(R Z3986 u84 84)⟩,⟨⟨Z611,(R (R Z5774 u107 107) u112 112),Z611,Z611⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u56 Z2843 56),Z4374⟩⟩,⟨⟨⟨Z88,(R Z4862 u107 107),Z88,Z88⟩,⟨(R u86 Z1127 86),(R (R Z7409 u16 16) u80 80),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u45 (R u39 Z1885 39) 45),Z3451⟩,⟨⟨(R u86 Z290 86),Z5106,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1335,(R Z7505 u24 24),Z1335,Z1335⟩,(R Z2210 u47 47),Z3718⟩,⟨⟨(R u106 Z498 106),(R (R Z5367 u84 84) u107 107),(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1465 u84 84) u124 124),(R u113 Z2555 113),Z4065⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u49 (R u1 Z1678 1) 49),(R u62 (R u60 Z2959 60) 62),(R Z4451 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4926 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1147 86),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R (R Z1975 u101 101) u110 110),Z3498⟩,⟨⟨(R Z347 u79 79),(R Z5152 u112 112),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1374,(R (R Z7659 u24 24) u64 64),Z1374,Z1374⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3767⟩,⟨⟨Z530,Z5532,Z530,Z530⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2615 113),Z4142⟩,⟨⟨(R Z908 u22 22),Z6848,(R Z908 u22 22),(R Z908 u22 22)⟩,(R Z1814 u103 103),(R u60 Z3067 60),(R Z4602 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4770 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),(R (R Z7078 u16 16) u80 80),(R Z984 u84 84),(R Z984 u84 84)⟩,Z1838,Z3318⟩,⟨⟨Z180,(R Z4986 u112 112),Z180,Z180⟩,⟨Z1192,(R (R Z7451 u16 16) u80 80),Z1192,Z1192⟩,Z2045,Z3615⟩,⟨⟨Z391,(R Z5238 u79 79),Z391,Z391⟩,⟨Z1413,(R Z7786 u64 64),Z1413,Z1413⟩,(R u113 Z2508 113),Z3876⟩,⟨⟨Z581,Z5654,Z581,Z581⟩,(R u93 Z1580 93),(R u62 (R u56 Z2745 56) 62),(R (R Z4231 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z7298 u16 16) u80 80),Z1042,Z1042⟩,Z1860,Z3372⟩,⟨⟨Z249,(R Z5064 u79 79),Z249,Z249⟩,⟨(R u93 Z1287 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R u106 (R Z2184 u105 105) 106) u110 110),Z3651⟩,⟨⟨Z460,(R Z5328 u84 84),Z460,Z460⟩,Z1430,(R u49 Z2527 49),Z4008⟩,⟨⟨Z615,(R (R Z6321 u16 16) u80 80),Z615,Z615⟩,Z1645,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4398 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4889 u107 107) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1133 86),(R (R Z7414 u16 16) u80 80),(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z1940,Z3458⟩,⟨⟨Z300,Z5116,Z300,Z300⟩,⟨Z1344,(R (R Z7511 u24 24) u64 64),Z1344,Z1344⟩,(R Z2215 u47 47),Z3735⟩,⟨⟨Z502,(R (R (R Z5403 u84 84) u107 107) u112 112),Z502,Z502⟩,(R u29 Z1471 29),(R u49 Z2578 49),(R Z4100 u107 107)⟩,⟨⟨Z830,(R Z6817 u64 64),Z830,Z830⟩,Z1712,Z2999,Z4513⟩⟩,⟨⟨⟨Z139,(R Z4939 u84 84),Z139,Z139⟩,⟨Z1167,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1167,Z1167⟩,(R u39 Z1996 39),Z3510⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z5194 u79 79) u84 84),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1384,(R Z7665 u24 24),Z1384,Z1384⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3827⟩,⟨⟨Z546,Z5542,Z546,Z546⟩,(R u29 Z1506 29),(R u60 (R u56 Z2633 56) 60),Z4148⟩,⟨⟨Z936,Z6857,Z936,Z936⟩,Z1820,(R (R u60 Z3074 60) u64 64),(R (R Z4676 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4775 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,(R Z7151 u64 64),Z991,Z991⟩,Z1847,Z3325⟩,⟨⟨(R Z190 u84 84),(R Z5006 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1198,(R (R Z7455 u16 16) u80 80),Z1198,Z1198⟩,(R u56 Z2050 56),Z3619⟩,⟨⟨(R Z401 u80 80),(R Z5249 u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1418,(R u113 Z2512 113),Z3881⟩,⟨⟨(R Z591 u16 16),(R Z5674 u107 107),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u127 (R u93 Z1592 93) 127),(R (R Z2781 u120 120) u126 126),(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4833 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R (R Z7305 u16 16) u80 80),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,Z1864,Z3395⟩,⟨⟨(R u86 Z276 86),(R Z5075 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1307,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1307,Z1307⟩,Z2191,Z3672⟩,⟨⟨Z476,(R (R Z5347 u84 84) u112 112),Z476,Z476⟩,Z1440,(R u49 Z2531 49),(R Z4030 u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6779 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1654,(R u49 Z2901 49),(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4909,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1137 86),(R (R Z7421 u16 16) u80 80),(R u86 Z1137 86),(R u86 Z1137 86)⟩,Z1948,Z3464⟩,⟨⟨(R u39 Z310 39),Z5127,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1353,(R Z7572 u24 24),Z1353,Z1353⟩,Z2249,Z3758⟩,⟨⟨Z512,Z5512,Z512,Z512⟩,(R u29 Z1477 29),(R u49 Z2590 49),(R Z4123 u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6826 u24 24),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u106 Z1749 106),(R u127 Z3043 127),(R Z4536 u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z4946 u84 84) u107 107),Z158,Z158⟩,⟨(R Z1172 u24 24),(R (R Z7437 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R u39 Z2002 39) u47 47),Z3538⟩,⟨⟨Z357,(R (R Z5198 u79 79) u84 84),Z357,Z357⟩,⟨Z1390,(R Z7683 u24 24),Z1390,Z1390⟩,(R u62 (R u45 Z2337 45) 62),Z3854⟩,⟨⟨(R Z562 u107 107),(R Z5554 u112 112),(R Z562 u107 107),(R Z562 u107 107)⟩,(R u93 (R u86 Z1528 86) 93),(R u60 Z2648 60),(R Z4171 u112 112)⟩,⟨⟨Z945,(R (R Z6944 u16 16) u80 80),Z945,Z945⟩,Z1825,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4751 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R (R Z7070 u16 16) u24 24) u80 80),Z960,Z960⟩,Z1831,(R u127 Z3242 127)⟩,⟨⟨Z164,Z4969,Z164,Z164⟩,⟨Z1179,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1179,Z1179⟩,(R u39 Z2035 39),Z3572⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5224 u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1406,Z7735,Z1406,Z1406⟩,(R (R Z2457 u16 16) u47 47),Z3863⟩,⟨⟨Z568,Z5599,Z568,Z568⟩,Z1553,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4790 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R (R Z7197 u16 16) u80 80),Z999,Z999⟩,Z1852,Z3335⟩,⟨⟨(R u1 Z195 1),(R (R Z5042 u107 107) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1241 86),(R (R Z7464 u16 16) u80 80),(R u86 Z1241 86),(R u86 Z1241 86)⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3637⟩,⟨⟨(R u1 Z408 1),(R (R Z5262 u79 79) u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u60 Z1423 60),(R u113 Z2517 113),(R Z3982 u79 79)⟩,⟨⟨Z601,(R Z5720 u112 112),Z601,Z601⟩,(R (R Z1629 u16 16) u64 64),(R u127 Z2831 127),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4850,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z1869,Z3427⟩,⟨⟨(R u86 Z287 86),Z5103,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1327,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1327,Z1327⟩,Z2203,Z3684⟩,⟨⟨(R u106 Z495 106),(R (R Z5358 u84 84) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1462 u124 124),(R u113 Z2552 113),(R Z4053 u79 79)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R (R Z6784 u16 16) u80 80),(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,Z1659,(R u62 (R u60 Z2947 60) 62),(R Z4446 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4923 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1144 86),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u86 Z1144 86),(R u86 Z1144 86)⟩,(R (R Z1972 u101 101) u110 110),Z3493⟩,⟨⟨(R u39 Z320 39),Z5139,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1360,(R Z7640 u24 24),Z1360,Z1360⟩,(R u60 Z2261 60),Z3763⟩,⟨⟨Z524,Z5523,Z524,Z524⟩,(R u93 Z1489 93),(R u113 Z2605 113),Z4136⟩,⟨⟨Z883,Z6841,Z883,Z883⟩,Z1789,(R u60 Z3060 60),(R Z4572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4762 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,(R (R Z7075 u16 16) u80 80),Z981,Z981⟩,Z1835,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z172,Z4980,Z172,Z172⟩,⟨Z1184,(R (R Z7447 u16 16) u80 80),Z1184,Z1184⟩,(R u56 (R u39 Z2040 39) 56),Z3591⟩,⟨⟨Z385,(R (R Z5230 u79 79) u112 112),Z385,Z385⟩,⟨Z1410,(R Z7758 u64 64),Z1410,Z1410⟩,(R u49 Z2505 49),Z3873⟩,⟨⟨Z575,(R Z5619 u107 107),Z575,Z575⟩,(R u29 Z1564 29),(R (R Z2731 u101 101) u125 125),(R Z4211 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4815,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z7294 u16 16) u80 80),Z1009,Z1009⟩,Z1857,Z3352⟩,⟨⟨(R u65 Z232 65),(R Z5061 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1273 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1273 29),(R u29 Z1273 29)⟩,(R u106 Z2178 106),Z3644⟩,⟨⟨(R u65 Z446 65),(R (R Z5280 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1427,(R u49 Z2523 49),Z3996⟩,⟨⟨(R Z612 u80 80),(R (R Z5802 u107 107) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1637,(R u56 Z2846 56),Z4378⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4863 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1128 86),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z1924,Z3452⟩,⟨⟨(R u86 Z292 86),(R Z5109 u107 107),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1336,(R Z7506 u24 24),Z1336,Z1336⟩,(R Z2211 u47 47),Z3719⟩,⟨⟨Z499,(R (R Z5368 u84 84) u112 112),Z499,Z499⟩,(R u29 Z1468 29),(R u113 Z2557 113),Z4073⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z6794 u24 24),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R u49 (R u1 Z1679 1) 49),(R u62 Z2964 62),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4928 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1148,Z1148⟩,(R u39 Z1983 39),Z3500⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z5159 u107 107),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1381,(R Z7661 u24 24),Z1381,Z1381⟩,(R u45 Z2298 45),Z3773⟩,⟨⟨Z531,Z5533,Z531,Z531⟩,(R u29 Z1501 29),(R u113 Z2616 113),Z4143⟩,⟨⟨(R u86 Z926 86),Z6849,(R u86 Z926 86),(R u86 Z926 86)⟩,(R Z1815 u107 107),(R u60 Z3068 60),(R Z4603 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4771 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),(R (R Z7080 u16 16) u80 80),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1839,Z3319⟩,⟨⟨Z185,Z4991,Z185,Z185⟩,⟨Z1193,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1193,Z1193⟩,(R u56 Z2046 56),Z3616⟩,⟨⟨Z392,(R (R Z5241 u79 79) u107 107),Z392,Z392⟩,⟨Z1414,(R Z7811 u64 64),Z1414,Z1414⟩,(R u113 Z2509 113),Z3877⟩,⟨⟨Z585,(R Z5657 u107 107),Z585,Z585⟩,(R u93 Z1581 93),(R u62 (R u56 Z2748 56) 62),(R (R Z4232 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z1861,Z3373⟩,⟨⟨Z258,(R (R Z5067 u79 79) u107 107),Z258,Z258⟩,⟨(R u93 Z1292 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u106 (R Z2185 u105 105) 106) u110 110),Z3654⟩,⟨⟨Z465,(R Z5329 u84 84),Z465,Z465⟩,(R u60 Z1431 60),(R u49 Z2528 49),Z4014⟩,⟨⟨(R Z616 u80 80),(R Z6669 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1647,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4904 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1134 86),(R (R Z7415 u16 16) u80 80),(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z1943,Z3460⟩,⟨⟨Z305,Z5118,Z305,Z305⟩,⟨Z1347,(R Z7556 u64 64),Z1347,Z1347⟩,Z2242,Z3737⟩,⟨⟨(R u106 Z503 106),Z5509,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1473 29),(R u49 Z2579 49),(R Z4103 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6822 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1735,(R u60 Z3002 60),Z4517⟩⟩,⟨⟨⟨Z141,(R Z4940 u84 84),Z141,Z141⟩,⟨(R Z1169 u24 24),(R (R Z7434 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R u39 Z1998 39) u47 47),Z3512⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5195 u79 79) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1385,(R Z7674 u24 24),Z1385,Z1385⟩,(R u45 Z2331 45),Z3829⟩,⟨⟨(R Z559 u79 79),(R Z5545 u107 107),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u62 (R u29 Z1507 29) 62),(R u60 (R u56 Z2645 56) 60),(R Z4166 u107 107)⟩,⟨⟨Z941,Z6863,Z941,Z941⟩,Z1821,(R (R u60 Z3075 60) u64 64),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4778 u79 79) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R (R (R Z7190 u16 16) u24 24) u80 80),Z992,Z992⟩,Z1848,Z3327⟩,⟨⟨(R Z191 u84 84),(R Z5007 u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1200,(R (R Z7459 u16 16) u80 80),Z1200,Z1200⟩,Z2069,Z3620⟩,⟨⟨Z402,(R (R Z5252 u79 79) u107 107),Z402,Z402⟩,Z1419,(R u113 Z2513 113),Z3923⟩,⟨⟨Z593,(R Z5675 u112 112),Z593,Z593⟩,(R u127 (R u93 Z1594 93) 127),Z2787,(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4838,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,Z1865,Z3399⟩,⟨⟨Z277,(R Z5076 u84 84),Z277,Z277⟩,⟨Z1317,(R (R Z7484 u16 16) u80 80),Z1317,Z1317⟩,Z2192,Z3675⟩,⟨⟨(R Z483 u42 42),(R Z5352 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1442,(R u49 Z2532 49),(R Z4031 u112 112)⟩,⟨⟨Z671,(R (R Z6780 u16 16) u80 80),Z671,Z671⟩,(R Z1655 u80 80),(R Z2916 u61 61),Z4422⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4912,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1139 86),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u86 Z1139 86),(R u86 Z1139 86)⟩,Z1962,Z3465⟩,⟨⟨Z314,Z5128,Z314,Z314⟩,⟨Z1354,(R Z7575 u24 24),Z1354,Z1354⟩,(R u60 Z2250 60),Z3759⟩,⟨⟨Z518,(R Z5515 u107 107),Z518,Z518⟩,(R (R u29 Z1483 29) u61 61),(R u49 Z2591 49),(R Z4124 u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6828 u24 24) u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1750,(R (R Z3049 u107 107) u124 124),Z4556⟩⟩,⟨⟨⟨Z160,(R (R Z4947 u84 84) u112 112),Z160,Z160⟩,⟨(R Z1173 u24 24),(R (R Z7438 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2030,Z3540⟩,⟨⟨Z360,(R (R (R Z5202 u79 79) u84 84) u107 107),Z360,Z360⟩,⟨Z1391,(R (R Z7687 u24 24) u64 64),Z1391,Z1391⟩,(R u45 Z2338 45),Z3858⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R (R Z5572 u107 107) u112 112),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R u93 Z1529 93),(R (R Z2675 u120 120) u124 124),(R Z4172 u112 112)⟩,⟨⟨Z955,(R (R (R Z6945 u16 16) u64 64) u80 80),Z955,Z955⟩,Z1826,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R Z7071 u16 16) u80 80),Z962,Z962⟩,Z1832,(R u127 (R u111 Z3243 111) 127)⟩,⟨⟨Z165,Z4970,Z165,Z165⟩,⟨Z1180,(R (R Z7444 u16 16) u80 80),Z1180,Z1180⟩,(R u56 (R u39 Z2036 39) 56),Z3575⟩,⟨⟨Z380,(R Z5225 u79 79),Z380,Z380⟩,⟨Z1407,(R Z7740 u64 64),Z1407,Z1407⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨⟨Z569,(R Z5602 u107 107),Z569,Z569⟩,(R u29 Z1554 29),(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4794 u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R (R Z7200 u16 16) u80 80),Z1003,Z1003⟩,Z1854,Z3337⟩,⟨⟨(R u1 Z200 1),(R (R Z5057 u79 79) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z7466 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R (R Z2082 u112 112) u120 120),Z3639⟩,⟨⟨(R u1 Z421 1),(R (R Z5263 u79 79) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1424,(R u113 Z2518 113),(R Z3983 u79 79)⟩,⟨⟨Z605,(R (R Z5738 u107 107) u112 112),Z605,Z605⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4853 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1124 86),(R (R Z7400 u16 16) u80 80),(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z1870,Z3433⟩,⟨⟨Z288,Z5104,Z288,Z288⟩,⟨Z1329,(R Z7489 u24 24),Z1329,Z1329⟩,Z2204,Z3688⟩,⟨⟨Z496,(R Z5363 u84 84),Z496,Z496⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2553 113),(R Z4055 u79 79)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R (R Z6787 u16 16) u80 80),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R u49 (R u1 Z1669 1) 49),(R u62 Z2953 62),(R Z4449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4924 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1145 86),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u86 Z1145 86),(R u86 Z1145 86)⟩,(R Z1973 u101 101),Z3495⟩,⟨⟨Z329,(R Z5142 u107 107),Z329,Z329⟩,⟨Z1368,(R (R Z7642 u24 24) u64 64),Z1368,Z1368⟩,(R u60 Z2262 60),Z3764⟩,⟨⟨Z525,(R Z5526 u107 107),Z525,Z525⟩,(R u93 Z1490 93),(R u113 Z2613 113),Z4138⟩,⟨⟨(R Z906 u22 22),Z6842,(R Z906 u22 22),(R Z906 u22 22)⟩,(R (R Z1812 u103 103) u107 107),(R u60 Z3061 60),(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4763 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R (R Z7076 u16 16) u80 80),Z982,Z982⟩,Z1836,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩,⟨⟨Z174,Z4982,Z174,Z174⟩,⟨Z1186,(R (R Z7448 u16 16) u80 80),Z1186,Z1186⟩,(R u56 Z2042 56),Z3613⟩,⟨⟨Z386,(R Z5236 u79 79),Z386,Z386⟩,⟨Z1411,Z7770,Z1411,Z1411⟩,(R u113 Z2506 113),Z3874⟩,⟨⟨Z579,(R Z5620 u112 112),Z579,Z579⟩,(R u29 Z1565 29),Z2734,(R Z4217 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4820 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1011 u24 24),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1858,Z3357⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z5062 u79 79),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u93 Z1281 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2182 106),Z3647⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R (R Z5298 u79 79) u107 107) u112 112),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,(R u60 Z1428 60),(R u49 Z2525 49),Z3998⟩,⟨⟨(R Z613 u80 80),(R (R Z6173 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1639,(R u56 Z2852 56),Z4385⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4870 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1131 86),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z1936,Z3455⟩,⟨⟨(R u86 Z293 86),(R Z5110 u112 112),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1337,(R Z7508 u24 24),Z1337,Z1337⟩,(R Z2212 u47 47),Z3724⟩,⟨⟨(R u106 Z500 106),(R (R Z5377 u84 84) u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u29 Z1469 29),(R u113 Z2558 113),Z4088⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z6805 u64 64),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R u113 (R u65 Z1695 65) 113),(R u106 Z2982 106),(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4931 u79 79) u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1160,Z1160⟩,(R u39 Z1984 39),Z3505⟩,⟨⟨(R Z349 u103 103),(R Z5160 u112 112),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1382,(R Z7662 u24 24),Z1382,Z1382⟩,(R u45 Z2299 45),Z3774⟩,⟨⟨Z536,(R Z5536 u107 107),Z536,Z536⟩,(R u29 Z1503 29),(R u113 Z2617 113),Z4146⟩,⟨⟨(R u86 Z927 86),Z6850,(R u86 Z927 86),(R u86 Z927 86)⟩,(R (R Z1817 u103 103) u107 107),(R u60 Z3072 60),(R Z4604 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4772 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1844,Z3320⟩,⟨⟨(R Z188 u84 84),Z4993,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1195,(R (R Z7453 u16 16) u80 80),Z1195,Z1195⟩,(R u56 Z2047 56),Z3617⟩,⟨⟨Z398,(R (R Z5242 u79 79) u112 112),Z398,Z398⟩,⟨Z1415,(R Z7839 u64 64),Z1415,Z1415⟩,(R u113 Z2510 113),Z3878⟩,⟨⟨(R Z588 u16 16),(R Z5658 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u127 (R u93 Z1583 93) 127),(R u86 Z2770 86),(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1862,Z3375⟩,⟨⟨Z262,(R (R Z5068 u79 79) u112 112),Z262,Z262⟩,⟨(R u93 Z1293 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 (R Z2186 u105 105) 106),Z3656⟩,⟨⟨Z470,(R (R Z5335 u84 84) u112 112),Z470,Z470⟩,(R u60 Z1432 60),(R u49 Z2529 49),(R Z4025 u107 107)⟩,⟨⟨(R Z617 u80 80),(R (R Z6733 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1650,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4907,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1135 86),(R (R Z7416 u16 16) u80 80),(R u86 Z1135 86),(R u86 Z1135 86)⟩,Z1945,Z3462⟩,⟨⟨Z308,(R Z5121 u107 107),Z308,Z308⟩,⟨Z1348,(R Z7567 u24 24),Z1348,Z1348⟩,Z2247,Z3739⟩,⟨⟨(R u106 Z504 106),Z5510,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u29 Z1474 29),(R u49 Z2588 49),(R Z4104 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6823 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1736 u42 42),(R u60 Z3009 60),(R Z4533 u112 112)⟩⟩,⟨⟨⟨Z146,(R Z4941 u84 84),Z146,Z146⟩,⟨(R Z1170 u24 24),(R (R Z7435 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R u39 Z1999 39) u47 47),Z3517⟩,⟨⟨Z353,(R (R Z5196 u79 79) u84 84),Z353,Z353⟩,⟨Z1386,(R (R Z7677 u24 24) u64 64),Z1386,Z1386⟩,(R u62 (R u45 Z2332 45) 62),Z3830⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z5546 u112 112),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R u62 (R u29 Z1510 29) 62),(R u60 (R u56 Z2646 56) 60),(R Z4168 u107 107)⟩,⟨⟨Z942,(R Z6873 u64 64),Z942,Z942⟩,Z1822,(R (R u60 Z3077 60) u64 64),(R Z4734 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4779 u79 79) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R (R Z7191 u16 16) u80 80),Z993,Z993⟩,Z1849,Z3328⟩,⟨⟨(R Z192 u84 84),(R Z5016 u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u86 Z1229 86),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3632⟩,⟨⟨(R Z403 u80 80),(R (R Z5253 u79 79) u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u60 Z1420 60),(R u113 Z2514 113),Z3938⟩,⟨⟨Z594,(R (R Z5693 u107 107) u112 112),Z594,Z594⟩,Z1606,(R u56 Z2794 56),(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z7332 u24 24),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,Z1866,Z3412⟩,⟨⟨(R u86 Z281 86),(R Z5079 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1321,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1321,Z1321⟩,Z2197,Z3677⟩,⟨⟨Z488,(R Z5353 u84 84),Z488,Z488⟩,Z1445,(R u113 Z2549 113),(R Z4032 u112 112)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1656 u80 80),(R u113 Z2928 113),Z4425⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4915 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1140 86),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z1963,Z3467⟩,⟨⟨(R u39 Z315 39),Z5129,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1355,(R (R Z7577 u24 24) u64 64),Z1355,Z1355⟩,(R u60 Z2252 60),Z3760⟩,⟨⟨Z519,(R Z5516 u112 112),Z519,Z519⟩,(R u93 Z1484 93),(R u113 Z2602 113),(R Z4126 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6833,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u106 Z1753 106),(R u60 Z3054 60),(R Z4568 u107 107)⟩⟩,⟨⟨⟨Z161,Z4966,Z161,Z161⟩,⟨Z1174,(R (R Z7439 u16 16) u80 80),Z1174,Z1174⟩,(R u39 Z2032 39),Z3542⟩,⟨⟨Z366,(R (R (R Z5203 u79 79) u84 84) u112 112),Z366,Z366⟩,⟨Z1394,(R Z7722 u64 64),Z1394,Z1394⟩,(R u62 (R u45 Z2339 45) 62),Z3859⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z5589,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R u93 (R u86 Z1531 86) 93),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4191 u79 79) u84 84)⟩,⟨⟨Z957,(R (R Z7053 u16 16) u80 80),Z957,Z957⟩,Z1827,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20771 ok20771)
