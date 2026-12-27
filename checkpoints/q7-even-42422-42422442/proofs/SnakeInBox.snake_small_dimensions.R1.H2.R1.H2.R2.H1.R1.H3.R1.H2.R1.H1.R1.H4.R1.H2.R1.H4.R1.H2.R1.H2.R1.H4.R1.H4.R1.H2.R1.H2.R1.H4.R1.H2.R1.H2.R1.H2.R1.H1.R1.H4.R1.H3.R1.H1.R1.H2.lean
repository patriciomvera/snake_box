import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s36429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 1080956277062172688) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192721) (lf 7896071253637961613364) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 1071986464089030764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13355901063) (lf 105564055535632) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 9150341752166807830558) (lf 131403384938639) (lf 131403384938639)) (node (lf 778333) (lf 117661971955796) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 7674584201973245181964) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161191059) (lf 810742495423397932) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9297942731852075089960) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892515) (lf 747682759690207244) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 7674593213570546450452) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10671546511) (lf 954868679756480547) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 136350985551916) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 1130511269615927332) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 1153035864822644772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 954858784151683088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5704933397) (lf 8855401024664405458996) (lf 5704933397) (lf 5704933397)) (node (lf 16577896691) (lf 8559928836122088685576) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 136352529055760) (lf 1006739467) (lf 1006739467)) (node (lf 131954281660584) (lf 8855220868584682405918) (lf 131954281660584) (lf 131954281660584)) (node (lf 8389402717) (lf 8855401042256591503444) (lf 8389402717) (lf 8389402717)) (node (lf 8121147497) (lf 6124994650483552600078) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136283269) (lf 1135014320024813612) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705077) (lf 138549740404776) (lf 8120705077) (lf 8120705077)) (node (lf 7852564517) (lf 738675560569667598) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 7231862349700968775702) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 891803996086911014) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211577) (lf 8781541983078813581350) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 1080963973643681808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098999269653250196) (lf 136351656640566) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 7231871349203642138632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94567463469188) (lf 954849988058832926) (lf 94567463469188) (lf 94567463469188)) (node (lf 29140480991253) (lf 9150449838557864919070) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054815) (lf 1130480481410842632) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 7305658328797149446158) (lf 2072827) (lf 2072827))) (node (node (lf 10671546503) (lf 1080971124630487086) (lf 10671546503) (lf 10671546503)) (node (lf 2056381) (lf 7822203208151649861676) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 1130493676355878932) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8781541974282720559126) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 1008923975214694486) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 7896071250339426730030) (lf 14430036103) (lf 14430036103)) (node (lf 16980484325) (lf 1044942876092203076) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 9076897053841562697766) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1080980466318344208) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 131954281152576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513076) (lf 9076861008551869251592) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319574676) (lf 8855446048566051340318) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 843877) (lf 1130531058946473992) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 8781587005880947834894) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10067542152) (lf 1135006070465912884) (lf 10067542152) (lf 10067542152)) (node (lf 8389140541) (lf 7896026213243641315372) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 1153012775078117412) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 1135043453861691459) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137633420) (lf 9150548926545760272430) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194287) (lf 1130537660177088582) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 9076861042636729712710) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3309923) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 810742494416699408) (lf 57727112224777) (lf 57727112224777)) (node (lf 1974481) (lf 116560312827956) (lf 1974481) (lf 1974481)) (node (lf 16175194321) (lf 1108015261108060268) (lf 16175194321) (lf 16175194321))) (node (node (lf 22541129293831) (lf 1597456) (lf 22541129293831) (lf 22541129293831)) (node (lf 16174669997) (lf 94568603549726) (lf 16174669997) (lf 16174669997)) (node (lf 1827037) (lf 138552693194836) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 1153011673955860492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 954857684640038947) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 8855247895680004816936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990851) (lf 1044920335097200652) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8855392013067104190508) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 1130517866685792292) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375405) (lf 1153051257985663012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 7181033515) (lf 1135002771930857488) (lf 7181033515) (lf 7181033515)) (node (lf 64327135043605) (lf 9150666023434607001652) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7305577260705321746440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 756694358199435294) (lf 11476770955) (lf 11476770955)) (node (lf 3691405331) (lf 7822230222052832739358) (lf 3691405331) (lf 3691405331)) (node (lf 1024093) (lf 9150593983432754987092) (lf 1024093) (lf 1024093)) (node (lf 8121131113) (lf 8559964868217642598414) (lf 8121131113) (lf 8121131113))) (node (node (lf 47830836371475) (lf 819750800632234030) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405189058732671028) (lf 9298113868637915480104) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15638241477) (lf 891797947900542990) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 8707601875600417259542) (lf 3178761) (lf 3178761))) (node (node (lf 55528357437477) (lf 16912449603) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 8855247898978539700270) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 1044926383417786406) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 8560226090190170095654) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856010252) (lf 954868679756480528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7986667591) (lf 9150539923744552026166) (lf 7986667591) (lf 7986667591)) (node (lf 134706483601589) (lf 9002758780282980319240) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 17043571204103) (lf 1080971123556745246) (lf 17043571204103) (lf 17043571204103)) (node (lf 7852171285) (lf 131951999451166) (lf 7852171285) (lf 7852171285)) (node (lf 1827031) (lf 698140414741495816) (lf 1827031) (lf 1827031)) (node (lf 1711436585663037500) (lf 8781397854696597929998) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14429642887) (lf 819754099167117364) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 9150368781461153497132) (lf 2056383) (lf 2056383)) (node (lf 7449927719) (lf 1130512368053829652) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 8707800033984021921814) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 1117010366271782998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832771269) (lf 117659421818926) (lf 14832771269) (lf 14832771269)) (node (lf 9298240007368016167084) (lf 1130534361507938372) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342661) (lf 8781541999571487998020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 107212987154448) (lf 4764852231) (lf 4764852231)) (node (lf 1360147563759878182) (lf 1080987063388209168) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1108007568553853078) (lf 8265096213702441074752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040562678857908) (lf 1153055654153191432) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9346855575561) (lf 1008898686447255592) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9298239963929923944478) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 1130534357481406472) (lf 942183) (lf 942183)) (node (lf 25636487262) (lf 6051207677487115059220) (lf 25636487262) (lf 25636487262))) (node (node (lf 4093812749) (lf 963870381587324982) (lf 4093812749) (lf 4093812749)) (node (lf 499757) (lf 9297978762848117375020) (lf 499757) (lf 499757)) (node (lf 66528037642341) (lf 1130512368188047382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 7674737337554715590692) (lf 3490079) (lf 3490079))) (node (node (lf 127005338427527) (lf 10603446288) (lf 127005338427527) (lf 127005338427527)) (node (lf 14966988943) (lf 9298167915131978907694) (lf 14966988943) (lf 14966988943)) (node (lf 1974385) (lf 1062963871671484496) (lf 1974385) (lf 1974385)) (node (lf 3293529) (lf 9076861048134287851600) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 1008900880973791248) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839151123) (lf 136351522422836) (lf 5839151123) (lf 5839151123)) (node (lf 17248952557) (lf 1130538762373087342) (lf 17248952557) (lf 17248952557))) (node (node (lf 9740061023700435124228) (lf 123151745048592) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953428137) (lf 8855211861385427648542) (lf 12953428137) (lf 12953428137)) (node (lf 1827027) (lf 138552827412566) (lf 1827027) (lf 1827027)) (node (lf 1117028513516011702) (lf 9076861010750892507148) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 5704425477) (lf 1008900880973979692) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 9150404808059149271080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 1130537656284774412) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 8781541973183208931348) (lf 3227907) (lf 3227907))) (node (node (lf 15033958558) (lf 1135012670153392192) (lf 15033958558) (lf 15033958558)) (node (lf 2105537) (lf 8855401020266358947884) (lf 2105537) (lf 2105537)) (node (lf 7315742763) (lf 1130533259848810532) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 7305793449980110340134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 1008905279020367888) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206597) (lf 8265006136212335362102) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 7305586267904576503816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957195) (lf 783715955963707422) (lf 1140957195) (lf 1140957195)) (node (lf 16308936883) (lf 7822239229252087496734) (lf 16308936883) (lf 16308936883)) (node (lf 1810645) (lf 8855446079352376918102) (lf 1810645) (lf 1810645)) (node (lf 136905775554793) (lf 6125057700878335901710) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256632915856606773254) (lf 11678277678) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499763) (lf 9298167911833444024360) (lf 499763) (lf 499763)) (node (lf 15906676901) (lf 1130531059349127182) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 963886881576763476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543813) (lf 7822239238048180518958) (lf 15369543813) (lf 15369543813)) (node (lf 139104127639725) (lf 1130534359494672422) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522875) (lf 9076734924254977064998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 1135012667535654928) (lf 11611185293) (lf 11611185293)) (node (lf 65426780905495) (lf 9150593966940080570422) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205973) (lf 1153029265873731592) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 25840603750407) (lf 1134993975838007326) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573477) (lf 8265096195010743402526) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338129) (lf 747682759421771784) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719085) (lf 7305793436785970806798) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145171) (lf 954870335466537012) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 7822230229749414133804) (lf 1400987) (lf 1400987)) (node (lf 16040927463) (lf 1062934734143586324) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 1153051257046138902) (lf 3277079) (lf 3277079))) (node (node (lf 30239724216359) (lf 1080987063388209187) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906513037) (lf 138550143057966) (lf 15906513037) (lf 15906513037)) (node (lf 7584210991) (lf 140754334285892) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 1153051260133146692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 94568939094032) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 1135039055815114768) (lf 11745452175) (lf 11745452175)) (node (lf 8120967255) (lf 8265105220901695832128) (lf 8120967255) (lf 8120967255)) (node (lf 8121147447) (lf 7231763265011608305676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 1080956277062393896) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7986405399) (lf 7822194198753371848744) (lf 7986405399) (lf 7986405399)) (node (lf 1892581) (lf 1130538755527983112) (lf 1892581) (lf 1892581)) (node (lf 141304224751809) (lf 7305649324896429572116) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 156136825651220) (lf 1080963973643788342) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 13282160193960349040680) (lf 1130533258909286422) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 9002902910864219226148) (lf 3260709) (lf 3260709))) (node (node (lf 8486285992611741450374) (lf 1080950779503951888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040648847) (lf 100067638165556) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 140754334384208) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490139) (lf 9076870070726705397868) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 11342749833) (lf 810743593928343568) (lf 11342749833) (lf 11342749833)) (node (lf 16309215443) (lf 8855392017465150701620) (lf 16309215443) (lf 16309215443)) (node (lf 17248952529) (lf 140753998405750) (lf 17248952529) (lf 17248952529))) (node (node (lf 11342520455) (lf 131948911812624) (lf 11342520455) (lf 11342520455)) (node (lf 105564794618024) (lf 95668115193886) (lf 105564794618024) (lf 105564794618024)) (node (lf 1728667) (lf 136355548954736) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 6124985643284297842702) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 1116987276527599660) (lf 14295408787) (lf 14295408787)) (node (lf 4362526761) (lf 117659019165736) (lf 4362526761) (lf 4362526761)) (node (lf 7852630117) (lf 140754333827084) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1153051256911921172) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 14362001443) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9150666019036560490540) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 140748495478820) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 1153029267886997542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 864791188308672528) (lf 1417261) (lf 1417261)) (node (lf 990909030104334484) (lf 116560447045686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 8560027915313891016712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3020005381) (lf 864780749256523806) (lf 3020005381) (lf 3020005381)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 9298240000213807661152) (lf 6510338135) (lf 6510338135)) (node (lf 140754200477940) (lf 8560027918612425900046) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84023517546408279781031942) (lf 1008901984982138926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564861) (lf 6641611587432091074604) (lf 1564861) (lf 1564861)) (node (lf 9003074085041038983332) (lf 140754333843470) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162383) (lf 7674728322658879438870) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 1117009266760155220) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762288046086) (lf 9150404811357684154414) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132507057823917) (lf 140748629696550) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473729) (lf 1153051258119880742) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 16107044880) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164759) (lf 9298276005921082507318) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 9002902895471056437256) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911371) (lf 783718705078321192) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 8265105202209998159902) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101305041) (lf 891797947497889800) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345131228) (lf 8781541969884674048014) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237141) (lf 1008905283517022260) (lf 1237141) (lf 1237141)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 88859811084653856798556166) (lf 1117024659922944112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137731780) (lf 9150539919346505515054) (lf 129757137731780) (lf 129757137731780)) (node (lf 16175194347) (lf 1130531063107223622) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 9076734941847163109446) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134610055) (lf 98966985670672) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 92369580261406) (lf 12819226767) (lf 12819226767)) (node (lf 1549304248956272724) (lf 9150593972437638709312) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7986798647) (lf 6051207673089068548108) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 783720896249823267) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 95668786282536) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131)) (node (lf 141303956250849) (lf 9076536755975767752724) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 52228882882575) (lf 1135007169977540662) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 116559775957036) (lf 16980091053) (lf 16980091053)) (node (lf 136905372803303) (lf 140754333909014) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 8707800041680603316260) (lf 3211559) (lf 3211559))) (node (node (lf 2751782949) (lf 819747494782369808) (lf 2751782949) (lf 2751782949)) (node (lf 130855843971214) (lf 9150404814656219037748) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192107241) (lf 1130534363923857512) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408225) (lf 1153056760509939822) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 1116985074618007568) (lf 57727112241161) (lf 57727112241161)) (node (lf 184725470322704) (lf 8265006135112823734324) (lf 184725470322704) (lf 184725470322704)) (node (lf 16175194345) (lf 1130534364192292972) (lf 16175194345) (lf 16175194345))) (node (node (lf 13356032135) (lf 286736) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 9297915704756752678942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761939) (lf 123159530176596) (lf 761939) (lf 761939)) (node (lf 136905775440087) (lf 8560027917512914272268) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 6715425583125804515368) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990891) (lf 1130494775330652172) (lf 1990891) (lf 1990891)) (node (lf 1157563659344150720) (lf 9002758786880050085908) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 14966579351) (lf 954868685058244672) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 138550008840236) (lf 12819292335) (lf 12819292335)) (node (lf 1117024664621465828) (lf 891802896575283236) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 9076843009546522525732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1008901980485435408) (lf 1400875) (lf 1400875)) (node (lf 7852433477) (lf 8855446060660679245876) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 1152999579059339272) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 138549404860432) (lf 5033271307) (lf 5033271307)) (node (lf 131954281644200) (lf 9150368773764572102686) (lf 131954281644200) (lf 131954281644200)) (node (lf 794717) (lf 9150548947436481200212) (lf 794717) (lf 794717)) (node (lf 8121147497) (lf 7231799294908138962958) (lf 8121147497) (lf 8121147497))) (node (node (lf 954862087049461892) (lf 810743601377476654) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 8265096200508301541416) (lf 8120606761) (lf 8120606761)) (node (lf 6778560549) (lf 747682759824424974) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 7305649325995941199894) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 16644333688) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7822230230848925761582) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 1130512369261789222) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277113) (lf 9002902911963730853926) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3309943) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 1116992771199516688) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 7305658325498614562824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 963859941058854942) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 778271) (lf 698136016694919176) (lf 778271) (lf 778271)) (node (lf 2056435) (lf 7674593210272011567118) (lf 2056435) (lf 2056435))) (node (node (lf 12282224791) (lf 1116999921649516590) (lf 12282224791) (lf 12282224791)) (node (lf 1564851) (lf 7895990184446622285868) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535)) (node (lf 3424531) (lf 9076689879462610255894) (lf 3424531) (lf 3424531))) (node (node (lf 125906229502117) (lf 1008923977362178134) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 8265006131814288850990) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590573) (lf 1130531062973005892) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195205) (lf 1153055656166457382) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 1117009263874179088) (lf 61026049810447) (lf 61026049810447)) (node (lf 999917328870719638) (lf 136352327729216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618382004) (lf 1153051256106614792) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11745222791) (lf 11275624488) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 9150593953745941037086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942181) (lf 1062934733338279944) (lf 942181) (lf 942181)) (node (lf 7986864223) (lf 1153049057485979662) (lf 7986864223) (lf 7986864223))) (node (node (lf 1302683) (lf 864791194952532022) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 747682760361295894) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 7305793448880598712356) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 774706000279355408) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966988999) (lf 9298122879135705120814) (lf 14966988999) (lf 14966988999)) (node (lf 16040943791) (lf 1130538759688732742) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 1153051260267364422) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548871) (lf 3342691) (lf 548871) (lf 548871)) (node (lf 7046766601) (lf 864785690750451728) (lf 7046766601) (lf 7046766601)) (node (lf 16175079633) (lf 117659824472116) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347177) (lf 1130538762238869612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 22541129293829) (lf 116553869975568) (lf 22541129293829) (lf 22541129293829)) (node (lf 12953444521) (lf 7822194193255813709854) (lf 12953444521) (lf 12953444521)) (node (lf 1810643) (lf 123159664394326) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 9076545758776975998988) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3556941843) (lf 963864884028997667) (lf 3556941843) (lf 3556941843)) (node (lf 1107989974220161174) (lf 100066832859176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 1130531059214909452) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 9076680871163843870740) (lf 3187075) (lf 3187075))) (node (node (lf 1581215) (lf 1008911876090257472) (lf 1581215) (lf 1581215)) (node (lf 21475369020) (lf 9150539918246993887276) (lf 21475369020) (lf 21475369020)) (node (lf 1117024664621465768) (lf 1044925283906158628) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391789) (lf 9003083054849314373668) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 864790088797028368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726246480931749908) (lf 9298239976024551850036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 9002677715489687502856) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 878294296917508126) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 15101305045) (lf 9298167936022699835476) (lf 15101305045) (lf 15101305045)) (node (lf 991349) (lf 8707538820807587446798) (lf 991349) (lf 991349))) (node (node (lf 30238650327047) (lf 819750794189783086) (lf 30238650327047) (lf 30238650327047)) (node (lf 1405189058061565992) (lf 8265105207707556298792) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15638241445) (lf 1130512367651176462) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 8781388851895389683734) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910645915652) (lf 9150395804158429397038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 1130531060959739942) (lf 16175177963) (lf 16175177963)) (node (lf 3440955) (lf 8707800042780114944038) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 1008911876090232848) (lf 11611234469) (lf 11611234469)) (node (lf 5839052823) (lf 9298113876334496874550) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028069) (lf 9076545756577952743432) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25839664226311) (lf 1116982328389730334) (lf 25839664226311) (lf 25839664226311)) (node (lf 64324987297813) (lf 136350046027806) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038111) (lf 1130485978969063432) (lf 14967038111) (lf 14967038111)) (node (lf 1711436585662906428) (lf 9002758783581515202574) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14429905047) (lf 864790095440904244) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 9297942734051098345516) (lf 1466539) (lf 1466539)) (node (lf 7986798663) (lf 1130517865612050452) (lf 7986798663) (lf 7986798663)) (node (lf 3293461) (lf 8781587010278994346006) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 1117010363385823299) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906513093) (lf 123156980039726) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9076689904751377694788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 92369915805712) (lf 2617434119) (lf 2617434119)) (node (lf 1360147563759878158) (lf 1117015860944044048) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 9076798001593970114710) (lf 8855392024062220468288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 5460875833932270125068) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 1008913530189774888) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405351) (lf 9298275992726942973982) (lf 3691405351) (lf 3691405351)) (node (lf 843843) (lf 1098963530357309448) (lf 843843) (lf 843843)) (node (lf 210014640652382) (lf 7674521155976508391444) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6241296397) (lf 1008906383028650038) (lf 6241296397) (lf 6241296397)) (node (lf 8389107757) (lf 105564659515436) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642281) (lf 1044920335768289302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 8560181053094384680996) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 954849988058529808) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040730767) (lf 9150666020136072118318) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946281) (lf 1130533262801600592) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342681) (lf 9076861061328427384936) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 1080958476085461008) (lf 11342766217) (lf 11342766217)) (node (lf 14430150867) (lf 138550545711156) (lf 14430150867) (lf 14430150867)) (node (lf 16175177937) (lf 140754334629998) (lf 16175177937) (lf 16175177937))) (node (node (lf 1188972292462395396) (lf 123156241842192) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16174653609) (lf 9150359766565317345310) (lf 16174653609) (lf 16174653609)) (node (lf 2056415) (lf 131956428636256) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 1153051256375050252) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704687637) (lf 1008913530458210348) (lf 5704687637) (lf 5704687637)) (node (lf 4362526773) (lf 105564391079976) (lf 4362526773) (lf 4362526773)) (node (lf 7852597349) (lf 1107970729880502284) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 9002902902068126203924) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 7674728331454972461094) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 1080962874132037648) (lf 11745452171) (lf 11745452171)) (node (lf 121510330671253) (lf 8855301946572114755638) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 6125057697579801018376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020005387) (lf 810737553727979550) (lf 3020005387) (lf 3020005387)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 16980353237) (lf 9150593984532266614870) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300009) (lf 7231862345302922264590) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256777031044682629126) (lf 954870335063883822) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499755) (lf 9150666016837537234984) (lf 499755) (lf 499755)) (node (lf 16443547845) (lf 1062934733740933134) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1008922875703066708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 7896026214343152943150) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726061) (lf 1130537658029604902) (lf 15906726061) (lf 15906726061)) (node (lf 3350935) (lf 1153035864956862502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 14227767312) (lf 15906218149) (lf 15906218149)) (node (lf 103367511432038389123694614) (lf 9298167919530025418806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641205941) (lf 7674737322161552801800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9961376916589078724614) (lf 1135014319085289502) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573461) (lf 8855392005370522796062) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321745) (lf 1130494775062216712) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653501) (lf 7674737325460087685134) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100615985488007) (lf 963869287243235380) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 16577798375) (lf 1130533258775068692) (lf 16577798375) (lf 16577798375)) (node (lf 3326231) (lf 7231871364596804927524) (lf 3326231) (lf 3326231))) (node (node (lf 56628003266567) (lf 1117015865977405536) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906611397) (lf 7896161322331974303790) (lf 15906611397) (lf 15906611397)) (node (lf 7449960495) (lf 936857584546742342) (lf 7449960495) (lf 7449960495)) (node (lf 3293511) (lf 9003083072441500418116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 95668450738192) (lf 10134560903) (lf 10134560903)) (node (lf 12819226791) (lf 1135043453861691408) (lf 12819226791) (lf 12819226791)) (node (lf 8120967253) (lf 8855401031261475225664) (lf 8120967253) (lf 8120967253)) (node (lf 7986896983) (lf 8559928838321111941132) (lf 7986896983) (lf 7986896983))) (node (node (lf 1225023080250851340) (lf 1080971124227833896) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 30239992635415) (lf 8264916056523206393896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 140747891343368) (lf 1925349) (lf 1925349)) (node (lf 141304224686305) (lf 7674584206371291693076) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 156136825651212) (lf 1080971125167358006) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 8855301941074556616748) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757368004648) (lf 1130534358420930582) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 9076689887159191650340) (lf 3309861) (lf 3309861))) (node (node (lf 8486322021408760414342) (lf 1116979577059786768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040845455) (lf 7822239241346715402292) (lf 16040845455) (lf 16040845455)) (node (lf 1657386792662171728) (lf 1062977065811017832) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3539291) (lf 9076897092324469669996) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 819750793317302288) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 9150539922645040398388) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 140754334695542) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11342520453) (lf 131952334995472) (lf 11342520453) (lf 11342520453)) (node (lf 1080969475363537064) (lf 7822203200455068467230) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1126021967398977690) (lf 138554572243056) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 66528440393833) (lf 7305577264003856629774) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147925125) (lf 1116999921515298860) (lf 12147925125) (lf 12147925125)) (node (lf 8120705079) (lf 123156577386536) (lf 8120705079) (lf 8120705079)) (node (lf 7315693637) (lf 698139315632504846) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 9076897043945958047764) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 14362894422) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 140754334023716) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408183) (lf 7674737338654227218470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3162487) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 12214255632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364884) (lf 117659958689846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187077582389332) (lf 9002749773083725561864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652990688889487364) (lf 10940039198) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557187621) (lf 7822284265248361283614) (lf 3557187621) (lf 3557187621)) (node (lf 794719) (lf 9298276029010826690656) (lf 794719) (lf 794719)) (node (lf 136905708437736) (lf 9002749776382260445198) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546515) (lf 1008901980485607470) (lf 10671546515) (lf 10671546515)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 1892455) (lf 698140415546802196) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 7674737329858134196246) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 1117009263874179139) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229558381068294) (lf 9297978763947629002798) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16980517101) (lf 140754334040102) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 9003083055948826001446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 16643981328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804653068487) (lf 116561118134336) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 9076689871766028861448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671480971) (lf 878297596123529256) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 8855401012569777553438) (lf 134702322458773) (lf 134702322458773)) (node (lf 17248821469) (lf 1130512367248523272) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 9002902898769591320590) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10134659209) (lf 1008905279020490804) (lf 10134659209) (lf 10134659209)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 16040911047) (lf 140747891441684) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 8781397866791225835556) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960239304844) (lf 9298113871936450363438) (lf 120960239304844) (lf 120960239304844)) (node (lf 132507192090799) (lf 1062958374113345606) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342667) (lf 8781695123058330501190) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 98960543219728) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 7822176178857304195102) (lf 16040583343) (lf 16040583343)) (node (lf 189124053745748) (lf 9298167925027583557696) (lf 189124053745748) (lf 189124053745748)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 10109185075051545919507) (lf 783720904101576748) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11437512780695877238806) (lf 7822203205952626606120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1925351) (lf 1130484879725854732) (lf 1925351) (lf 1925351)) (node (lf 141303956250817) (lf 1153011674492731412) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 157232243326990) (lf 12886237248) (lf 157232243326990) (lf 157232243326990)) (node (lf 1135012671898681516) (lf 117659287601196) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 136904835915945) (lf 747687708499165220) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 8781587017975575740452) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 11274616848) (lf 22542605918217) (lf 22542605918217)) (node (lf 130856783577230) (lf 9297978767246163886132) (lf 130856783577230) (lf 130856783577230)) (node (lf 141303419363565) (lf 1130537662458789992) (lf 141303419363565) (lf 141303419363565)) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 1134999473395925008) (lf 2751766537) (lf 2751766537)) (node (lf 1513271053890756624) (lf 8855301945472603127860) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419363537) (lf 1099008061853302892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7305658333200028598407) (lf 1335312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468585) (lf 6420241643651337650206) (lf 11745468585) (lf 11745468585)) (node (lf 778323) (lf 131955623329876) (lf 778323) (lf 778323)) (node (lf 136905775440055) (lf 8781388846397831544844) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 98967321215016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 1130512367516958732) (lf 1925315) (lf 1925315)) (node (lf 1157563658807279808) (lf 9076545763175022510100) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12819095695) (lf 963875884313002048) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 7896161321232462676012) (lf 12819292319) (lf 12819292319)) (node (lf 9150666052579048063144) (lf 1130512369127571492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309867) (lf 1153049058962374692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 1080959575597105168) (lf 3154485291) (lf 3154485291)) (node (lf 5704818709) (lf 9150593965840568942644) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 138546787147792) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 9297942726354516951070) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 9298122900026426048596) (lf 8389369941) (lf 8389369941)) (node (lf 991351) (lf 7305586271203111387150) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 810743594935025710) (lf 1237015) (lf 1237015)) (node (lf 8120705065) (lf 8855392010868080934952) (lf 8120705065) (lf 8120705065)) (node (lf 15906709733) (lf 1130494775464869902) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7674584207470803320854) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 16644595832) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221260487139394) (lf 7896017207143898185774) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788193594314408036) (lf 936839992360697894) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309881) (lf 9076689888258703278118) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 1135007169977434128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151175) (lf 8265096208204882935862) (lf 5839151175) (lf 5839151175)) (node (lf 139104664576213) (lf 8560036922513145774088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17043571204107) (lf 1008893184392585246) (lf 17043571204107) (lf 17043571204107)) (node (lf 3557072917) (lf 117658348077086) (lf 3557072917) (lf 3557072917)) (node (lf 15101321431) (lf 1130481580922486792) (lf 15101321431) (lf 15101321431)) (node (lf 2056427) (lf 8560036925811680657422) (lf 2056427) (lf 2056427))) (node (node (lf 14429708439) (lf 1135002774548742190) (lf 14429708439) (lf 14429708439)) (node (lf 1564843) (lf 8264925065921484406828) (lf 1564843) (lf 1564843)) (node (lf 7986864231) (lf 1130494775867523092) (lf 7986864231) (lf 7986864231)) (node (lf 3178773) (lf 1153030366324899862) (lf 3178773) (lf 3178773))) (node (node (lf 6641602578041397330052) (lf 1080981565829988387) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 1062957274601717828) (lf 15906676909) (lf 15906676909)) (node (lf 3260741) (lf 1153056755678101542) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 1135023662652096528) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 138551351017536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150688575524852891828) (lf 9076870015751124008968) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11745353871) (lf 13087604776) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 9298167906335885885470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 827459) (lf 1130533257969762312) (lf 827459) (lf 827459)) (node (lf 25636552814) (lf 9076861011850404134926) (lf 25636552814) (lf 25636552814))) (node (node (lf 1269907) (lf 12215148598) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 8855256905078282829868) (lf 499765) (lf 499765)) (node (lf 9076870068535266164902) (lf 1130494776001740822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 7674728330355460833316) (lf 3440927) (lf 3440927))) (node (node (lf 100617059360903) (lf 783713199668314128) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040730823) (lf 8855446057362144362542) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 140754334302278) (lf 16040911023) (lf 16040911023)) (node (lf 3211609) (lf 9076870049835984470086) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3178857) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 11543085072) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 140754334613612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9740061023700435124228) (lf 116559171977232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174669993) (lf 7895981169550786134046) (lf 16174669993) (lf 16174669993)) (node (lf 2056413) (lf 131955757547606) (lf 2056413) (lf 2056413)) (node (lf 1117028513516142806) (lf 1153012773467504652) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 5704425491) (lf 1008900880973791267) (lf 5704425491) (lf 5704425491)) (node (lf 1107986125593821334) (lf 8264961092519480180776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 1062934733606715404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 1843359) (lf 1008913531800387648) (lf 1843359) (lf 1843359)) (node (lf 1581247) (lf 9298113870836938735660) (lf 1581247) (lf 1581247)) (node (lf 1117024664621449384) (lf 1130531060825522212) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457325) (lf 9076897052742051069988) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 12080021520) (lf 11745468587) (lf 11745468587)) (node (lf 134704470319301) (lf 105565330604086) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 9076464691784659927048) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 765696608578928779) (lf 774708756708950046) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12282405043) (lf 8855247890182446678046) (lf 12282405043) (lf 12282405043)) (node (lf 1843421) (lf 9150666041026793046100) (lf 1843421) (lf 1843421)) (node (lf 991337) (lf 8781325797102559870990) (lf 991337) (lf 991337))) (node (node (lf 47830836371463) (lf 864786796906020910) (lf 47830836371463) (lf 47830836371463)) (node (lf 1405189058732671016) (lf 8855446054063609479208) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 16443613413) (lf 936833944174329870) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 9002749780780306956310) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 963886874261880867) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674949) (lf 9297969756748374245422) (lf 15369674949) (lf 15369674949)) (node (lf 132507057873069) (lf 1062940781927301158) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473723) (lf 8781587019075087368230) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 1080969471201902608) (lf 11611234445) (lf 11611234445)) (node (lf 7986667543) (lf 8855401025763917086774) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028053) (lf 1153012773199069192) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603766799) (lf 1116979577060089886) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025196665124454420) (lf 138549069316126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826975) (lf 738675560167014408) (lf 1826975) (lf 1826975)) (node (lf 1711436585126035516) (lf 9076545759876487626766) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 7986798631) (lf 1044920335634071572) (lf 7986798631) (lf 7986798631)) (node (lf 3162391) (lf 9002947939163911618582) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 1135024764781297750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027366541) (lf 131953073193006) (lf 14027366541) (lf 14027366541)) (node (lf 7584211051) (lf 1130538759554515012) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 1153049061109858372) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 107213658325008) (lf 4764917767) (lf 4764917767)) (node (lf 1360147563759845390) (lf 1135030259721961488) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 6510272597) (lf 9150539929242110165056) (lf 6510272597) (lf 6510272597)) (node (lf 8121147507) (lf 6051171644292049518604) (lf 8121147507) (lf 8121147507))) (node (node (lf 44531361898505) (lf 1080956277062172707) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691307031) (lf 6715389554328785485864) (lf 3691307031) (lf 3691307031)) (node (lf 843811) (lf 1130537656016338952) (lf 843811) (lf 843811)) (node (lf 141304224751857) (lf 6125057704176870785044) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 156134677839884) (lf 1008913531129298998) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 7822284272944942678060) (lf 1024061) (lf 1024061)) (node (lf 13282196226605860044900) (lf 1130531059885998102) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 8707755005684329529380) (lf 3178789) (lf 3178789))) (node (node (lf 6715398561535624495238) (lf 963857187447488528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040845511) (lf 9298239972726016966702) (lf 16040845511) (lf 16040845511)) (node (lf 62129856946257) (lf 1130537660848177232) (lf 62129856946257) (lf 62129856946257)) (node (lf 3359067) (lf 1153052362060709992) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1116987273641295888) (lf 15637749927) (lf 15637749927)) (node (lf 16309199059) (lf 7896161325630509187124) (lf 16309199059) (lf 16309199059)) (node (lf 17248952553) (lf 1130538762775740532) (lf 17248952553) (lf 17248952553))) (node (node (lf 1188972292932182022) (lf 123151745310736) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16174817453) (lf 9297933719155262193694) (lf 16174817453) (lf 16174817453)) (node (lf 1826971) (lf 136354475212896) (lf 1826971) (lf 1826971)) (node (lf 1117028512710705334) (lf 5534689832924518449166) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10182981059645083369476) (lf 1080958479508570156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691421737) (lf 8265006128515753967656) (lf 3691421737) (lf 3691421737)) (node (lf 7047258181) (lf 1130538755796418572) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9076689878363098628116) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9150593961442522431532) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1130537657895387172) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 8781532975879558823974) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1116991671687872528) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 9150449851752004452406) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 7305649318299359805448) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957189) (lf 810734798842003486) (lf 1140957189) (lf 1140957189)) (node (lf 16308953267) (lf 8855256897381701435422) (lf 16308953267) (lf 16308953267)) (node (lf 2072797) (lf 9298167937122211463254) (lf 2072797) (lf 2072797)) (node (lf 141303956283625) (lf 7305649321597894688782) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10256777044238822162438) (lf 963865983540641827) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417835) (lf 9298239969427482083368) (lf 417835) (lf 417835)) (node (lf 16443547813) (lf 1130538755930636302) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 1153012774138593302) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 1080980466318344227) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1107976778201088038) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 1153049059096592422) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 14362001424) (lf 12684992653) (lf 12684992653)) (node (lf 135804116164807) (lf 9150666024534118629430) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641074869) (lf 8707754990291166740488) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961448974183116652550) (lf 774711505823563816) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 9150539910550412492830) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401457348688) (lf 882790748243132424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224522429) (lf 8560181040999756775438) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118209782210711) (lf 963869282075697204) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 8855247897879028072492) (lf 2056347) (lf 2056347)) (node (lf 15638257863) (lf 1130534358286712852) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))) (node (node (lf 88858040197222780681601030) (lf 1135030262339436640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832672909) (lf 8265096203806836424750) (lf 14832672909) (lf 14832672909)) (node (lf 7449927727) (lf 1130517868967493702) (lf 7449927727) (lf 7449927727)) (node (lf 3342663) (lf 8560226107782356140102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 107214061027344) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 6346436652957855711262) (lf 11745419407) (lf 11745419407)) (node (lf 1549304248956272724) (lf 9150548936441364922432) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7986896951) (lf 6051198665889813790732) (lf 7986896951) (lf 7986896951))) (node (node (lf 1225023080250834952) (lf 1116985077504344104) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633258023) (lf 9150359772062875484200) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 140754333794312) (lf 1990885) (lf 1990885)) (node (lf 141304224686273) (lf 8560027921910960783380) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1279072875734794252) (lf 1116992774085738550) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 9150449846254446313516) (lf 12685058221) (lf 12685058221)) (node (lf 13282196226605860044840) (lf 1130537656955863062) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326245) (lf 1153030367264423972) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707295297670) (lf 1134993975837704208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130856783577286) (lf 8264961099116549947444) (lf 130856783577286) (lf 130856783577286)) (node (lf 1657386792662138960) (lf 1130533264412213352) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3318163) (lf 1153055660864077932) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 864786790262095888) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929188018558074372242) (lf 9298113875234985246772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 1152998479547695112) (lf 7986913395) (lf 7986913395))) (node (node (lf 92368171745412) (lf 131954482479120) (lf 92368171745412) (lf 92368171745412)) (node (lf 131953073684648) (lf 7895990176750040891422) (lf 131953073684648) (lf 131953073684648)) (node (lf 1810525) (lf 138555109113976) (lf 1810525) (lf 1810525)) (node (lf 8121147509) (lf 7674512145478718750734) (lf 8121147509) (lf 8121147509))) (node (node (lf 14295408773) (lf 1135001675037114412) (lf 14295408773) (lf 14295408773)) (node (lf 8120623145) (lf 131952670539816) (lf 8120623145) (lf 8120623145)) (node (lf 7315693605) (lf 698140415144149006) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1153055654958497812) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9298276000423524368428) (lf 1614019) (lf 1614019)) (node (lf 68726792478765) (lf 882796796832153638) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424567) (lf 8560181054193896308774) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3211639) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 954863182198259728) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434528969722038816768052) (lf 9076536749378697986056) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11610988683) (lf 10603749406) (lf 11610988683) (lf 11610988683)) (node (lf 3557187605) (lf 7896071241543333707806) (lf 3557187605) (lf 3557187605)) (node (lf 6510338079) (lf 9298276037806919712880) (lf 6510338079) (lf 6510338079)) (node (lf 140754200477928) (lf 9076536752677232869390) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12282159251) (lf 1008913530592428078) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 7449944167) (lf 1130485979774369812) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8560181045397803286550) (lf 3375377) (lf 3375377))) (node (node (lf 99517145063557) (lf 1135023665269669972) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 105564793733166) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091565) (lf 1130512371275055172) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 9076870032243798425638) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 16912449552) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 117660629778496) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 9076734907762302648328) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745222795) (lf 810740302842593320) (lf 11745222795) (lf 11745222795)) (node (lf 846776247694688404) (lf 9150548917749667250206) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17248821457) (lf 936833943771676680) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345000124) (lf 9076689875064563744782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237129) (lf 1116991674574110772) (lf 1237129) (lf 1237129)) (node (lf 4362575917) (lf 100067101294636) (lf 4362575917) (lf 4362575917)) (node (lf 16040911015) (lf 140754333892628) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 9002758795676143108132) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952352403462) (lf 1135039058432458864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756332327052) (lf 8265105211006091182126) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 1130533262130511942) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 9076843028238220197958) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 107214463729680) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 8264898036627138740254) (lf 16040452239) (lf 16040452239)) (node (lf 189124053827670) (lf 9150666030031676768320) (lf 189124053827670) (lf 189124053827670)) (node (lf 113038991888536552793096246) (lf 7231862344203410636812) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8264925063722461151272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887)) (node (lf 141303956119745) (lf 7231871355800711905300) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 157236471259158) (lf 12885450816) (lf 157236471259158) (lf 157236471259158)) (node (lf 12953575607) (lf 123156845821996) (lf 12953575607) (lf 12953575607)) (node (lf 136905372803301) (lf 1130494776941264932) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260711) (lf 9002947946860493013028) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241189) (lf 954855485616750608) (lf 57727112241189) (lf 57727112241189)) (node (lf 130856783495310) (lf 105565196386356) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194349) (lf 1130538761970434152) (lf 16175194349) (lf 16175194349)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3260771) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 783720896249823248) (lf 7046766629) (lf 7046766629)) (node (lf 1843409) (lf 9298023803242437673012) (lf 1843409) (lf 1843409)) (node (lf 17248952559) (lf 1130537662727225452) (lf 17248952559) (lf 17248952559))) (node (node (lf 1122313) (lf 548880) (lf 1122313) (lf 1122313)) (node (lf 12953444525) (lf 6641602572536254922782) (lf 12953444525) (lf 12953444525)) (node (lf 1558297154291384394) (lf 136353669906516) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 136905775308983) (lf 9076536751577721241612) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 8264952085320225423400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925283) (lf 936833944040112140) (lf 1925283) (lf 1925283)) (node (lf 1157561459784024256) (lf 1153012774004375572) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14966841503) (lf 1008911876090232867) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 1080992019110461608) (lf 936838892849070116) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326251) (lf 9076861023945032040484) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 3020251147) (lf 1116988373152940048) (lf 3020251147) (lf 3020251147)) (node (lf 7852433429) (lf 9298167918430513791028) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 7231790284410349322248) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 138551552344080) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 761941) (lf 8855446078252865290324) (lf 761941) (lf 761941)) (node (lf 8121131113) (lf 7674521152677973508110) (lf 8121131113) (lf 8121131113))) (node (node (lf 30238650327059) (lf 878300895061114926) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271735988264) (lf 9150539916047970631720) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 16443580645) (lf 882790748645785614) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 8560027923010472411158) (lf 3383707) (lf 3383707))) (node (node (lf 24741763391493) (lf 16912769148) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459212463387459588) (lf 8264952088618760306734) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429734148749317144620) (lf 1130517866820010022) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359035) (lf 1153030367398641702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 12885426192) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7986667603) (lf 8855392018564662329398) (lf 7986667603) (lf 7986667603)) (node (lf 139104664576181) (lf 8781397851398063046664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25839664226315) (lf 1080953531370700830) (lf 25839664226315) (lf 25839664226315)) (node (lf 7852171301) (lf 123155906297886) (lf 7852171301) (lf 7852171301)) (node (lf 1843423) (lf 698139315229851656) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 8707610878401625505806) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 12282159239) (lf 12282159239)) (node (lf 1564827) (lf 8855220876281263800364) (lf 1564827) (lf 1564827)) (node (lf 7449927751) (lf 1130511268542185492) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 8560226081394077073430) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855906) (lf 1080981571400237142) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1486246156182241290) (lf 116559910174766) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16980484269) (lf 1130533261996294212) (lf 16980484269) (lf 16980484269)) (node (lf 3293509) (lf 8560181070686570725444) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 89620801110032) (lf 2617368583) (lf 2617368583)) (node (lf 1360112928808026126) (lf 1117010363385823248) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1108003719927611542) (lf 7896161332227578953792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298262528114529304756) (lf 9076897037348888281096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 783713206178758790) (lf 963877533915988008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 9150666011339979096094) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 827427) (lf 1071941932593037320) (lf 827427) (lf 827427)) (node (lf 25636552798) (lf 1153056754067488782) (lf 25636552798) (lf 25636552798))) (node (node (lf 1269899) (lf 963870386754863158) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 9150404810258172526636) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 1130511268676403222) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 1153029267752779812) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 819741997224149008) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027382927) (lf 9150593962542034059310) (lf 14027382927) (lf 14027382927)) (node (lf 1080995317913796782) (lf 1130531063778312272) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3277145) (lf 9076843033735778336848) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 92919941079177) (lf 954857684640038928) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 131953475846196) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 1130537662861443182) (lf 16175177961) (lf 16175177961))) (node (node (lf 1188959098322862084) (lf 116561319460880) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174817455) (lf 8264916051025648255006) (lf 16174817455) (lf 16174817455)) (node (lf 1810587) (lf 136353804124246) (lf 1810587) (lf 1810587)) (node (lf 1117028513516142774) (lf 1153049057351761932) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 3556941829) (lf 1008900885470511148) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220062870) (lf 8855256902879259574312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 1130533258238197772) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847))) (node (node (lf 1843393) (lf 1080969474624847936) (lf 1843393) (lf 1843393)) (node (lf 1581245) (lf 8265105209906579554348) (lf 1581245) (lf 1581245)) (node (lf 7449976939) (lf 1062939682415673380) (lf 7449976939) (lf 7449976939)) (node (lf 3506477) (lf 1153055656032239652) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3178869) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 954862082686615568) (lf 11611234443) (lf 11611234443)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415221) (lf 6124994647185017716744) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1155085) (lf 878296495940796446) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 16980386013) (lf 9298239993616737894484) (lf 16980386013) (lf 16980386013)) (node (lf 141303956300021) (lf 9002686725987477143566) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 47832447049751) (lf 11677319203) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058732654632) (lf 9150593959243499175976) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15906676933) (lf 1044920335231418382) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 9076536757075279380502) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608610) (lf 963886874261880899) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295801989) (lf 100067235512366) (lf 14295801989) (lf 14295801989)) (node (lf 16980484331) (lf 1130533259983028262) (lf 16980484331) (lf 16980484331)) (node (lf 3506491) (lf 9002947947960004640806) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 1116998268757737488) (lf 12684992677) (lf 12684992677)) (node (lf 65426781003799) (lf 8855446061760190873654) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028021) (lf 7305793433487435923464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603750411) (lf 1134996726899245086) (lf 25840603750411) (lf 25840603750411)) (node (lf 99517816152213) (lf 7896161313535881281566) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 14020088509751603462204) (lf 1153012773601722382) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118208171532435) (lf 954862087988478004) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 98967589650476) (lf 2056371) (lf 2056371)) (node (lf 6912794663) (lf 1130531059751780372) (lf 6912794663) (lf 6912794663)) (node (lf 3227927) (lf 9076861016248450646038) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 1135024762163740739) (lf 1368103) (lf 1368103)) (node (lf 15906611409) (lf 136351119769646) (lf 15906611409) (lf 15906611409)) (node (lf 7584211047) (lf 140750642962500) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 9076861041537218084932) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 94560953065488) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 1117024657037197328) (lf 11745452199) (lf 11745452199)) (node (lf 8120885333) (lf 9298113881832055013440) (lf 8120885333) (lf 8120885333)) (node (lf 8121147479) (lf 6124958620587021942796) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 1080956280485314600) (lf 44531361882121) (lf 44531361882121)) (node (lf 7986405415) (lf 94569274638376) (lf 7986405415) (lf 7986405415)) (node (lf 106994141370981130044981282) (lf 1107970729612066824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751841) (lf 7231862348601457147924) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 156136825323532) (lf 1080963977066709046) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 7896071249239915102252) (lf 12953559221) (lf 12953559221)) (node (lf 108807751488355205487820840) (lf 1062934734277804054) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 8781541981979301953572) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707362447522) (lf 1008893184392282128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14966907023) (lf 7084369478396991160372) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 140751448268880) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391835) (lf 1153056760107286632) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 1135001672419213328) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916691) (lf 8265096207105371308084) (lf 14295916691) (lf 14295916691)) (node (lf 16175145169) (lf 140754334679156) (lf 16175145169) (lf 16175145169))) (node (node (lf 1188972292932182020) (lf 123158389325840) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16174817449) (lf 6715398556030482104350) (lf 16174817449) (lf 16174817449)) (node (lf 2056403) (lf 138553498501216) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 6051198666989325418510) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925139) (lf 1080971124496269356) (lf 12147925139) (lf 12147925139)) (node (lf 8120623157) (lf 116559507521576) (lf 8120623157) (lf 8120623157)) (node (lf 7047258149) (lf 140747891376140) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 9076861015148939018260) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 14228676692) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 1126030764565946538) (lf 1130538757407031332) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3506479) (lf 9002893904764476096550) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1135006070465789968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269653364932) (lf 9298023804341949300790) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329300533) (lf 7674584199774221926408) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3020038157) (lf 819744752982736926) (lf 3020038157) (lf 3020038157)) (node (lf 8929043885775664726162) (lf 9150404802561591132190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 7674584203072756809742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10256777044239291965446) (lf 1008901980485435427) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 172627352502314) (lf 9298275998224501112872) (lf 172627352502314) (lf 172627352502314)) (node (lf 15369543845) (lf 140747891392526) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 1080980471888609364) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387742274) (lf 8855256906177794457646) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175177957) (lf 1130538757541249062) (lf 16175177957) (lf 16175177957)) (node (lf 3408193) (lf 9076861025044543668262) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 15033171984) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 9298239977124063477814) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 8781541966586139164680) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879698046982) (lf 878296496611885096) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859460773) (lf 9298113863140357341214) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101321425) (lf 1130511267736879112) (lf 15101321425) (lf 15101321425)) (node (lf 139104664527037) (lf 8707754993589701623822) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7896026205551422750854) (lf 1008905279020367907) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 9150395803058917769260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638257831) (lf 1130537656821645332) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 7674593222366639472676) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120685952419553314) (lf 1135030264486920288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906414733) (lf 8855392014166615818286) (lf 15906414733) (lf 15906414733)) (node (lf 13503521126143666995246) (lf 1044943975603830854) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3162443) (lf 8781587036667273412678) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 98959536447504) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 6420223629252828135454) (lf 16040452263) (lf 16040452263)) (node (lf 189122443133012) (lf 8855446067257749012544) (lf 189122443133012) (lf 189122443133012)) (node (lf 7986798679) (lf 8559955859918876213260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1134999476013858856) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 6715398561528040243240) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876163) (lf 698136016963354636) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 9002749779680795328532) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302559) (lf 1135007172595253302) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9298023798844391161900) (lf 16980091061) (lf 16980091061)) (node (lf 13282196226605860028456) (lf 1130538756467507222) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162407) (lf 8560226089090658467876) (lf 3162407) (lf 3162407))) (node (node (lf 1384489) (lf 783718697226534928) (lf 1384489) (lf 1384489)) (node (lf 122059750949006) (lf 8855256909476329340980) (lf 122059750949006) (lf 122059750949006)) (node (lf 1657386792527921232) (lf 1071984265065775208) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3375457) (lf 1153056760375722092) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 1335431) (lf 1335431)) (node (lf 15637749897) (lf 11677319184) (lf 15637749897) (lf 15637749897)) (node (lf 1744981) (lf 8265105214304626065460) (lf 1744981) (lf 1744981)) (node (lf 7986896947) (lf 6124958618387998687240) (lf 7986896947) (lf 7986896947))) (node (node (lf 1138699) (lf 136350381572112) (lf 1138699) (lf 1138699)) (node (lf 131954281660588) (lf 8264925058224903012382) (lf 131954281660588) (lf 131954281660588)) (node (lf 6510321749) (lf 8265105231896812109908) (lf 6510321749) (lf 6510321749)) (node (lf 8121147509) (lf 6051207674188580175886) (lf 8121147509) (lf 8121147509))) (node (node (lf 14295670933) (lf 1135001672419401772) (lf 14295670933) (lf 14295670933)) (node (lf 4362510377) (lf 136350717116456) (lf 4362510377) (lf 4362510377)) (node (lf 7852564549) (lf 1130485979371716622) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 1130511269750145062) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178809) (lf 8707755006783841157158) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 1008906378532012048) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 131953610063926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 1153011673687425032) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11610988677) (lf 13087522846) (lf 11610988677) (lf 11610988677)) (node (lf 7852171315) (lf 8265006123018195828766) (lf 7852171315) (lf 7852171315)) (node (lf 778327) (lf 698134917183275016) (lf 778327) (lf 778327)) (node (lf 140754200461544) (lf 7231871352502177021966) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14429642899) (lf 1080959579020197934) (lf 14429642899) (lf 14429642899)) (node (lf 1548443) (lf 95669054717996) (lf 1548443) (lf 1548443)) (node (lf 7986815079) (lf 738675560972320788) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 8707754997987748134934) (lf 3408145) (lf 3408145))) (node (node (lf 125906229469349) (lf 1008923970718318627) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 7822284274044454305838) (lf 15503909063) (lf 15503909063)) (node (lf 16175177901) (lf 1130517868833275972) (lf 16175177901) (lf 16175177901)) (node (lf 3547567) (lf 1153052357631524902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 1008922871206674448) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 123158187999296) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513108) (lf 1153049057083326472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938911367) (lf 819747502097350696) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 9298122870339612098590) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1153045214564942032) (lf 1044920334828765192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513899808129212) (lf 8560226076996030562318) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220745) (lf 1135006073083625524) (lf 1220745) (lf 1220745)) (node (lf 532541) (lf 7822239236948668891180) (lf 532541) (lf 532541)) (node (lf 16577781959) (lf 738675561106538518) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 9076545771971115532324) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 1135043456478969976) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137731724) (lf 8855401021365870575662) (lf 129757137731724) (lf 129757137731724)) (node (lf 132507192058031) (lf 1130534361642156102) (lf 132507192058031) (lf 132507192058031)) (node (lf 3424597) (lf 1153049061244076102) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 100066497314832) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 8855193846986918133790) (lf 96218744414351) (lf 96218744414351)) (node (lf 189124053827668) (lf 9298239982621621616704) (lf 189124053827668) (lf 189124053827668)) (node (lf 136905775538391) (lf 7305649320498383061004) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 9150368779262130241576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 1130493675819008012) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281824) (lf 7305658332095684329492) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 157236471259150) (lf 13087801408) (lf 157236471259150) (lf 157236471259150)) (node (lf 12953575599) (lf 131952938975276) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899561) (lf 882795697320525860) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 9076734923155465437220) (lf 3309863) (lf 3309863))) (node (node (lf 2751782921) (lf 1008898681950502928) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 7822284277342989189172) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 140754334580840) (lf 141303419363561) (lf 141303419363561)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p36429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145c3518573101e1c3c3b781b1047e42427e3c19d00b607d42ab855d0ac207b40c080e707d2056400a802302ae118420990a71f923f1c784820d1f563d8a853c4ff09e20eca400c4db00b2018c02e82751da209dc4008ed8a13b0224031805d00ae015475a8fab1d3520060ce82e90112018c02e805b02b23a6c83881f30ac2155c76e8ed50d4a2004848c3cb1dad41c6044806300ba08541068ed51d6a3eae1628e9c8e8f04543a387a09d3b0024000853d0d5a145c84e44db80b20ba4077808900c20174043805b073e136c8378e9d1f2636947618da70302039c1f78159002a008c78081570886117c22b8fb109361a9485183b30a6614a429b86bb04422c7a74ec2e920de0f9c75f8d251a460f8c1cf8ee1078a13f42af85551d9a1a941e4849b020a107421686bb0cf6323a26dce9d00b20ba4077806100ba016c8488da51d86369c0c0827904e20fbc7d58157020604141ab849b071e136a7d5c06101de017474e805921223b0c0448f9302b23c040c0827d1f5a0fbc6d38da5073e017c221845f08ae3ec424d86a521460f4c7d588011f5214a41d98057095a3d5c0c8823f20e1428e20f843121320b247d75091873e0224030805d00b60f9c75f83e507c63b2477083c50abe15547668ec50d4a20041e58ec69dc3348c69290909dbf12c424d4e9d85d2016c0ce856303e603bc044805d001200040ac90a304ea3a7413b8215041a3b8476f8eb70d5a14f484f5099800e000484c474790961d1a410c849104142961b78190906f1c6441b50a38ac60ba402d839f078a06742b181f305160514850c4070321427e28b82c5213b15cc0d9909ba12a203a848c4570792126a400c54500160024288858f0ae62034385c70b100219d427750858fea1f1a02cc05905d203bc02f806100c6016c84290911e7641bc799509181de0224030806300b605648488f9b033a07d42ae85571fae1dd47ea509181de018402e805b20de3b0c780818101ce008c0ab844308be41643528fb0a10b0164174808900be0184031805b210a426c798819d03ea15842ae85571e863d048488f3ca1370ba402c908500be018402e805b20de421e1f38ea0a10b0224030806300b6056484290870302039c011802507d6055c2218f0f1f4f3e9c1c8909789ba064282cc42520b13c3e02d8007000207d40f685610aae083484b8f0f1fba3dac21286a5058a426608a905308f5425e00480010a2a1dd47f28f6f1e221a8c162842508f606cc3f2909590961dba848c6a320a1421e044806100c6017402d8ec11d3606740fa84250aba155c76c90871da94216044806100ba016c1cf906f07ce0f948485081888611ea83ec4cf08f9016683e82e901de022402f806100c6017402d805920fe42041f383e51d423ab40ce856303e6085475487758d5a414238ec71d0ee90166077806100c6056402c9085212a3e6a842c0ef0112018402e805b073e425c7618f0104fa10947d690871f5215541e2844308be42147d8509780b6067413b82750ac63b8474e81f3084a08548438ede89b7064426d8fb280b30564057806100c6017402c90951d82425c0c08190a12f018403184dd1f4d4256044806300ba016c0ce827704ea3b6474d8425210e3b542ab9093842a07ca02cc15907460224030805d010e016c1cf83e707ca0164848ce991d9210948438ec50aaa0f14221845f210a3b3202cc39f033a09bc2b181f3078a083409f8059211f00b4846c1670159422e2129086a11309cc1378356a10f002c00085150a7a1ab42b9904f075542163529058a10711ec82a83aaa1033a9413a8f308fc320943f347618fc21d8283fcea704ea3cca83ec0ef0112062c05b805f00ba063c838507b8046055a838c28720e20a2c579817b094612f4393c7610e4e1fdc26a507984ea3a8a83bc56103e541d608c811d005941ce2588438a0bf417c26a5071850e0a2c53a506f833a158c0fa4737907e1cda828c53d20a141b628a851b0bed1d264128748903b20fc40e506b8c42197a834d069197216fc5cb50698b76171c5c95053a0a61d1a833c6c10dbd419642587c2a0c7158c0f950618eae1fe23c5c8510f15417e42787f88fc3216c426471f8e3e1f8282ec7c70fea1dca82dc4b507c141660058001074e415e23d90558f86414e42587e4a0a3002c0008515075215cc827c7c31096203a826c6230839412e31983670d9520a641485f28b1b13c4347458b8b1613c42c650498e46215242cc5590d1d20a642c885b105120ae09083af08811c86390882aa0670da48195047a016213281fc365207d4116188834b0505410e0cf81a106ad410636083790b8e1b8281fc4a90c661b2a81ec7b70eaf21443ab503b86c20d745c150398742126a442c889110a00b281bc0bf0382096a81ac1090c5610ea819c4a920631684366502f855a40b6116837506ad40ae2548170a053213c3db5027836e0a82812c4a90d95408e29983b2a0431db43dec8490eed1c9639287bca03f1c2c40084eea03b1ba44308795905a1e523c8c85b0f21406e07e802ca033104c21d5017837a0882427c851109d40561c5901382fe40463da900f90b61d82806c8630ed31ffc3b4500b90b62162804c38b200f216442d87b4a00b0d7c1c580b720071eec0b987238e461d72800c0b702e603cc7ffc75710a21cfa7fec4a306be05c27fdc4bd02f9) (ReplayFast.packedGroup 6 0x3a8c58b85870846149c75744318156017402f82751a3a09cc0c480af04de02b468f819d0112016c16b802d00aa414475142d7856604047cf90888207158c0ce80ab011202bc02f805d00b6136c0f9821520a23aa2055c0ef01120184031805d00b6002400082d702063b4c7cd818104ea067405580e70eea008c7ea84311fae15740fa81f1060a08347ec8f690a7e1a8c28b8573101e1c3c3b781b3058a0564786443180b61dd47ea8dd51ba6172c1fa84c902ae056418082fd1e1a0d5c7d5838f1e023da2081c2d700c2018c02e81031d8206047d343d3885a10c424d427f899e0642081c2d700c6017402d819d04fe040c76c82770aba1dd40fa81f11daa0c1476e853f0d46348a081c2d700c6017413f8103060a3b743a386990d461a7c76a8edb0c2e155c10a83d28e8f0b5c13f806300ba040c1828edd0a8a0bf4180819d00b61d1c3ba8d231daa07c42788da48e8f017403182fd060234ac694819d03be1d1c844410385ae09fc765827f033a0b5c02d810303ea07b429d8d2282070b5c13f805900ba018c0ac8e9b033a016c0818ed520e20fa62ab81f28207159c031805d1a5634a40ce808900b6056474d907107d23eac0f98b1121123ad427e85610d76040c16882b69d970674031805d00b6056474d86a520e241dc76e4da580c601746958d290112056474d908b07d23eac76883571d6a427412581c89a47018c02e805b0eea3b5402c8089001200041068eb50a2e15cc40788130e1e1c543b787a303620cb411c823f07120a7c3098ed68e8f0e3c031805d1a5634a404481591d360fa476a8617054640bc1278eb509b30b1458243e98112018c02e908b1f563b4475a909d0a6e3d0a13fc2d700b20224031805b030202ac13f827501ce0fac1f480150046059c0ac8157060a0c0417e87750e8e3f947ed8ddf0d4613623a3c05b0eea348c6f18d491bb21a943a34d2380b61dd41ab84d90d4a348a3bac19d0aae08540f84747833a422c7d58dbd1b0a14dc10690a90396107c15c874689b300240008357071e13646d28ecb1e021dd47f28fdb1ede3cdc78847759a461dd47ef4f01841a093c14c47758a8a1af400480010eea3dd428b8573101e1c3c3b781b305720b1c1628f131e1214cc311842d0cc93b2e1c790969a473c546918fdc9b4b185c10a82a09a4706748458fab1f963dcc29b820d1e8509fe16b808900c609d41f58443033a05640a58f0f1f8d02ae055827f01cd1c2e33e84e30ae50f4e293858485af1c2c1cf805901de0224030805d00b6348c76182d70d4a3ec422f855f07890b5e0c081591e020e7c057805b213e0b5c7658fa885af0fc47d68da71b4a016c7d5908b1eae3e4c0cd80570a6e0f4c07390a704f209c416b81031e860d5a1e9c3f11f5a422c7c98fab1eae14dc02b83ef073e008c1e983b31f5f12c41ef43d38a6e015c0cd8da71b4a094c0e682b90e8e107c21383d31f5e413424d42d78a6e015c0cd8da71b4a016c13c827101ba0a1485381cd02060ae41ab874705ae109c7d7509f830205647808da71b4a0e7c02d844308ba115c0a590591f262c2c24d90a31872109c7d785330766005425680e71dc30a2c0c84d238e16018402e805b07ce348c35286ad1d9a3b14764c45f20f1348e385805d00c20f9c0ac8e99073e0164044805b1dc20f9476490791d8a348c7d5908b1d623afc0cd80570a6e0f1458f90a90396157c848c6550d7541e61cf8ecb8aaa0f12691c05d00c20f9476483e31a4634940438ec50442422c75f80570a6e42a41e4841f09361d1c21682c91d953b86385805d00c20f9c0ac8e990886117482c8ee11d7d3f9e156830889b3136424d4f9d86c20e2a16bc53300ae093c16b81cc9e87093c0e44f378a7e427a74ec6ad0d4a3f9a74ad0950f41368638a87e708f51d1e00380010e8e0caa385c56300b61c2c837839f00b62002385c05b0e16158c593c39f1003052c1e2470b8ac6016c0ce81f3050a016405b8b5c88b320943d1405985d203bc04480af00be0184031805d00b60024000805908b21c2c79d8ea51e6e3cc413a819d03ea07b429d85610aae08347a18f3d1e46145c3518573101e1c3c3b781b1047e0f2c79f470b85d2017c030805d00b61c2c799907f20dd1c2e174808900be018402e908709b70e7c02f805d00b606742b1906f03e641e41e283e707ca0f8c68f8d1d1d5a09bc10a820d015a3aa474f83c90936106c01680551d3a0b1474a445985d203bc044806100c6017402d84db08b23b4c7cd8275033a07d40f6855d0aae08340ac8fd71faa3da47d58f0c88b3136c02c82e900c2018c02e805b10023e446d08ec11b460e740c0870b01ce0fa40ac801500463bfc0ab84590a520f24848445980c2018c02e8ec107d2368c6d08089010e3e7435683c90936116420990a90a6614dc7d186bb0442109c59350a9873a0eca385c06100c6136c400805d1d8209c413c81811b463684174805b07d21c2c0ab8103020a0d5c7cfc49b071e136626c81908e17136c030806300ba200476080591f2203741f4827d1f42368c6d0808900b6002c0048001027e429c7aa83c9093611647d2854507963e7c2c7823f0a3a06c4385876ca14f0e740cd8057005942461d98fc98826126a400c4db00b20ba4044806300ba016c0048001033a20040fa81ed0a7615842ab8fc71da23b7476a820d1d6a)) (q (ReplayFast.packedGroup 6 0x160a755c423084e3d947558ef2a20f1d5c3b15093a20e424a888c23506ad44361cf83c4a20f15548838b27a21a2c9c7924ed39da61f0a887c2b902454436174805f012a1cac398872f0e52212c3d987f510921f0c3f587a50e9a03de19582b901ed442e7c086b51efa187433e854509b5442634383c4a1ab00dc86140f780be021c07b8f65072a435207bc1250aaa0e7c1e2844302c211ec09a8055083e03dc0914695806e0eac861841f1efa149c34a51078d321aac7c08f7d0a4e440a882c5270cc943e687c8f76a207155c10a86150b0944060ca854f03b5424e2ab819d21253b6e0ca82ed1db6025287fc397032a153c0ed83bd05d2110c3494f159ed2018c7bf8f1521e143f63e990dd03b143e67b490f91eae018c04a90fb8e621ecc3ea8f0ea1f33da4031809521ef1cc487ac7b30faa43ce8788f7f0aae06741dc8f25060a424a878c3970a9611241de50ef8d663e021dcc39708960ee2876c2770ee9438e02a8160a1b30ae41954f4980b6438c71b807700e601d40388f691e4a3d5c7a48eb7040206541cb844b077a1f4c3fa877f102a07642b9857104ca1a642f490d8a1c7082c87150ada15a1e0283fcd2320fd438e7bc90e3010602047ab90eb1e49436686c8f7aa1d7150c17686ad20fe3b4486750e3a1c63da42a0805b21d3430404950e7909243963948092a1c73da40198ef30a820e5c02d86ad1f5a203442487cb077a112c870c1591e49437e12a824d06ad43763fa877e9e973d2c3e050db90961f0c1d450d9832a076c85781d905d23dfc12e855910b2140e28185e6a1af0f5c7b290d5806e0ea2869c5111ef21454868c3d71ec9433e2888572a19b431c2b950cb8ae6432678690c79d4a2032862c03302b23bca861c3950a3e108c1d550c18e621ecc3ea8f0ca17f0e5c1dc50bd872e1f441dc4469873e3ab2233c467092211a285dc41308c942e631085330a1942de0af8ef2a16b10941d55023873a408a859c05f026a001404950b1806e024a857c2f920fd42b63d988170add42ae01a80311d01428e1cb83bd0266427e17387d0a13b152c22883bca1173eb40319087902a024c841c7f50e5d0c3e2af807707890c361868343061d36960c98da4a0ff06547ee5071832a0bbc10081db1da215d2831c77b20a320fc39d504d832a07fc0ec901d9db2024a7f2c50b09fa09d403d81f09fbb150c03581da9fb7065407c82ed03b604d47ecc77d05cf20943a84121837a0484171c2e706760b8a7ebc4bb1fab1b9c7e5d00d02f93f1e04190629f6305142658464969b3ec4603836b16993ec61b0835b06ba2d62334c19b009e0712331c66909ea198a3c6c82d0f193eb62a085729f571abc7c04fa98a6e07327d3c42f09353e7e05380c09f37188429986609f270e0c1834f7589e213cc2f34f6fa03a09aa7a6c7b3102d3d2e42487cb1e193d262a085431f353d1e05380e69e8b1b0438146958c421992348c69109fa1a527a1c19d0ac207d27a0c8650f630cdc3df87b09e7f217c3cec8470f393cf6347868d060a118a79dc4150c513ce642588309e6f067c117802c9e673c3478acec101293b2e0318eca9e270bbc0ed4f11803e1432787c54f1e1b0e5c1dd4f0984fa0a82780c39700de0ef241ac82510693bae15683569dbb06742ae850c9db7076c76cc7bd0e513b5e19f849a9dab131c1fb476f8ede3b4e425872a9da31ef44064ecb872e0eec0488ec18f9621243944eaf858a355a3efc8470fbd3ab602583b28c4f1434361862709353aae02a83b29d530e541d44ea7872e0eda752c8490f953a8e24783da9d370bbc58541b1832606c26e9c6c31ba537561ca85150751374e311849a9b4b0b1428b803f036534a628a85729a470cac68ec77710921e7a3d1c65b0db91d2e0a284cb0311191632b86450a191d1e26a871987161ff43ff87ba8e2b1b04259864d0dc11c3e21381708dbf12d436f470d80221c3c38644db89aa1ba4108d00b0fed040e0058001210502b629582110b0d02ae28b81b0801303bc02f806300ba02ac0568f3b1d4a00241f58f40801302ac02f80ad00c6016c0308f3100ba3a9413a87751e7a1ab4055805f015a018c02d80611e62017475282750eea3cf429e80ef1e7600247a280598722186415040098156017c056806300b60184798805d1d4a09d43ba8f3d01de3cec02c8089001200041068f230a2e15cc40788130e1e1c543b787a303620cb411c823f07120a7c3098f3e815b02ac02c80ef0112017c030805d00b602b47538f3320fe06742b1906f0eea07c47a3820d1e4a1ab408183f11e950b5e38c874a82073d1c29e85170012000482885731e72203c409870f0e2a1dbc3d181b303620cb415c82c5058e08e411f83891dd63d347a4829f086a14cc30885bb0cd2199c34086bc815b02ac02f806100ba421c05680ab00be01741f383e51d5902b6055805f00ba016c056877505ae0f9c08142d780b606742b180ad03e208343ba80ab00b2022402f805d001200041f38ea91d3e14f428b8573101e204c38787150ede1e8c0d8832d047208fc1c4829f0c263aaa056c0ab00be017402d8275015a1a6416b81df020610c630b858a85af158c0ce81f3042a040e3568ea8815b09d408181df0156017402f8d1d1a3e09bc1398563033a0e7c04480af010e016c1f180ad0312058416b8431005a3aa402a811d0c2e) (q (ReplayFast.packedGroup 6 0x3c941c790c30546112c7b2857d08f60e7475540d7904e035c7b4911704aa024c39787f50efe41f47bf8f131eae095406b8f69222e024c83e8f7f0e5221243a687310f6621143f58555073e0eec0ce81f31e2a0ba475b817910023c920bcc699089a04dc0bc847b08fa127c885507d8e621ecc3f5872b10961f0c88b86990d623df439dd081218644c206bc25521de3dfc06b90db1ead035e12a83bb21de3dfc0318699033a155c0f987751e2a0ba412e90f31d6e1f4c3e587cf0fea212441f87a50e521f8c39d8063065a024c1c4800301ae05dc224907d03210eee12a86990afe15ec10a8f57032a01841dd8f69073e0f1488a911701261cc439787b30fea1fac3bf81db0a9a3dfc88dc6b121023df288bd14d2155445617782ed222a3dfa1ddc2151eae018412a90ef07763dfa86dc06107770bbc86d910084ab0eec12a8e81229244d2882c58f0b4d436e3c087b30faa445a12ac3bb04aa44d23e3c0f9026909561dd808b011207dc6c48d87033a155c0f881f3070643b41378f7b0d2a44ec7b290db0f8e0bf412a83568f8f3dfc2a28f251efe1134174830b0d4a0ab415a911b0f8e1f0c3fa884b10861f9433e847b0c3a441288dc39521860eac882cf7d083e441286dc557033a07dc0f8826f03e636246c3830304ab09541c7912b05451a568768f7b0aae06740fb81f104ba3da488d90f30a8e1a547bc43bb8776209e030805d228e3d5a1ddc3bb1efe436c7ab88272156453a8a8d12b0b15209e86d8f57104e3da41dd8f7f229a453e80e8f138a9a065478950db904e3da48a48e8121b645362aa839f1b12361c017803700663d94779852907660f541e2842f224d436e41390db1ed1452e1cf852900a20ecc1ea802d082e126a8a4c0e9228f3c5475b50db8126085489d8f6521a30e5486d872a9e2b09d43ba4827904e3c5401b90d12155446627f85010059445e0318f0e904f018c1dd8f7f1ef2209c7ab91031e4a43147bc8063104e439c7ab5103872e0be484e910121bb43743e94f1587763dfc0318f1521e1209e1dd8f7f0a96018c3ba821521da09748798f7b0d2b1f4c2c787f5104e175c2f4858a89d7017c04943bb87763d5c8818f6909d60e7c2a98d891b0e00dc8558f65078a115422d83d5093513ae03080930e561cbc42587f50f861dfc3d29119222e01840ca855303b60cac275854905723dec34a86031eca45162948582a27b115424d5103877643ee7ab806121f6018488151278992126a881c093000a42f487cd0c51e4942f603082ed089604d43a88825217943de03090e79e1e3c5687387ca8777154c6c48d87033a0eec7b4821503e207cc89d82ff060a3d947928395006e017c049872b10961f0c34a90c307563df420f85270c42197c1bb9088877706742a98063042a07cc17483051e4a0eec0498005089604d43a888250fa243ca1ddc06321ed03de2a38f0c812b3ddc07b8f15012a07fc7ab8557227a0eec7b44f15812a44d4881809589ce138478a8f7f012a449c7bc90f90aae143c10a8586a2873e047b286b50a3e3df278ad0ef1e29449e78a851922493cce03190f09e2b139c2708f331efe3c5404acf5700c2025439787f50efe3c4a799c4e11e663c547ab806120f2117c76d8f249e2b3ccc2aa8f150a1e424e10a860f0b090c0e17f830306ad0c9e15c8389064d3cce7b4806309c23cca78ac4e709c23de428d8f651e2a44ec8498f7f224e018410a8f56a24f025439787f50efe08547898f56a12715541ce83c52276117c792805f042a3b6c7ab4f159ed2424c2a98f14a127018c7bc85191efa025c39887b30faa43c47bf862109ca1384398872f0f661fd43ea877f077a43fc221844b21263d5a07bcf77224e03da89cc05f227144a62a59128a2830f5c85548039096200c277513f8fea210a88dc52503ee446a89bc19d03e5449e8939134906f20dc3e35127a24e44dc89ec555033a07dc0f882751d6e017489f8f650a5244f289fc037011e1cac42587c32186449289ec5552256161a884c555073e07dc0ff8f57033a44240f95137a24e15540fb913b1eca00dc8818f5700c244ac2c28527226e3df2881d1270aaa440a89dc5550a521622881c19d03ee07c413a8eb700ba440c29485271eca3df489cc037226f430c769808ea207440c7c0513583fe3d5a1ddc063072e07dc0ff8f57033a0eea899c00301a944c62948f64a253018c1cb844b22520ef2897c7cd1e1d44b62c2912b8c2a3e02126c04d0152093406051298f961f4442488250e521d4404780050269449e7b48063072e07dc0ff8f57033a155c1ddc1f121da09d412e8f7b1d6e151c1dd87cb0f9e212441f87290e760354001808ea10315541cf83c51d564202892cf7d0d6a3e02755c41f1d55448e0ca80610a9a3c4a04bc0950002025a890c395006e0eaa88dc58521f3182c7c050938d260c1479240f79eee43e48498f5700c215541cf80950e5e1fd43bf80f72236447e17682ef1e4a3dfc88ec45f0789446e0ca81db164f15348778f7e81ef2c9c03080950e5e1fd43bf911901ee3c9462082ef1d923dfa07bc061012a1cac42587c30e5e1fd43bf91190e5221243a687a50e621ecc3f582ed01ed2c9e03080950e5e1fd43bf91190aaa2c9a88cc0610d321a943558f811efe3df42939113222f0bb483c911588be3c92889c1950aaa076c2a48f7b0bfe) (ReplayFast.packedGroup 6 0x65407b826521f9434e07480909e9338dc04490d321ae3d2286cc2e921b1447e39887b30faa0224422c5411e191c2e40b88450e151d4e3d987310ea642ca88ec5130d4e3eb288dc0330125445e06e802ca18b431404950c98a8243227a6c7311e9a15c2889cf4d0e613b4e7698092a217116c89e51098f0213bc3d9880a87df0fbc24d50fb873e020488e50f9a26602327edc06b1fb543d6258843aa1e7087c85e43b380aa0ecc219849a89b712ec26d50ef86fa0c2a85ec6030b0d42de164869f1085206e425881a9eef012c691c21f01392c9e28f84290c79210e0ff82ef1a463c4a3d3c0d50e73212439c41379fb642da098c85b0f4e0cda044cf77011204dc0418f5700fa3adc03b8e3701023c9402d8013003a42f459381308ea315fc28641318d320bb40ff81951db6076c07487770efa3a0442488250e521e7c3a88093065a42cc0028037071211340988f651efe05dc1ea86b31086064285ecf5703fe3c9417690bd0a923dec30190e11eca00dc049872b0e5e212c3fa87c30efe430c7be8f810a4e444a870c555228942f60ff82ed032a155476d81db01d21ddc74088490e52024c01b8f650a5244ec2c18293018104de04481371eed41ee07c9059884a010408a4ec9884e11ea755c37505c9210e26384de907718843464831a0f603da09bcf69026e01d47ab854f00e63c94176839700b643821f4c44b07d11f9630e907c826f38dc7b4805b026e01fc7ab815903fe3bcc371c03321cd1a560668eca87d30e5c1f444e986ee0b7209bcf251c6e3da41cb805b0d2a13a422581371eae0fa60ff83e8826f3da4792844b00b601ec75b915121de3dfc2338f3305e21f4461d882503ca1d445e480cd026d13a6792805b00421b8c7ab85571076162434c84e91efa1ac47bf82f1225113a622583971d5611ec3f287e70fc6212c412884910621f44396874d077a025c04784e109d2001431e8315026920ee29485271eca44e47be46e383fe153c76d46959e4a0e5c02d81f7089608547ab83e98a9e42f40f9c2ed220102267bb80891c6e0fa40f944e7872a210a1f4c15d0aaa0e7c1e284431e4a087c04e83e90096011c7b28ef3072a1a5482c86990b12149c27341f3811238dc0f98f768d2b1a5434c90f483e707cc7b443e985d20bb41f44695a1ea0254287851b10763de20f9c1f30d29139e7798f7d05c61aac37141f380da139c04e80190096011c7b28ef31d921a648798f570896155c0f982e921e93b26273809d008e3bcc0258f65003201b41cb844b21f23d5c1768ec921e943e62ab81f30b120ba4287809489cf01b42734fc7833a3f1a220c68706190fa67ab819d07d110f621e848b0881210e212804108f61f943f4884b0fea1f0c42183ab09c619f21ddc06f077543d607c8425026a11ec3a987b30fd543ce176854f00da0e5c870c44b077a1f444128751026a03e485b50db8d0e119a85ed0dd077941ee06a90510f9d20ee3528f811efe182c41d4ec98d561a947c08f7d1efe1854293883b8aa61612273c39703ee085c7ab81950a9e0bb427381da904f1f0c425806f225d1cee7a38eb68dc70b24608469582ba3c92273c7810f661f54139c44b0779035e022809c812b010421280f9075604d43e0808b90921d32044cf77012a022c88b80d709ce13840448e81001203a48a48eb71eae07fc826809304ba1cbc3fa877f04aa076c79282e9222a060483d80e681131a5434c808b0aaa0e7c06b873b03ee02240ff8f57033a442478a90ed0eea3f1c13988270dc63c92413c2e91efe138c2708125089a0c2c33e82ad056620ec42288490f661f8c3a9847b026a107c07c8ef3009a048a39dc08b222e15541cf80d709ce138439d8f5700c2024c39787f50efe447c0ed473b8d2a022c88b80d70a1e138c270819d0e763c94764809300ba209c75b4ec99d923dfc0ce86990aaa0e7c27184e10e621ecc422821503e60ba433e84430789209e6c48d87014e0fbc8a591428e771a6488b805f01261cc43d988450e763dfc1788801889a19f239dc7310f661fac34c911a8d2b022c06b873b03fe1a5239dc82701ae022c39d8f251d923dfc88b80930e5e1fd43bf8f130d291cee06b808b222e017c049872f0fea1dfc12a86959eae15542878215212644ec39d425589ce13840bcc2ed03b5022e7b4808b1d0242ac400408b8d2a3da4031825503ee022c0ff81791ead09567b480d709c6138485e82551efd42f68778694900345247ab81ff100141f63e9913f0cf91cee83e8f788d2b1cec34a9134a10309742eb507d8a363d9234acf690e76018c34a473b8e763da2400c06301ae1384874473b8e76035c2878801000a00cc779907d1eae42f4870507d8aae44b2400c063012643dc39890f51ead1cee10a90fa877743c486e8f1284ab018c87884490d4a1f4c3e587f51092210c394867d01260bc487c40d781ae022c04481f704aa07fc7ab8557229243b478a8e8102f23da41cf83bb0dc70f1422e83fa8777035c0ff8f5721da3dec12a91491d0207dc044808b02f23da48848f7f0a8a155c0ce81f305d21a64792844d224a187433e883d1076212c42487c30fc61cea0bcc557033a07cc17490ed1ef61dd413782730d3243cc3e687d30f96212c3fa88490f86210c3f181791efe112423d847d093e1b8c88541798d3236246c386b105fe0c141818f7d21be)))) (q (q (ReplayFast.packedGroup 6 0x1a943568f829093019c4244f7f89220fda75dd0a90a663aea7bec2e90d2d3dee06a906303b13de63ea8f698f3e076279ec2771db715740f8485b89120fda428c7490021212e03386a3109317bc41f484780de43fa387c4a30e1d041681c810487670e741d948438ac23cf2420c06d214520fe2a19070905b0184826482b83fe3b6a412c36920010ea61ca83a88e77150c39d480b8a8e435a404c0611085201e10090ea900b154487947ff80c242da12ac06b04a91ff629290928feb0e7485c47f380de440a3f8c397213907ce03781f28157064c05547a38d821e8a3dfc4b1105506be0c981ae836b064c0da41ad832606b20d9c19303650e961ca83a4874f0e541d341dd832a07720eac19503a90ef61cb83bc83b306540ec41d7832a075a3b5c7bf0ed51d7e3df875e8f5f1ffc3d747b38ffe1ff2389c7b30e251c6e3d9871a8e631ecc39847a98fea1ea238bc7f50e2d1fa63fa87e88fa71fd43e94741905a1d0207dc84701f51e6642387988f5b21443d6478390a21e0a3ebc85b0fad1fbe41288408e8720fc3a147dd907e1f7239ac84b0e691eae42487aa8e13212438444ef901613ba3f6c80909dd1f6e40384ee8fb3201427744878fe6121a3ebc7ed090d1ebe3f884868f5b1fbc24343c78fb60f1a3d5c7d7078d1ea63ec83c6866f1ebc19b47878f560cda3c2c7ad066d1e0e3d4833684571e1411547438f0608aa389c787045503ee3a180fa80231c4c00847118e220042384c70900211c5e38b80108e371c6c00840f780d203da7b2c06f22010c3e1cf830e9eaf066c7d44f3b8d863cea787c06f1e1d1d2e0b1874a8dbf1b0436f4da5840e3692056c5570159041e0b281068c531b0c3144237833e08da0f8c19d03e107be0ce81ee839b066c0e641cb8336072a0e3c19b038d07260cd81c883db06740f645978d8a165a36ec6c10db91b6e36086da8db31b0436c42b783420ada20ec3a1083907160cd81c48313058c0c446e18d821b82792c36d20491c2e03f870a9e2b157c87d4ef380f63c52768c08320dd3b2625a90409d6f3d547b185430e993ab61a5834506113a0601684ff03e10ede2a08397219a0eda397c41308c10f1609d802c83eb1c1c3268704811307d40ae808883b7150c0ca872f03b50b4e1698356811307d40448f25078a01b40328f691d6e158c71bc075033a084c13a81f0902f14cc1e984688fd701d404e47818426027223fd0c320aa11fa3a9c5eb0ad904de03581950f8e3f647ee408983ea3c947ab806b0ea602242a18201026e0e7c71b81f4878b3c943a9839f03ea022435683c51eae06542a1820105da3f743c087b30fd6205c69485731eca143c234841f08f638de221844d061e3dfa1e2c1f50ea601dc1cf819d0ac6084c0f8827704ea0f146c4c4c907f5361e05080d491eb01041f447e78a7e1cbc85747e3870640ba3aec75d066e1ffc3d747cb8302039a3cfc7b30f0105e610081788ea707d40af8752875300f41d447779da215c23a9cf6901121ab47798541072e07d43a98f2508960ef43e588490fc611ec20f8427084a3df47b28533073a3ab23a9c15d03e91d360208d29209e0fa239dc2010d463c4c397ced10ae51c2e0ce830520ed1b5686385708d271c343e641f5811238dc10581f48b2b1324232445b84ba035222ac4cd07e90fa61ca8515216907d61f484431c6e0224356879f08aa016c030805f00ba3d5c7928eb7033a158c22f82751efe07d417481550e161ecc398809700123d1c74044559d9205643cf80890d5a0fa471b85671e4a1d4c7bf845501063d5c1109115163e1a1c585445587d20224356879f1c6e3c943a98f7f11ea157c22a845b1d920e7c6c48d870e5e1a4c270853d0a8615dc7bd8f570bd209dc0fa86870bce1654181849b1f020e3c36a87008d270224349873b1ec91cbe3cf80891c6e3c943a98f7f0abe1ab41f48443101a204c40a8849104a1fd43a687770fce1cbc0bc847d012642cc7ab84cf000a0ba47e381f502660a2c0bb819091eb02242b3819d1eae088488a88f50d0e237a764c79f1c6e022435683e908863bcc88d87310e5e1ecc3fa87eb102e1dfc764847d1efa133c0b0845f01023dfc29f8f130e16433c2ba8f5705d23de42f4819d1f8e158c0fa828b1f021b44382479f9c6e022435683e908863da41cb854100c60ef434987d30f963d943fa8849102a1ca4867809322823de2139c39704e50fa63cf815907d11a4e01b90871a510fa671b90d91eae0184044854307d21ab4779911b0e5e1fd43bf8f131efe157c34941059ba6126c082841c8f3f38dc04486ad0ace3c9402f90d91eae08842a182ed02f243ac3c087771ef21ecc42488170e521e7c2ba8093065a17a4855838904ae0a8a3a9c44d0ea543661f490c581063eae1cf856307891e96080849a8d271cbc3fa87a50e621ecc40b80890ae6433c28785131ef23df43108f810d5e1b4434990d90cc13e9e2198fa68e7702242b990cf0a1e144c7bc8f7d0c4210d485c85af1f56197a1f4ce371ed2018c1f48f25223e43121f4ce371ed2018c1f4844b1eae1cec5e4827521f91d4e35182f10ea61c2e29f870a9e93065413281d887570e541d547c3832a076a0bcc1950a8605e239dc25d011215041cb8e3700c60ef43e588490e521f3442587c3012e024c00290ab21463d240bb80cd0e7543f613b83f8a1af) (ReplayFast.packedGroup 6 0x3a44050803902ba3d3c07c90a2a0df145c6d28543212a203c826c6ad0ae53dae0af8f1703ee087c10c8feb1f0e150c7b54f8383663e1a7b6c041072a03e4428907a9e970e447fb4d23899211824ccc6071fed05e60bc81f700e202740248f87040e07e47f58ef31f6d05e60bc8fcf1eda087c7f58f4b1a4505e60258f6d04323e1c10f8feb13323a4401d851704263edc7c18f172126056c7f98f4f058e01ac0d9902102f13e0e7b6821f1fd608647c38f831ed7369484a880f1ed53db6038815f1e2e3c247e7804120aa01247c38523058a06cc3b8874920f63db2784c04b0139348e0388f091a463faa7c1c53b0a8638dc7db4f0980e2027410982191f0e3edc7848f171b4a1dcc84288f49e13056c7a7806b05da1faa4ccc04513323fa4784904d20de084c10c8fb71f0e150c8388f831f9d41c628b85430ae2203c409909508b2369478b90931fe61ab40ad82c706560bb47a7506f808a4156038809ca09b029c02282071f0e3f6612880c093330114038899903ee02724ccc071008a266404e4f838086145c2b88f81901e41947544f6d82ba3d3a4ccc2131f6e08647c383e71fc22664269876d1e9e36940ad8f169e1317bc7f884211f6e080403885ef1fe209f42108fb707e23f8478787d3102a150c7a385e91ed6062c7844f6b84323e1c35685170ae53d2e0248047008a3e1c78b8e91042e1f2438e8da49e5f150c10181d894cf299c5358f2d88da298a795c3db1db712241fa428185023b6a794c02d029a039a793d06f042d3c8e1c2830a9d073a0c753427380da09ca790c63f0a19139e35284e69e3f1874861867d0fde1f1277ac39103213ba63c687849dc30ab416e4ed58ac207c275ec2b51e753aee11a850c9d7312441fd4eb7a09e15da75ac49507ed3ace2a0851521953a7e26681889d2f413c2b64e878aa214942fc85849083153c1cb8067032a03e4020870d018a21021d3c041084a0e9a741c7e10fa139fe3ab8ffc9cfb0d7c1c590070dd139ee3f0847c9cf301ac0bc47e78a2a1f9a73ac9e70aed39b6094870c8dab3c342f786d493cf20344cccea51e1d212e82a83a48fd7145435681da8f03144c3548572842f00f46ea41778a3e0eaa09bc4cd070a0622051c0a301a902560bb8095008a057409b87811d3e3ad4225806d02be3a5c10b8eb105da153c3e3909f07791e060bb813702be1e04044821f109601a422590bf14aa0fe43e886030fc2162c64686990fd5212e09b815d02ee057c04a8045042e1e047748f1f1e1e1f348328e830a52149c7908f2d1077010486147819d063bc429485271ec610f41718fd91ee104de09b8075012a01143c047eb880211f209bc177012a05740af87eb1d3e3a5c75c8eb1026e3ad23f5c08907f220ec032884b1eaa3d64776844b0a8203e435690bf14aa1f4417387e10f8e11f41748401191a210406685e10fd5212e03282ed109608047b58ef51e1e112c3e882e70f8d212e17690251ed63bc435688071eda3ada41dcf231dd23c9c78f86ad0402150c787874d1d4a3c8440683d7219e3ca2269c2ed204905de03b902f1f5641e41878095008a057475e809d107605dc42584cd07f505de0bb84d2909727a40448ac708022b24424c297032120ee26383fa89a70224269830d07f6131c4f380cd1dc21fae5d7812f1791134e7938f1f1e5e3cac7c0884889a310948264217842e1faa23bc5530d6220ea051d0510e210256051815d012a3acc74f8ebd1d6a112c0af8e97084a3204099c4b107b5025604a90870146216c1ed409581120574051809502be0fe442d8f7f087204cc0758e7f1cea108610980751e7904ce099842108962952210c15f1ec63bc42128a52826739e47938f231e421504034803d1e96375204ac0890146057403b830f1f56057c186842100ca11dc04a80eb1cfa3a1c0998e7a88ef3e0c7ac82f91da9025623b8f531dda3d7c1ca851505e2113404a447785da28ea210cf271e423cbc78f851500ce1cea099c5150e75028e0ae884b1cda022405190711d71028e74f804b1d7a3ad41cb806d089615044cc83bd0f9a1f4417387e108ee1344269815f1d2e03e401c86ad02661c3423d80a302fe10843b5848688ef11f423b86a7083e3aea75ece9f00ee0c3c7d58ebd1d620be4226830d1875212e42590718a52421c7414ed5889a30ea741c80507f1212e4258ed51d0515de2bb84e10ae93a0e425804b02ba022485a8e83039e01d404e907114aa295c22580691e4e42dc4224e8382be39d407590b89ceb39e47418e7b1cea04de10082ed089604da85cca5514ae42e42258f1ea1733c3c22590b78f9e41440348e79014211247eb80d2a16b057c7918f6b1cfe3bc403280a10d5a03e401c90a31eaa42ae03a8780a147065417681790402076c3bc84e50e19427629783dea12710d48114e8594f22abc18e8aca909701dc81783fb099a3eac187815d0112012c04e89e701d641c47418e8510963a1a41fc6a3107d279e18689e714aa28ec097867b1e5d421e03b9078a08b057c21d4d859b06361424d401185ce00424f6c3832089279e18689ed13ce19ec7af82ed05de3cba83bc7170efd41c607582131cf541be8279040a09b410428a8041101e41941d54f6d87ae3db2820c5150ae140be2ad910ca04b3c3c800d0dd1ec93f7635f86210d793f6621282c918113ea67bc8f0e9f03)) (q (ReplayFast.packedGroup 6 0x3fac7f880111cc2382c7048001005e000c01a803700663e1c7e78f170a6e0f347f48ff702023b941289135041a3edc13280d520c63cba080c0a700fa429c08083d507dd3fde0088e6101da20ac77245478a8e0144027804d1f9e3e1c78b8ff1047a3fac0088e6100c614f4898823d1fd6145488187732201151e0088e6100c63fc488185471dca03dc3ea87311fee024a83dcff1047a3fac29e910304a208340e4850f0a6a15cc3548ff29fef0ed41fc80111cc200dc83d4547802239842a380351f0e20ae1288f9e8dab14f436a4547847a3fac0088e6100c63fc429e85468f4f148c85c4547a20643a222ec055212510c6163914a8767149c35a8582847b3fc42a382151f6e15240088e6108623a440189143220608f47f482611dca0f9c8a442618a9200c40749128847b3fc42a382151f6e152410d8f87002239842188e910062450c8818e0b1c1203bc895913d012220ac7728fe10e561ca47a7807d20ca42543de9079223e07643e1845d08ae3f3c13082eb093614a424e83b31e2e0b140d681b3047a14843d888570d9e12d452e454788623a440088e610f4e3fa41ee85291fe2151c7f085551fee161a8a5c52103651e9e0088e6108623a44018914322061e9c7e78529216e14ec2aa9149a1d23f823d3c0111cc210c474880312286440c76987a6a28f1cc404947a78f4e3e1c291843107523a4288fc5231d511e9e0088e6108623a4401891030f4e14ec2aa8fe1228600448748e608f4f14ac3d390b71fd11e9e3d3843107fe0f723d3c52b08623a4488180111cc21e9c85b8fe901de27ea3d3c52b00ae072c3d3824f08623a448a191031fe20044730853b0aaa155c7f08fb710163b9489e8fe9215212c488f513d806203bc765511f8c2e162c32a913d00f2060488f912d823e0b8288fc2ad055e0b3c80c8156a1cb15542c347a78a56004473084311d2200c40e4801321ca1e9c7db50f9855a0c2a872c52b0392015c7f8854908623a448a1910321ca1ca43de81d904ba0f7430b829ca1cb0044730803101251f2e8968fe08863004473090f9086200bc01a911f1f0d10c68a19103002239842188fb721ca3fc42a487cb2286440c3de8ea503b20994772914587ce3c347f044318f9643e430b914322063fc40088e610aae3bcc77280930e521cb4752845901ee3f842188fc7015a161c34c82e91f0e149c19582c71fe53a5674a832aa2870044730806100ba3edc7798ee4a1f33fc410a8fb70a920044730806104363e1c01a87cb220643e40ec82651dca0f9c8a0d0e71fc143e60088e61006a40723e5cff121f208547db854900223984030821b1f0e00d47f4910322563b94053914101261ca43de90ff1e9e01e43e55141802244fc73050f99fd2440c0088e6121f23edc7798ee501da27ea87cd1031fe2004473080610a92450477280ed04ca07643bd877f20a2420c87c51419fe2152488180a70022398403088e3227a06048a0807901ce3f8412e8fa8a283029c0088e611c16382403e90790992452c7e7803701ce44fe12e882ca27b073c7a7830d22730bb4585513580223984017803503923e1a895c54900c203b4894c26501223b640ec50d1a1a2024a881c0111cc2440c8958e91009e44a2895d12b1fd600bc00987a722673edc00881ff1cc144c63e98f0ca25b0f9c77247a78022398477987751dca097402e80a101d2023c3d38728a25700441058e60a2073fc48958e910022398401891031fc244b4772805d01d2023c39587290e6a1ce489880111cc203a4050805d22663e1c0fd8fb70106116c3ba51338022398401881f70a56072411c80baa25b00447309133225a3faa899c07d03ee004473082031f6e09d4897c56303e1440e0088e6122063b94897913184163faa897c0111cc244b677981ff1f6d440e01880e92229151e2a38063006203bc8818f0ca25700447309125225308147c3511580ba44527fbc6151fed44960fb80111cc2082c7f5911f84a2437288ac0f722073b0404747338e121ccc05d510180820b140d950ff80d60bb43e150fd8a6a072a87dc48908c943ce08f9018a1d704fc08350dd8a56072286cd095101e15c286bc413224d4336021852321720b143e4871d036542e621283aaa16b0b146d2832f9d2a0cba83dc3cd1f9d3dae29b81ca8f9f3d0437241798e6e1c42008cf6b1f6e10847f8821300ea05e477280111fc201a407b87cf20a242d474880a121723fa407580d504ba07b4174815d20f63d3a85ccf6b1f6e01d41098f091f9e057c78b90b51d2200e40bc8ee508423fc40088fe101ee1f34832842507d20eac7f5850f0aae42de30b8586a16b3dac7db90a3842601d406b509f8a6e072283dc1791dca3dac7db84211fe200447f080f70fa20b9c0af8f1701f201a4225813480233dac7db821300ea004406b8e9080233dac7db82131f8e0ba403a815f1e2e05e477280a100723eac04e8443009601240a58fcf1f0e3d3c1ca819300ca03e40088134a0df09440e44f6b82ba41bc7f58f6b02be3c5c7a7907b1fc201dc2aa8f09221a02747e784c9009210942328f87082607e458b507b82be3c5c0bc8ee500ce153c139844b0fa20b9c17687c6a0df0804837507184e6112c6d0cda10fa11a4e07c80a100720e5c3498272a0df150c7b581791dca019c0af8f1720de3e1c02486ad0e9a3f3c29b81c904a2) (q (ReplayFast.packedGroup 6 0x18041f1c06307c51806069800307c63fac2a080111cc21cd401780371f9e00cc78b80311d223c347f585410fa620543008f870a6e3fac11e87811fe60b6c12881cc8e6b3fac2a090c1047a00440498e608c0300447308feb0e6a3f842a08063006a180239ac0d307e2000a004c0090125180611e90e8888b18042c343e387e23f82140c0371da6430a12ac18102ad05de2148176847b034c00181f7226605a603d828081a708f406940fb8a860f8a069c0111cc23b9402e80fb1f9e00dc22280910e521ef4395906501a63edc0b48f4f04aa3aa20b4c15902d111160088e611dca03b47f4816901f63f3c01b80d31f6e017404987290f7a05647a78255104d03ee11e80fa8867145c01a854300ba1cac39490950f7a02ac0d98f2f0f860a9c1b1825f07db04c43c48246847b034c89940fb81f63a4477280111cc20f347f480ed047a0fb42198fea87db1ca4752816900aa034c7db80031c1638242948f0f1fc242a41f68fa688671ca43de80d31f6e00447308ee500ba150c21940fb82d201540698fb71dca004473080fb1fd6080c2a190931fe6144c3538575222615ca219c7c301a63edc0b482ed02b23d3a07dc169002239844cc8fe101a63edc2a783970a52000c2a88ee501d2028401880af00aa04240ca805d215210cc1ef86010b0e07dc2ba872b0e521cd438687bd1d4a02ec0ec8f6504e60ef41b4825f0552111407d8786933305a42948055215210cc00180af07ca0f7a2a3c0332171139602781c8835b086c2c341699e963c5c0088e6101a63edc0ff80331dca01742a384e102d23fa4076808d0e561ca484a87bd03b209744cc829f047213940d68f869333266400144e58022398478b803301a63edc0ff8ee500ba03b4046872b0e6a08e41288e91014202ea0b4c54709ca138478b80111cc2034c7db81ff00660654772805d1fe2024c416872b0e52097412f90950f7a0a8414f87c304720bac0d68f8704a206dc74880a101d21c340b4810b026228ac2f9c7b5071506b616281ac8a8f3c5c0088e6101a63edc0ff80331dca017404980d31f6e151c7f585431f063fa478b8ff1002239840ff8ee500ba000c2e5872b0e52420c84a87bd102a369479787c31f0e097412f82eb053e094474881690f0a1c842f985708a8f3e0c7f48f171fe2004473080d31f6e07fc0198ee5209a1cac39490950f7a3fdc12e8546a09b0044730805d0125151e0698fb7002239840ff8ee500ba000c0ec854f0a8d3fc630480029f073c5c0088e6101a63edc0ff80331dca017400180ed011a420c40a8f830bd2180c7f585430ae13e0e0698fb7002239840ff8f1700663b9402e80ed011a1ca43de872b212a3fc47f58ff704ba0754001855120ca42e47e785290b0e291c10d83131f053fde150829f043608e40d88f869fe300447308f170066034c7db81ff1dca0174076808d2106205439487bd0e5642542a18da51e5e1f0c7c3857304ba0a8414f8317063606dc515482780060f947f088271d513d3620f8e6d8a6e41ea3e5c76f036513b631282b68793116419543b980a614d416d81ca847b004404b8e6081a73b9411e800304ee15740fb81f100fe020c0098fe1072e3d3c0088e6100ba08147c391251d2200c405080e9011e1cac3948ea50e723c3485f80d309da39b211ec0031dca08f47f590ed010601fc7a783c90e523a947f080111cc23b9402e83b8847b3b9411e83c88a8f0f947f043c98022398402e85751d220f247c3803501250f260088e61041a094402781c90a6e42c47e7423d800609dc2ae80111cc23b9402e87291d4a0f247c3820d04790f260088e61006a1cac84a84311fe6369478b872b20ca375422e8fce847b07c404188451fc1000e00190631dc9000e2a3823d1fd63fc488183c91f0e145c29e80030ae217bc7f48ff72099151e7f89103047a3fac1e48f870006145c29e85710bde3fa40088e6100ba018c3e5400380063a4488180111cc2205484180090022398488180031d22205484185751dca20347f8823d1fd60f247c385170a8e3d347f45063847a3fac1e48f870a2e000c7488ff10a7a440c0088e6120c615d2794c275053915d6018805d21a50f2684d87291d4a08f47f58ff1226215d42f78fe91e520f2477280f71fc115d684d9083102a3fc411e8feb0a7a440c35685749e53426c3948ea5047a3fac7f885ef1e523fa2898d09b2106205411e8feb22063fc40088e6100c63f8435685770bde0f247f4512987220a8284dc0031d22440c0088e61209a00260048096a09b004473080031d2200c48818092879341341e48fcea09b420c40a8ff1047a3fac29e910307c71ab469443c9847a3fac7f89083102a14f4881853700ae0f24854904d047a3fac7058e090a263fcc21683e2a0f7015c8544ff78e523d367528f299fe208f47f5853d2289151e018853d01de17bc7a6809087c70f8c24d400380223984001805d1dca029c0308fb7033a017c7a7805b047a3fac7fb8f870a2e151c7f0839f1fe214f488182751da23ca41f38051009a3fa47e78f170bde410484d9100800708f47f58ff71f0e145c0018ff10a7a440c0088e610126418e841881520993fde0019103002239848318ee500ba024c8318ff71dc9418e027882a9fef0044730805d009e08f47f58ff10e52420c3de881520f63edc080c2651e5d000e2a38fe1047a) (ReplayFast.packedGroup 6 0x114027804d19c6363c6a8820903fa0fa2214c295032107f60488de9079a37143e4871d0f4d035e1728df3012237a406b8ddb07ca380429e839f079a371428a816502ce03048de802d07ce08e46d6819b1a66363c0338265008607f481040d785ca37cc0488de9079a371428a81670852030411c82511b1e010c88f87c90e3a06c40fb820901ae338a214c0911bd20f346e28515005e01140278ea919c6363c3e480630412451a172c43305ca338c10f80d685cb02446f48433079a37140b180370a8e0b946d68061085210fc6ed854f1e1e29e476587d50f3e076412e80cd1e8e34ca21fcdad085202446f48351068e0f9c1f28d331c020a0c1328af8885307ec6c7804f04a2461a172c547012237a421983cd1b8a0cfc247834d0932155c45d839f237a185c027804d0b0e363c6a885271c0a0b9421f82cb085230222a3c43303ee02446f483cd1b8a00dc0b1821b1b1e1e9c3b990850a8e0a448504547812237a41e68dc50a46059c2a380c08f4f148c0b381b1220208e46a8804d018110ce0488de91a1a1e9c6ed83e707ca34cc70080a10866338c074805d126207dc10a8f7b1b5924c60488de90aaa185c24788ef847a0f82219c21f08651e9e686816702c60ed445d8dad00de153c78787cd0faa41943cf87310f4e076412e80e71a6615d4671821f013a460c0668a788f4f07dc0ff8ce3013a3c240af802f009237146a887a71b1d22ee24a8ef321da0ff2219c61706a2059419f8347091e059c1f090a70a5242dc12d85510aae0a0c14e4091892a0ffc47783f702ce05948d88d0d237201441ce809100ee00b44778d3307fe058c45d91b5110a02740668285126102468d88d0d237201441ce88ef1a663f646c78ce3006a03b402e91bb236e46f46d6809122561cac39484331c0242543de8df30c0610c478990e11c0a1ac470451bd82ca059c0ce8083005946ee477849507fe0fda8dcc3ff091e0f622a3c04d0a8e35428dbc1f711de3f646c783ff092a07ec6d680831e7a0fea477c3ff091e46dc47783d8a04340840d851b79fb2363c1ff91b700e2338c03d8dad03f6376c1ff91b700e2338c7ec8d8f006a01e48d28d6ea36f12540b3816301ce09f41fa48efa3623434028839d07fe46d47ec8d8f02ca059c0b1807d01ce00b488c827d04ea0a241428e011b5a08f46f981fd0bde23ba8dac48f02ce030402883d89fb346c4686804f02ce3f628d6c27500f63cf48d651b39a5a0fda8d8c3ff091e02bc1ef4f7b84ca15247bd51af898605fa101c511040615c28d6c4951a5a0fd2897c4a906da1b32696c083225d341e6968d0701d203ac66e4d07997e03b46834d2d998633dc0778d2ca357058c0c851a987120642428c85102293a1e2c98347069a14947438edd0d020c2a8d3c5250b0d469622587869363112c4d850d98a2e43628d1c39f07e946860a586870615467e0b28167073a012c016519d8c7e18a27a7c4c31e9d408681081d8a2f3014c8bc4009806200228cdc063077946662c98edca32f0ebc21c51958a7e1a842b9519380c646461028092a31f07fc049511982ca059c88c518d8e3a13ba581c2ef1605462e2248786a313462402b804b1999462666a80491afd461e0b281670392066c27b802c8f4712cc1bb87a29b4311246d090f0a30b11cc52d5183813627ea8c0c47314dd45fe2d585b70a1945f61d0839f08c545ee362849a8f5b12ec25187aca2f30b6c8b15177873a0f628bac5b50b5214328b9c6470cb214328b8c5bb07c145be2519166a0c3128c8b38249a0c21352122c249066609128b6d00b201e452c0bf85cb01860ff28b5c4c907f945a620483faa2cf0da405b8172a2cb0e0438351638a6a07328b0c5810d79457e264813f08c945762dd83d8a2b719ac1845159a2b2304418d8bf0a2b30c841898c40a2af401c37351558f22099a8a9c56103dd45461b99066a29f01ec0f6514d8ba2452e26186e8a2930aec09851458a6207227c3c1091f0d140e27e8502a28719c41538f410dcd450632782de8f2f1e5c135513d8a62071a3cbc7690f2d44d62e886e4a26712ec7605131844a091a892c6ef2227193c36e510383ca3e4a2d6c5b90b5a1432874c4bf1fd1434e3158f24a183215c79750bf86ce18e43654e91898219bc7488f2e9fd70de47f5509b836e0b72849c5d10dd141ee15682e0a0c714bc854505d8cd60494186505789863b02826d0290d993cfe79f86e69fef047c21d4feb895e3faa7f9c55d03dd3fc620b81069fd71bcc7c14fe98cde1b9a7f0c56b0bed3f3e1b684a90b321b327dbc1b705bd3e9e20984629f0f18ac17048298ba220a27c1c5bd20cd20a641486e89e9f1b9c7a5d00d02fd1c4e38984ee9e5f18c47924f17a08e1b2a772c7af10c53b4e33d86e69d8319c43734e95822605d2748d0470dcd398629a81c69c63014c0e24e2f824a382e335830a933314ac0e34827904e2664037806d1c5d26664138e4300d638c2413c05f00c2018c798478780c2153c0498ec107791cd6212804120ae0eaa300c52b07e701240e4423d8a52161a069c431058e3a52008c0430862417486140038c02034c00180111cc2382c70483f3047a00bc01a803700663e1c7e78f170a563e9c85443e38a9e076211ec60101a63bcc7db83e3047a000c0088e6107e245021f1c00301a600441f18e608c03034c00180111cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x75c668806f024e24c42fd433f80f2055a16bc0ad092a0ff40eb8cd119b2049c0b3816305ae039c03c84d319910b5e0568cd903ae3344037812704ba17ea0ebc0ad0122125410a845b10820ff2056c091015a075610a82d6815b0d441a381d507ce02b404881d50a4a155430785830d3233441f38cc300ce049c1f28ce70a9209940ec877d0fde075c0408f1520f233bc22182ef0cfa187467986b519d5075e668812703aa0f9c66183e519ce0994033854903b21de484a8555035a33341a3834d19920c1c1768a1b024e02441e583d119aa32fc05b81b083ab33442aa80910c1e1494093848f02ce058c0ea807d07e2339c2a481fd0b06443410d869908863334073825d067e33542fc843f1fb61db466487bd1e2a075c1778cee867f33342aa910d08860e7c19f8cc7058a3f6c6648f1519de0bbc1958d1d03ad0cfe6668165067e0d340b3805508ba00b4675877b85be0b1c4a645f9998e0f6c1cbc091009a0e5a0eaccd11986019c048849507f617e412e8885199a049c3bd81d51e260bb46778f1519911dee66180910ef21dec828870d19aa0f5c6838d87197d221610d88848e1b010c38645f98aaa02442c985f8926309741308cf284b3059c12c80c0920f01bc2fd480b80de202a3d3c7a70b9122ee021911e8363010c29181b0908f008478845f98bf2179a386d065223d17ee2a78fa8887f148c88042618b2617ec2f341c7a0be1b32095c04f04c1049e048843f108e049c0958574824f211c0fb812700a61c342928253038e183c45d84fb0b92193c2c548bb8c1e469a442c5510b26183c292833f069a066c093825300a6006c0e385c922e60b82423c1f705ad21062ab8f3d04ee008403f8e8703dd20de0298126900b015c09347a78da233ca386c12b03ee0cfc1a6857505c2094c4cc443f887e024222dc07b07d110fe095845b086710cc21f8cde88b704ac2a381f70346049c1298053009e004c0178f3d0e1a184c794845b2312330c6638ce719be145447a86ad0e6a1f042218ea501ee3eac66c445b8256151c0fb87a7100a01741058d09014203a404791150e52375c39c845b1a591c362a381f700263cf438645478a8e337c1008cd0900b082c6fb47a7841634ba2bac575199a07e4668439782ce0e5a386c495235a0fea349c837164d15d610281ff1af510ce10584328a8f082c0ff8da8887f081c1058ccc8867337c1028d8a87d3059c0b1827501cd0e5e12b80c084c314c412c81c8825705740af826103ee04ac2928495013a01c403b880507f904ae0fb812b05af183c29285570b0d04ae24c848f009610e4022833f069a012416e8087068e0c1c0958d5f1a7e35ec8c4842505da30e2095c499091e10e40b1819303f2358c6a18d9d1a020b142128bf3145e2aa409580b11ed90986130804905ae0e5c6c581f91b510e5e10382011af50b5e0228049009600bc16b80130092021c1038d5f1a7e462428a86ad0e6a110c2258fab1b050b5e19f834d05ba35ac6a68d8b1a1203e41628dc10a46353424784990872416421282d7145e1dcc05b81b484c307dc0b2833f091e0d3424c8167072e353413082dd1b1607e41628da9033a01d48cf802d1b8210e42128950872f07dc130820702ca1254247849902ce357c69f82011af6067403a919f005a10e46bf839f22fa10944d88d8484c3012409341fd8c1e1494872412784a6451206bc6a51b4102b61f282828123035c13080831bb60e5c03f8d6f00f634cc1f48ce303fa02b46e2805b012237a40b183cd1a1a00c40748575014227a444189fb0e5607843868127147509861f48ce303fa02b46e280d7012237a46d682611a6601f403c83cd1bb635bc6868031234909866d683e919c607f40568dc501ae02446f482611ade02046ed854f079a343401880e91d9509860618dad07d2035c092808507d2338c0fe80ad1b8a035c02d80911bd20f34686826107ca38021f4c1fd02c6035c02d8495093201c403a807700e634cc6d68ddb1ade118c2a7844b04e62b1452a87d5019a3da20fec0ad1b8a035c02d80911bd207f4671807100ea01dc0398d331b5a376c6b783cd02be06542a78d0d0d2635420fec20b1be607dc0568dc5012237a429490b70aae07fc6d640ad81ae125424c80ad19c601c403a807700e634cc6d68ddb1ade118c2a7844b04e629543e6884102be3542056c1fd1b5a02446f483e9041608146f98d8f0c2e02b21f4c0d703fa36b401b805b01261ca475280d700fe35bc0418ddb092a1264225827308c6150458c82151be507f601b80d700b607f40ff918f1ade1cac3949083010241943de8ea5102a376c86a8f1301f638147048df30aa61884358884683fb04940fe81cf01ae016c1a3834d060e07fc1768b0b0fd6086c6f941fd81ae363c0fd8523006e016c009816501261cac8329095075642e40d9841f221e35420d6c52b0c2e06b206bc0d703fa123c1f041fd81ae34341a88165067e059c1ce90a704b607f40168885016e241a172c0b711f507f606b8d0d02ce05948538d8f05ca37cc0488de9009601546718d5104120ebc0fe8ddb07ce34cc02e80e9014200ec0c98575110e0fa20fec2e51be6082406b8d0d0076064c1cb854100c607f469980a101d215d41f4ca530e56043438641fd82ce058c073825d04ea3c347bc8dac81af0b946f980911bd20f346e280d7005e) (ReplayFast.packedGroup 6 0x3c8c2868225127916e61ba85b90386096a7d5c2ad06c23eaa85fc38b198e1eda85cccc70ec5428603f81f0a13f3e7411291550f6942762549004a0df197c170505f86362c3281ed021032140c681e838aa043050c4985011a0220e2a7fbc2e319aa10f27ecc5970a193f260a281909f6f03345704fab87161edc1ba8cc69f53036c0164f879b062d127bdc2ad198d3de681382e29edb32dc6c18b949ed30d2c19e82de81b30364016483b822e00b2314c2b10c511a4e349883a9eaf0ac47a4c2df05c23cf602981c89e47243c489850c9e231b346edcddb10ad3b5e157802c92db25b418c88ea85e7099c179817a8ad30dac25485691b1d3b4e05787570d413b2e24791b507bd3aee8218ebb06ad3ad602790dc9d0f0ac41ab4e09819a05fa702cbe7019a2b8a700c07503d937de25290309be702bc3504de9898205fa6edc7250715375e1c283569b8b08c42cb4dc1809e41ba6d6c2ad0eed36a609784c102f9367608f843c9b1f12a48b34d8b855a361e0a1830a9b0740cc254904922cd35fe2868d4d1adf079c1844d6b8696096a316c62d1005358e084902a9aa3068c1224d4d8d021a142864d33854a0b822efc5df0c3534be3c887b49a3b17642ee850c9a1b0ab479145df8ab2176428645db8bb6177c2864d0980ae0302666c4b51999080e2a1820299df01848c7483180d220c20ecc53d03b133ae20d915e99cf12d48b840fb840203ea671c3751f6d040603081008083010485c422b832e08aa3a1c1970e850f1e1cc83c68f530e643d447ab87321eaa66fc4c30dcd2c3e2638b0e8c77131c31d475386ee1d4a350c36d0d411a6e256869a87c701bc1f14cdd894a42fa11ec55504791ff62ab87fc8fe301b43f84931899a24c266ac057213d180610e860099a3015c7ab4ccd8d820f2c76b90669993403c80584c30dce05f4335812508c9331e1b684a90eae213c0b88f871e49330e1bb811f0cb60b8265fc1df1f252fce25f8ed2964f1a04342917e961f101c1fd4af7895a11ba4d8c4a722cd2546261900f201605f417886e692630e1c0728188920f195421d4885a13a0f6a428c50d0d860ac4816413782aa04da31dc4ad0c75210680586e505ea04c2408c0a1007221423f5c2110dcd1f7624484910f4f19547fb477782860e1418347538c9e1b6a350c4a902e51a6e20383de8c77101c26f45fb82e615a63af88570d9911be20584de86a30d441fd443f89461352202c5c70dbd100e393817e87d310241ef43519e8e01f41fa4347844a0cdc16bc2eb04cd0b2e01b85150a82024c845872b0e52419475283ab08de466a130c0350a2e422a0ecc5110ea505de2588fc8815b12c486b409184021faa01dc0910076184467940ab80de1b5201dc0ad19be049c0bb853b03b23364130805b0076432c0568cdf012205dc27d84f10a2e144c6668ceb04a61e9a01dc0ad19be02440bb84fb09e214ec05585130ad233ac01d87a6815707640568cdf04c233640bb84ff024e0b2c0558cdd087e339c2ac86a119dd0b2e02d853b0f9a3c32055c0ad19be02ac048426182ee076427d84f109fe13f424a826105963b741fe42cb83b233641308cc300d212546688eb507fa05dc0568cdf024e02442ac8cef1e2602ac3bc426183b23364093816702c6039c1f4825d05ad096640790651ba907660bb80ad19be049c1a3834d0ac6157c2ad8cd119de339c1e1911906120bbc0ec83e719ba17bc587822100ae013c75141d98abe33bc2b18cd105de0d1c1a68309078644640ca855b19ce14ec66f835119860a0c1328067125607645db8af70b9a1de411081a3077e46245d985150ce6200a0bbc0ad19be0984673853d024e02440b281670bf633742f7803b080a33ac2898571101e204484a87dd02ee33541ce8259199a10fc165802d122a0f5c65f80b7080510fe2f7853d0ae220343de801300b61b5466c91bd00fa33447a48cc284b302b466f81270bde14f42b8880d0f7a02440b28167100a429c106805b19a21b5487f8cd9010233220bbc0ad19be049c2f7853d0a2615c44079065012210fc7938ccd197e05dc12c403b815a337c093809104a600ec86c8ccc880b33cc0488ce7015a337c66e85ef0a7a049c368863b0aee203c40890950fba00ec2028cd51d461d341cb8cc6880b024466e83d7197e2dfc05b8391080a133c382463b815a1ab466f4177805e014c0bb45fb8122098467380ad19be02ac2fd42cb805e01540d982cb198d17ee0568cdf0a7a049c048880f0d5a34a41e58cd4887f010c83290c2815741941e580aa84c333cc0568cdf04c233bc0488593024e10fc29686d10b92094c01d8ccd212a145c407919482ef05dc663443f815a337c1308cef0a7e33ac34d81270a2615cc407909500763ce4832861d09320d3431480910b26059c21f8cd5042e32fc060802f1d5110fe1ce852f0a1a172400c86c720c6107c31d42578eee0762055ccd507a2375401e8cbe807702b466f8127012208e412b8253197e333401d80aa84c333cc21f80ad19be049c048826104ba09dc13e8cd11986150c03381d90f7a20340568cdf024e02441c887010da21e04675443f887e3c541f88cc9198601946798699015a337c093809104c21abc13b8ceb19a2144c2fcc2ed03b510fe66c8cf3024e0244130825d04ee0b5e4838cd083af193436e40ad81220b5c2a880ad19b2)) (q (ReplayFast.packedGroup 6 0xd341588bf31e462e3c86b85e5077e3e1c26483fd240e030c8d751d7a0be0d7c8f1868907161edc3ab87b52016475438387a323b647f45f980b7238e2e3a8eac4b506be0e2c8ea87b50f6e403c80587570f1647741568cc323ae46d42e892070dca382e0a183851c1547561af838b0f6e47741c587b70f161d5c3da900b201e475c8ef91b50ba2424c3728481097e19ac8028b63171e2a3c338814523aa193c17186bb0c0205828f1c68920be480c1af8377096a473c2dd86e10dda196c1c587b50f6e402c3ab91e307060ab41bb838b0f6e1d5c3da900b0b7612d4370865b240a32fc0ef81430612481c3358cdea40b0ddc156838b0f6e1d5c8ef82dd0b7612d437086590cb6072402791eaa3c7476c8f19167172a19c466f908f240d480e82f835f07161a241bb84b50b761b8432d9203240a0ab425a87b70f161d5c3da900f06ee477c8eb82dd236a481c0a18777041e0582903ca8f13622b42902c3770b7612d4370865b239e1bb41af838b0f6a402c8f1900516f9480e82f8298a40302dc5be505fa0be47d434451ff8b7a1bb43a951bf8b9646fa8fec17323c7129c6548481094e1b9c3388c44a0bf417c8f18688a3f71d5c0b851d182b224c282fc28905261a2482f82ad06ee1b048e88ec8a0bf0a4c82f51ef894e05c28f6d107236940f633891349957132486246898d1240f48f6868893af19547fb46898d1232ac4eb91ef17d147e632a91f7823e0b8a89dc71707fe00d407a50e58eaa26c27d5c0b70f6a1edc09887570f160a948ef90e50481275e655868913ae27541ba8fab227647b6344835f18a60e2c3da900b17e6471c65a513b86ea32ac34489d713aa44ec7d5c2ad1f5544ee3448be906be47b489d8ae5202246d28f6c35f23d944ee1af838b0d12314c5f4835f13ae27543da87b720161d5c8fb8cb9212617445f984810dca32d40b9866b028a02bc89d8ceb02c2026c04c8fa9005a3cdc84651f7852644ea6b5c3751ad60b7289dcc5306322cc2655c68906be32ec89d8b9707161ed43db900b0eae43a48b389b1196a120465586e7082619ac7d88190a2771c0c3448cbb22762fa418d8c53055a0c940c891d3166144ee65d835f07161ed43db900f20161d5c8da90e915ca32d42658145227619ac3388d0d18a544ee11c86e70dca12042e585d102e632e483480af0812186c1fa83dd052644ea6a8c0b706ba0ddc3ab878b096a477c6a851f58c9e3b228f9c4b50db947c632981bf05c547be5cb8225016e0d7c1c590050f6e129c3ab878b1956477c1208655238147b68188109023e05c42538caaa3d739b41f051e9846a165a8f3c5990dbd479681889b0a3c71c1c8f0c377080906f60de82e2a3bf042408f817102da129c05b8b86a3bb1e2c3ab83771726476405b84b50cb6047c6a851db96c626c462251d9972626c465351d5972a26c411291d51951475e1bb8b45016e26c40b68bd50212196c6a8c6e105c616646a851d582620a9466151d18c8e19648e851d383be1dda8e8c19102c6050c3bb838506ae0c2c2b08231108e07c28e7c5bb0dbd473657e80cd14f9472e33586b8a3932a3c6c18ae0a38f3e1c0c851b99b06313a8b8d1b916c525b61fc8fc705051a264b6868906c245c4156838b07061ed43db900f20161d5c810915f098638be66f8e2f02f9423e26685e1211d471624583e0a2e325b4344819106c20e2c3db87570f6a402c8a38bf31f0e45c28e1c7770321451608f82af228947060d182e2a37f030c8b451ad8f6e0e2a847c0e522d13b5e0d08ed69f5746c48df819092db1a2481e8689050a1a240c8836107161edc1ba8cc706c20e2c3db884f21a643b43ab822d03420abc350896d015e03644988141211d3e1e0a289309ef33e1c5f246898d120a7c344836107161edc42790d30eae3de48154689a35a3eac34450cb839e099c84fc0c31d3d1a261b0838b0f6e1d5c8aa836107161ed480791b50f6e1d5c8af836107161ed480582ad070a1ddc0a181cf033a0c2c33585610dce1b9425b84bf0b960624061807b213e07c45c7868921953eae7d591aca37f058c1c28143061635348dec6c504620d5a8d8c3750386194c16f42f3a01e1e441798130a35b46b41b0838b0f6e1d5c8d89154a37713248b451b9972a415c54751b1a35a0d841c587b70eae1ed480791b1236f457c8dac4c31c1121064208268a36346c48d6836107161edc3ab91471ac60d841c587b7109e434c3da900b17e61d5c1718d8f171e051410c8160a3630a648d6d1ad03210f160a083c4a35b0d847ce87b70eae358c7ce87b7109e1ed480583750526434c87682e1068646c48d68c3ca34b13348d251ad97e646b28d8c74b028a41540b051ad86322caa8d2cfa907f5090e2d0822504853ede7db8be49ef304247bc519fa06240aa8c7c15f05c54626329857d0d7d461e0e1865305c5432e1b08f9d0f6a1edc25487910eae213c663826702e21b2c366833d021218ac2cc859705c606fc86551838b020a628b8cd8f171d457e6c78a8ea2ab363c5a251479b1e2d8a8a2c13b1fe13ea60708fa8a2570a94098511f96e2445e6c18c7681c7038c88b511582ca0abc816510f85ba4406315810901bf12a41b690e102e1036606f80d8a1db070408d82e2a1cb068c16e4de9819a37a2870d0491e4943663c6875aa0bf436482f8b2ea1b30c9418c8c50a197) (q (ReplayFast.packedGroup 6 0x5ec0e480150026039c024804f19aa068c0f69261053a361c711922ba48616649324e23a3c2497c0e88e230c2e48aa930c17b0a6a0724024804f002a004c0738cd5034619540f6829d24c21664307926523c2493c92f526597d22d148aa9263816e1d6c3c68244a4c3490c14e525f98a6451c8f68ab2a4bb403c8da524fa4562cc45798a7d16460db44d8822505e70bcc3aa522b83a23b141058e1ea3c30334572915f151e0db4761c75b016e08943c682409c4739bc76180ef1c3d361e5868a7d239a388a0bdc17b06ea10148f0924f1b0e0a4c3835229a4ba06428ffcfc707f907a684685e5005a07a4141502d834648aa6c3d1e102f61b0434491ff24520ab40c881630eee40b46c35229a3c21a2458a91e10d1205ec764817b23c230c43279228a4bb056491d51ff83220e141c382a123fe31e458a831d1861496e2669038a207051c88152598aba179a8f0c39123c1495e8de85e6a3c347840bd52558aae1612912d22515f9494e26182ad061248fc7eac66b024a3f52928c6f5239d493e8fa817aa49b0424925c36d205505ee0bd921ca493186430383fa8bbf177c35e524388120f72314c4190cfe190c31452278b5a3f62388c7430e21488e7118a7c90a30574233417b871a490c0c88163242a490c0bd8285162a214413a8289131226341ba870524920ab40f387e3237a124c36181890a1a05749119226a4930a147e3827504ee13341fe4fcb898636b67e5914a90a3490c0c892491b5a490c90a8c3102f60a1458a9229248648540bd8989131a058c49885e30bca05648c38850a49305ec116924781ca0a0a921c28702f548fe15683068bf70db425485faa47b4384350521790ae1b3a6c3d217055a07c42b08d86a4773ea474f523797e631c2918c48907f948969098b2ca4470dd4911521f8cd647347a78a7ca42f01ec91251198cbe0b7a7dbc84f1e49097e175825e9c472cbc4e1c6711e9d10ce26483f482f7485c90f921d052a05ec0ce89c3055a388c918839122320c2c2b081f1004201ec03a82ad06ea10cc7db85852447070c29382de9f6f10cc156837524461ac48de82df04a233ce6798d3688670ab41ba8433237a488c913833f06ae3edc702824b0ad6397c1028f84a4470ab491144338866094419f8cf399e603a468b5119a43a0e4490b921f02f6270c71182ad00fe1dd40f8815d223148d66ff82071b3544661ba815905ba0704125911906ae489e6ff9053841633d2767c56100f607c2711c29515fa2cb491b8295165a073c1ba82ad0ba2331c42e8793212609b425f80c3026e2caa4e1d21f02f634b490e829503de3fcc8a98e01229e155c4e192391d9e388c8b5923c9c470cfc91d8fb7019a45ac2e88ad90cf63fe24e1c17b243e489a19fce2304163b8a0bdd21d242e0cfc0bd89c30722414a917c5cb07f1414e156830706120dd40a3814b02ba056417082dd0c42070434691192469270e15683090d0e46c4335830706ea05740ac82e105ba1ac40cd8547237a270c6a6417b867e0ab418381252462487c90b8375239a29f485c817a867f490c19f9231243a0a548298d62a457042416e5053a0a60c745f350c18aa61a3a829c31d196e484c5714f3586da40ac3af90c09e0f01c404e801501cd3b3e1c8921c9ac748ec5da4479883a126a19fd231243a0a5490b839124860cfc2218ecf1e0e2ed454f836d20a63cd417889511f8a1d546b18478a0a70bb4261817d05de1da44318cde9e0f0dd491d923f1e6a36ec6dc82f11f8a11e40af922f245911e66dc8dbb0d320dd415c8f07245603e4128824b1d1a0d5c01c82d11f86109c08a905308f13b3e19f812502ba05240ac91871d9e48fc54f84c302fa1d8c3b4884f10c6434c922d1cb19bd3b3e1ba8dbb1b723934916904304a2092c1298e8d06ae03a407782b105a23b3c7d986b901ce0fac34180271fb10cfe19f923d247648fc79a8db905e23f14922922d246a0b3c0b052459b7236ec1ba815f2456092c1ab82b105a21a5c2a986be867f05741ba923d247e39346dd922d1b7209441258e8d06ae03a4157833f1d9d490e90e921f2462490614a9238a47f074491d523d976a2f7454f84c189822fcc0978fcaa477313c9098ab2a4732bf45969237a42629f291ac37524420d5c12582df245a11dc10081ff1cbd488667a81ff1b75270e4e184bf244148ce47588e91a9948c60c5921ca45f092c3e7c2cf06ad097e177825f0f9d48b672682051ec148ae7b082e3040e1ac47da5229863a31e2913c1ed229e489603f8e9ea44746c46a652218dce331c42e521f8522487690a8c5ea42f485463d921715ca0a1c14a8be92437484c65c521980ea44da90bd215031631ea0b7c75702dd48561c48688a42717448da900d229548468de850d1a9a078c184520f884e1b2a906c4bf2125482e1c3902ca4131a1c0aa830aa40b08a42e98268a4073dfc23151fd854a0b728f1d1531da207b403f8466a3bb46d457251d7896240628eac7b71f39417e1b086ca9f57083414147978ba21e5a6a8ca8f236a2d12344d05f06be1a248f1838b0f6e1d5c3da900b23aa0ddc36091df1aa20ab41c182e10c9e191c32c87070dbe46ac2d7835704463eac5ca8f2321d2079c5c7814b1f25354682f835f0d12478c25a838b0f6e1d5c8ef87b52016403c8ea83770d82475c3278d510dc20b845b185c10b5e) (ReplayFast.packedGroup 6 0x1a2463d4ed5870a4822717d00717e513960c184e505b9388e17a82669baf130c807900b1c5d1766303835083070b7429a82e0820b060c08240a988120fec2ec80a88f2f0ab46eb46cf819a1e5c8da45fd85be14c47a4404f8bfa0ddc0278fd91daa0da405b82251c4644ac3674ed5a1c23b528adc4b522b53f668708fd8a2b716ec37050e187224382898d00b19bd43be25a86e0a1c317f41bb804f23e5436686c8246a1a7073c18448418f2221020dec11b037917f690a85fca173166482bc4091f5d388e1b487550f1205b471182408d9f0da416f82e103460424367503d816e3de611282409e6b48340568b8e9d8f19ac37246cf8d9e05b2711c1092381216e1ef87a187b201447cf45fd809e05ec2fe8c7b17862dc41b58d8f016e08943aa875b0f1a09040d182e30236045c89582df067226244c692288edb042408f8f35170d17f60bd85fd0c06062c71146039ef22fa22fec36f0c061db40c5804f0bfa08943d082a5044a0da409887830eaa1d8c6c791dc8f4302dc1b4817b05be0b840d186cf23bd17f60bd85fd055a216a3b6c6fb0c060dbc027817b0eda0684152834b05621e84112836902621d546c78c968f43244c35f857d0f41180e1b7804f02f62fa48aa87550ebe402c42b860317ce3cbc5ea811f05c20ab45da905703162a7a301c6fb17d205ec8aa8755201e0dbc027818b153e11dc26180c302fa10243b682ad176a04bc5ee8d890c061afa3b6c2df05c2046c35f858121b9013e027876d1d8e3b5405b83690cb6193c1bb8689178631a44d8875b0f1a44c42cc87070dbd3f663448bc29d8f1db432d804f02f63b1c76a80b706d21964323865b05721a244c6898918d226c40fd80c3019a2afc2668e709dab05ec3448b709d8f2f0c5a28bd51d8b0d7c8f2476d809e3b121a3cf4700263e7a0fdc2250eaa1d6c39187910e821e34135826701e2091c12085d500c207ec28e803503661db43de83470f853b16315817b0d1231ec6c38b709d7f460c30d4eb189620f62750c4810dd13a6626691689ce7132c0aa81889ce334748b44e058abe1a3a027c18b009e381473882250cb6193c1b7817b24a23a64156837d1ce6481c57087550ba2402c3c882690dca073c8ad4e999ce62b8c9038ae115661d54805903c9ce749743aa921323b139c6702865b0c9e2f544d887552016403c5f38a9f098605f40928cdf0cd619c45da8e6f855a43ba702c17b151e2d14702836f24a139ae2b0868e809f062c027433f8e46218a027c62b02f6013c711833e9c8b18ac6c34e2382f6388470fce1f0352069a710d21b15c9387e5478e05a4262e4a6c3d0e11b1d013e14b804e918b2134869485b9aa240348b842d785ae46d2367d0d904810b5e3b187670f061e5416b45fd82f62e5c85c8d5087f346e45b1433f97d22d145f2915509520db42d0875f242d013e0bd804f0539069e8e48ae4809f062c027409f97d243848aa404f809e0dbc0d382ad06fa0b7404f8159055a48fc767830a846f2cc45798a7d035347b46c7409f8c56027c0d3837d0bfa1b3c027836f055a0b7431585fd055a05ec0ac923f061606746968561046e06a41fc85d90fea0cfa367c17b0c56033457290e122bd17f60bd8be9153e4554254836d09861d543af900f10ae05f436781250b3248fc20483df1a5a216a0d4c3ff03510cfe2fe83dc8353480407941a7809e05ec0d380c308ee453c1c88f0724be030c0d481d124590bce05b8b9683df38cc1038e44834f027c027817b06de069c23b925f03520bcc0f785571c020e4419f42f383a2388c7588e6f1c3e0c74103815d1d8a3a8430782f11d8e3b3411f86b11729069e0bd82f3019a2b94547915f118a069a179c17b17d22ed454f915509861d540d3900b0caa3b0470241a996622bcc53e836b044a0bcc6c741a782f647340d491e124be033406580c7034d06a649c893d153e03140d4409f831605ec027836f071a027c15682dd0236030400e8159247e3b5418540a988120fec2ee850d22fe14cc1ec409f86de013c04f817b015e11dc92f823701e202a400a801b0026006408d80e703da0b74711834b056238846c340a9815e05ec23b925f046e03c47cf80c1003a009401380a903da388c6c386431c41388e0e882051d613886043817b0ca6195492787a18c1e15e43018fd8846f1cf480791dd0e7e1d5c39e900f236d027e0bd80c30812027c060801b0032046c16e82a5046e03345728a8f22be0db4112875c813f1024061817b004a009c04f87a1019a2b9454781a922be23161b682250eaa04c408f91fc8f43009c012823688ef2fa454f9155220e46ba0d4c17b239a102411b91e124be033406581a7832607445728a8f118a481c1b68225034e06a43aa81310f220aa4155920504d21c6c2ea84ee846f05ec5f48bb5153e45542618755201e402c0be9057025e2f9c5ee86530c8634746c4404f831605ec14e8e230a6a05ec0e480150026039c16d8049009e0e341688cd503460dbc91591e10f4211dc0f884fd09f6197c11b854706ae126424784388a8f125c246843888ef05ec91f830902961884346847709f608dc90f85471c4234941ab47a187121bec3d081f10eea1a1435e47a18d320ba415c83090d620ca43d090651cd639c471080b715e5388610081ff1c4139c674c8ebf11ea3b12735ce6b1ce623d47384e238a6a)))) (q (q (ReplayFast.packedGroup 6 0x72a04ac095192d069e1378eac812b24ec04a82d706fa0a1c16b81a704ba1c4457285908e2312a43888d8f0eaa1d7c8058857240e361c66f904b0c5619ac35c8f6c8e230314064836d009e2e4c5a98911121a164456887131bae173481582a50216043c388813095cb403c8d74ad1a3a6164249dc28f012924de1a691d88d132d4c1918b948b230db40278755109a363c8158f2505922d4a04ac18b0129029618684410cd632d425f86ea812b025459382d706fa0254344829d047202941b38ad115ca164215fc687029611046968466814b0d9c49b893b153e2f9405284c3016a02c415f871389520d9c3aa875f2016375c42b914b054a1b3436585cf0b9a04c42cf862f0e252c9e7108be895cb1d5480791b5164e2b82568c36d15c21744593902b1c3a0b245688f25109a402c849920d0dca12dc56c866b15c92c9e2e887550ebe402c42b9093241a1b9466e84b715b219ac5688ae5829642ea2c8d02b05923c9492e884c857f40ac08582bd05923c94426900f201604c40bf914b0192173438840a5898624ec49b836d09521a8491e87550ebe18bc31b82bf201e402c42b813102fe337c8a586cd0b2202943a185450fb119a62f686cc812b013c14a8095184e2fa45cb8365034a40f43c4878f201e1c8c8b3848103162b948f0817e812b0e3c14a839105ae0df40c5809488ef19ac35e4095812a0b5a04fc59907b90256746836d0952025404f8477172a35443b0904a812b3a341b6809508ee0db4487891324c21a8470e80af170e12c41f48b270c1e1af223bcec31b1d0256746836d009e455423b8a9f168a3dac3aa875b0eb2130c06181a5016e1664807900b0f1a1e640be82410812049411183351d9646cc1a78095059a18ac9224095881204240898bd5096202b40b083e90cd202528d9c357060e124c8d9409f97ce18cc04f52638c561ae2930c7550eb6403c3c68d51207b069481e525f8296132485d525380920582921c4cd217538761b284a7022605c2344c04f174e387455542d7809e0b5c5838b31161a1a24921828f050e485c579524386262c5216bc04f05ae1b4291cd08f054548ae7c38bf3183d0b5e02782d7184e0c5462951478aa61a5a16bc2d7050e0a3c8a35207809e481a8a3d22b009e2fd46278b63228e16840d29262a457013c18a920796a6360c61142d7809e0b5c3684f6b809e481c5d34ee980ae3daa6b1cee904810b5e6b182d6a40f2d140d292649ac7481c14a818b1ac544d689a8c4ea4531d5c427902b05923c92903c04f062a062c5d38aab052a3872344c6892452481c14c5229809e2c1c5798afd16622c34911c2a7044a48761b5875d1b1d481e34482d69d8706947614e8d809e309c5d38aab03522d4a16bc18b05ae497c5da42d7809e0c545d38aab16a60da4066822505ad1a26344804f1d1a47065838b151e470c4c5864e8d8d12013c368c6d117ea0c7c61846d1862a0c646014689850e062c14a9239009e358c34486d1062a38760279213184525b6328850c8da30c545554689862a2e9a027c04f243905ee170805305bd013e027828b02f50c0e013801b01810936854905a82f705ec027868906ee0dfc12682ad03163c8c2fe86470cb216bc18180b712d90c0e027837f0d120ddc0bd82ad0bfa1b443608303249e062c68b8e1d2112494c74681ff14f94396261817c9e471a241bb8e8f87221b7a4b6ca8f1e46079c9294303855a139408d815901823e4c185816704660c0a126c39104990e5e1bb865b09661b82126d22302f648a405b817b0d12062c911837712da1b7c91487a3049a0e5c10581ff1d1e1ff47464397961a29f4591895121c90936911817b0d12062c1bb896d096a1b7436f86470b321704027837f0d820f44095824d03420d2c1cb8087018609d48e091db83fe48b24b6d22302f648a405b817b0d12062c1bb86df096a1b7432385c1009e0dfc3d1922b0186490c93081a10696476c07a83ff07b625b41ce91dca3b71cf439f8757240e25448ed52619c3a493e0af921aa48705ec0c586890f4648ac06183770dbe12d436e86470b321704027837f0d820f4412681a106960e5e1cb896d00364772915c0f10e7a1cfc8078757235e481a1cbcf9f018225b401391dc849b1394126839706ad48a65b18af3063a2e52911c689243f0ddc32786f123e5486e900804905b9485e6c18b2ca3ff01fc1414fd9a3fe0a0a649cd83171d1db62f091688d131a246498fd88d131db402790210d113d262d08e0c9c9b0804726476d8322013c145828f07221a241b7817b034e3d240bd8f6d009e0e0c156876d1bae48527a4c2ad02f63d24315804f07060ab46eb884d1e493d267a482df0a561afa88bcf1507f9324e027828f192e485c6c18c928d1305ec90d868916e231ec88b804f211e064490dcc9702f6013c14783f90316069c90b89512429485e0bd8b7ca42b1d546c752038992480a904c23321193d2e8a584c31e95480616e8183039147f629885c8a3db19ec37551e5867e1ba28efc2ad0ca6190c6bf51118d8a44428eec5e30bca14328ecc34f0159474e805914a918b25443aa414d82a60534016476d855a2a3c3b68dd7118a0b828e4c2ad23a50bde2618cdf05ee05f2743c6c31d0d47069118b0ca3731d5c8b3458d8c42163432f51b78836126a8c1d00722e30d741c5515f824a43860e783069fb3) (q (ReplayFast.packedGroup 6 0xe14360816306f2410c0278c03131a0d942e38ec90e2a18ac31f864b18d2484470e8113054a0d2c15987590f320b340d1848304b5243606380a511d70de4202485f82863a7a3cecd5110b91dd634386bc814b062c02780a517d22e9c3bc8bc2814b050c0c580c705260e1402780a5184e300c6118f9d0ba21ed474f900b0f22030c906826d183e073c22040a58316031c14987050f3a0e141b2877518f602942f947758ba2050c1c28d5110ba1b943358e9f061a03843ba86bc8f3b32e463b87799aa247520ebc4b303ad1b3e0b186c1099a12d424d90391d92171c20b842d20b6120e05f80bd029a48ea123c2b30615089e426875506ca40ac1618f24814b1e448058cb9044e17447398155018602940e7826c844f32e49068cb4818f089c06382470322013c5a990211d1910362dd86d8848f089c3678af2844f091c113819087db0c4c18d8c24846f0c846284227844e0da43bc838b0f6a402c063804f046e48ac5fa42378ef2089c0638387099a24c40728f87024a0da4063838b0f6e1d5c8b3848310b60fb2113c779048e013c60180c7070e058c11b86c1096a133449880e5024a126c7c3840d10b6089a3c2d00f201646bc8a580c30f091e6e2a7882c8c070e741818ce68bbf12d42ef43f99c5e0e2a1f6c369048e031c11383ed04460a0c2e5838b0f6a1edc80587571d42459a113c0b706d209744c3898b186231c4153867b097e180c17d851d0446089c14185cb0dd6217442f87570e3e05b4229810b021e0fe228ec0b70a39180e3cd879d0c06217c11187850dd5216e13b90c507f91de6123877903211e162e582828ef3408406346858d0a1692123c391048d1b3e14580c68c4b02b46594247818e08dc0c5828b016e29f40278b0706d20dcc25a86df0dba166412389b102da2c8c3268b2f058a0c5c1228b0d0c4a1e22123c3730dbe166405b84c3009e0da41bf87550eb6403c805878d235e05f412380c3044618945868da905e22cac37584c90b963f62312c4c3201e05f409291af0186402c1b986df0b8212d436e837f0d821b3c5978dd721d20d343128b2b015a1992367c6df0b8216bc25a86dd11d623a431f85a5246647740f389ec855716648a840c7855608dc0638a8f168a013c5a983650d8e46d480787b5096a484c5c990690d9e1bd459346cfa2a22c9a155c0c7055606422efc5c10c961b622d2c4b50dbe1b742d785c11e4114764888d62855708dc1b99251018e013c1558aab18462e9c11286ce85570aac5e542eb8aaa1432155c225018e180c3c9876310ba0da48da8ae10ba209a40e782ab22ce120484942ab8eaa04c415282a715660df47638308818f08dc0c580c705562dc40278b5306ca0e2c0278b53121e244c36087b70eae387425a8b870b76058c2d242ab818e2d140c58b7102c608dc3608b93009e2d4c1b2838b0f6a1edc80587571e6a38745c342a987161ed43db900b0eae424c240817283f712d42dd83e8835712d42dd885a81970ffc2cc8ebe818f2e5c0c58237018e2bf45e1804f174e0c841898be7176a1bb42c081ab17aa26c40a18385213e032a0d5c64d0d7d032e05b875b0e8203cc1ff8581127a24e437686bf0d7a192c31f868522ea177a063cb97031608dc0d5804f1806256c4ab8225016e0da43c28bf50636309437687790eaa1d6c0fd879102621d043c680c701960bac15582a90482091c13492050a3a16642e585d50fda44ec75f4785809e300c05b8369070a050c3c2909f03f51e161b4804f096a1de461285bb0716401c48647798dda013c4d884b5182e16ec39fc64d0db11696266840907d20f6424d83af075a10547cf8e70835706ac11283ed8c0609ae3db91708357062c1128b970bd2058c11b86c704d606ac618426b8c0621741b486c1054e0cdc39189b118d202b491b41ab844a180c3c9873f016e0da4174838502863a7c061826b04ce03c42ea85d3039e01843e187770ef20a9440d878507da1e3412081ab0b49387e02281608c0702dc3014d63816e0da415e816c972f062c14f4ae58eaa1d5c80587b7071631dc2e8920d108204c46388c31054a3b5215ec2c5057a358a488c3631221180e1b487570f161e0c0b682c18582090211bc237192d0fe6037907707c50bce3159018846f0bcc8d482f3046e212470f86030516447a179c18b07f20bcc5cb8c7b009e309c5728ecb8626314a572cc7b06d20e2c1c283690f6e1ee43ab874102da04240a18161010e427c07843f9831608dc57283f89d8708941338783039e0a943bb4e218996055485d4ae586da013c5728c0316a640c46c74ae595ca3884746cb6306262dc2710c36d1b1e1d5c3db838b211e30c49118bc29aa30db49144ae595ca0db42548757109e363c3508e1d0d9a2e1c05790b895cb1edc1468ae4964f0e2c5b84ae586da0e2c5b88bc31b1e1d543c88143070a089490e82a521961dda1fcc18b07f12b4613e829e87f3481c49d911f06260fe249dc14312620a7a488c7550eb604c43c6871a921b43a460f840907d21e8409b471b866a0aec12047138216043c38d46c98f62215c36442378e2608dc0c8471385ae2cc42548af322ce1d6c3c68755016e013c583836520422bf41129149048108de04a8b310e262bcc11b828f242d08de11b8afc8e27062c53e8287052a489204ac18b01291c460f3850c812b0e4404a45918a56) (ReplayFast.packedGroup 6 0x11e25b1c19b033a0882596c8f7112a23821f9c53107e52cae15790ea85b7192479d40e799aa10e416d8436802b005400980e6964f047c5714b2382123ff2586d003071520ee026883a95e701dc024809c95d7012482a4ae580d617e20f7cae5041608040f74ae595ca07e410281ee95cb3d640ff8e3895c706040b04ad78236045c7d44aab86be05ca3c7c78f18ea11cc6334a8f828a118a52fc35d06c224724e9c4a120bd26368c28a529123066c0d0889092db01e40388160922718ac44a489795d611cc56b489586c2376c82f48918a1613e488c479398c611cc62d478f88e211b4636462185c2188439fc18320dd1c461ae8361142d1bae8838da886c719044b642ab87f6126c20a91dc84d312cc39f41e7891e0aac093417984d2025451889ff031627bc18a8323147e29ac2618269012a225c4498a3102f20a1c1b1837303ae297c70e8755201e079a1b1c095146227fc50881a514d229b42d09033109a402c373866b0f1e3e2438885c909f6469c35e4179812a29a44488895053a288c11c817911d629b20bcc5d106ca452c42e88630eae1da4350902b235e0284087810b017603440bc4337a08e1b32134c095031627bc261829114220a2c511822514d217445188363122628fc15383370f621e0c3b488650f261bac4c6826892270a4414580951462062c4f784c31422288c1128a690ba20df48a5885d10c2218c3ef87950ed20a94134915f02f9244615387de828f051c0f2830c8f1f39844cc86b68e23149429686b68da314d433046c98d5a3b8a16bc3ed05ae1432344c6d123811a167658c268a3b0c7c1918c7885af211c01380e6857b14cc33342bb8b86192c36d422386ca129c74a41b1896610da07fc6552259029648882bd02e90256052819101fe23ac04a40ff95560b5c81080a515560a82052c09511d62b9204ac095009e303204ac0ff15560a8c5558095014a013c3444095814a013c0d280950d820dcc5798d99053a0c8c05b89d303162b8c36f85af0b8214742cc8223048a1e243c7900b0e460aec4d881b085770df48218357056a1c443c2423b86c608ec16382bb0d9103fe55582a31556029407f8ae50d0a0c545b1468586e6075c5c38e1d0eaa403c4878913053a062c54784c303cf05f4092868481ff2aac052804f034a0254360837303ae2bcc6cc81e7071a0c5462280b70a3a044c74482231df60d5c02680ff0245079e05281a5009e0dcc579829d016e079a579ce61227a1b6a0f3c37306fa1b046cc8e8920860c0c34285a502ba079c8ed8e3e812b0254052468586e61a142d281e706192b960528aab01292ace1b981d6955707dc0524a7d8f6a45c24c6c2f902f9262e1ad835d16a5261e0aa893092b70f04042495786b60e2a420c67f108124e633f841908c12106341917e8c4f157c31347df844a0d8c3c147998706077c2618cbf1faa0c223acc7630ece1e0c3ca82a521a6099a372cdd30ccd1b3e1bc83568c4b0fac1ef44839aa21d8a1f6c025003e039a19ac335054a438413340c782860c32052c0a5018e0fb4143819087db120c052818b009e2c1c58a90211e4508de11b8c0307da2fd211bc62507da08da312cc79062e30c2242c48907f5120e0528285018d0aa63ce86e8814b013c05282a9160e473453e8365235e403c3da848307162c52241d241018d10ae1af838a880b0de4378840485e712fc8f642a9814a031c1488190814b062c0528afd162a0aa40278b071e460d7c474804f160e031c1c2838b0f6e1d5c70e86cf16450aa658a835f009e2c1c59884a90f3a24347ce8b230f6e1d5c42786a10d9a12c4057859905520fa4595920d165906c66288ca917e61892052c0a5031606c421587068363031c47580a5031606c4027835f07161ed43db900b0eae213c1798c27184a3c9481590e91e5e18ac0848c1f23ae305a179c1b106be0e2c3db83211aa232ea0d8c04f180631e463d8365207e2434426885518d2402c39190e9205631c40848413096210ec21c8f9b1f6102960c5804f014a06c45d38bb506262f0a166c64d1d910aa68158f2502120bca0d8c0a50316031c0d882cd09061bb449c86ed06f21b040b1804f06be0e2c3da848518462fd42e882a9015a171c25a8841015e088c8f5825a890b0d7c1c587b70eae38741bc85c70e2a0c4c62244838e0a10ae14980c6859b031c47581b1014a031c149804f06be0e2c3da87b72016213c1668c2718463c942e8862b23961b92166c35f07161edc42787b520160c4c62991351e4a19ac93141b1814a062c063804f180630c424189570dda31dc2e88379054e0d944c589870472171c76487150c5631a470e84a702261d543ac8ae520161e643ef822921261b9416684850cf219d42158523231a06c24abc2930e09243670e904919b9120e4758293009e30c463b85d109062fcc84986e518e212dc33581451f621af435c90bb083215fc333448398f6013c3ce8c02814b0e1405286c102c6031c1bc90430316013c2418ba717860d7c1c587b70eae38743678bd4890702941c2818b018e013c48686ed090624e42658e7302aa1a1c22080c32176073c4ab8c2306be17441c58d2f04d9255e1ad838b0f6a1edc3c8875704da174470e8ca69273013c49c8c23183e0d7c804920c92730d6c1c587b50f6e402c3ab8e1d127224f60fa8ec89273329c9068c9e8907))) (q (ReplayFast.packedGroup 6 0x3e6625e84a108053e3e25e81c69f13162c04785530b0d3d9e1bb84af22493d463db8f018eae213c77dc70f1e493ad602a804b02c1212e91681ff1095237e46f88e1062623722bfc21b065d14961288cd48757112c23d432f84a23ad2194c54f1e0106d610f90b682eb010c0da408f811e1acc0ba83290bbe3192194c1750afe1acc19485df16410ca635986b10a5614940ba857f063e0eac3a98b2106320ca43358687065d0eae2ef8c12865f1d4c1718c91021247e425f835f19121b9c25391fb10b90ca6621875317e105d6194808f0afe14a4292857d0a561ac42a986b302ea0cbc1d58efb160a0c645f84efb87561acc2a986b10a5615f429285290afe023c1948175065e0c7c41dc31316150eae34383290d66154c358852b0afa1494294857f011e05d4197866b0756394460543ab8d0e1acc2a986b10a5615f429285290afe023c1948175065e19ac77d843d1ca23204252863911290cbe3358bfd065e0eac55c8cdf10ba1d5c4278cdd209a316a1d5c14312620a82197cb1317fa0c54616417589f213dc27a8f1d065e0b8c0848f690cd647e462d84a906da0eac2d08b6b06ea096c05780bd02ea20ec150875520161a5c0a48cdf12622ae2197cb130d0e0ab462e91b105be2dac19785a11fc63e24225870b1ea13c761718efb82120d848cf4e699ffa398e3ab91d49ca312fc8ab8f9c8653023c2bf857d0a561ac4359866b0bbe0ca472882e302122c746308319187e1a1c64684bf0dce21743ab924a9ca315f4607857d0afe023c58e831f18c10cbe19c833b1e2a431418343298afa326a047c08f0afa1ac429286b3200e326c35986b10a4a023c8038a5d0cd6063c0c58c97159a10042518211897a13541088cde811f1acc358852b0afa14a4197808f1cc639448c78c0f031e0ca42368c8d0d0e0c5461f4e519ca2108c73482051f1d398e04785290a4a15f429586b10d66398a728cfb91ca1398e642843d021247e40c783290942303c1b381710eae1fe47318ef389761352731c3ff1d61212e0fc8e3e875740ac7fa4329812a29a2047c6b30a561494197808f207a398c7798f88811f212c359852b0aa61ac4287857d0afe0cbc2d09049050e0e2434c8f671df6023c1d588bb040a454c3e28e6905d211641638328811f38fc7c790d5006e07fc3e48f610e6207c402d808e9df71acc358850f0a5615f419785a120923d9c4258287231e3bcc1d58f611f1e108c1d283890d321f1422c8f1d0592057c77d4f1d9432074419443ab808607e478e8fc30ee6108c84283aa9097063c4254f1d836a07e41638fc290971acc358850f0a5615f4294832f0ace4124143869920be3d9c4258423084a3e3c78e820502be39a2425c84b08f53d9e19785290a561acc7b381f9040a3e647798e50a0bf025423680950972100425084d50ff61c842fa905f0ba22f1a82fc095094213543fc8757209b493421e50498b42063c82484a1141a100433587eb89761faa824c095142140fe25884369f7308147b34f899f1207e47dc503d840a3e2280cd0c51fa31a1c7e3447f884611fa779c57f0aa601d489b8687210e14a42928ef30842428c91883e0865f1acc358852b0a4a14a42bf901907121a647e8832f0b422bbc0c58a7913f6484c1438af89fa315f42bf8b1c865f3fd47c48fd1058e010c1978430a057108c7e850198afe1ac429286b31642401e1b986daa00712ac80c4ff3855a44b27ecc3610b4241348b84fd58de24542697c64f1a5d3db62dd82689ed70dcc9284ab38de22aca134c6ed04d13d662d785968caf170432b86e09e8308947a0909285970d940b8426180c60b2a104c20904c13cfe01a919296ef0d7c5bb42bb86f20aea06ec0dd24113cee2f191e89e6b130c8b64f1f8d3a3c7a0e3c4a1038d3c8e22e82dc9e430dac3654ed786d205ca76ac14b21b53b2e85483d893af047c4eb4b7786d22dda763c99b08da265a740c19d1d012cae08b8b2a9d2b124c1fd4e8d8992118a214c4cf08513a2624883fc9cff0204886401d803a004c0604dad959e12f46d64e738ac614320f7c1ef1ce3133c77a4be397b611b45f14e3988da2aea717c70b08c1376e58b846d1631358e32981c30a7108c62868231244d32d625d8cb483df07bc26692489a5f0ddc37047eb8fd61352673c35f197f0e2c73f87b6997712ec3734cb586be1d1a42fc38510bd05be0b7885c99670d0c19c82de82a73fcc0f8838502a63a7a654d005170131161b48b9789761d1a0f7c60703dd2c9e24983f483df07bc37d8b2704fd07be0f784cf172d2dde1b68b76964f2c9c0f74b978c220e441cb870285b70ac416d479782c61e5a56ec5bd072d1966251882483df196437d84cf0322196437686fb188a0dd42678163099a039407084090b7e0fd48d184a30c2a0a4c6968add172e006424681ef07b119666228295188a0dd426787030b7a102425a915b170e0f7c32c8051215131d60578aaa988b311437d86150c3209fc26680e523460a645b18adc98a339b41ed4b2b88362caa622c4cf03560e4438141ab881206aa60bc14b247d2fd6293852b05bd2f56338867b18e90bee79f82fa95bb2b5c5714acf95ba11c42398ace95bb2b542368adc965b0ddc8b986e083df064406d8ae31dae045c56b90a705be07bc3158b2c972f06440c28ae320862b5a5c3c4b507b111e6157834f0562) (q (ReplayFast.packedGroup 6 0x42c204bc6c506aa124c2468dcd1b7a00ce1cf862680131ab40048097039a00cc0fb80a7020200c40ed85110a26381c0558cee83b700c484541cd806610d47364101820214442898d1107ae381a080c1f70012025c01980a713ce40f2053c06320de029c0188d0304a245e46d98513223a20347528f331b6e15646d886d5079a369a053c1012116094c28991791b6500ce03181f7014e3514356803322360404055d0830fce20542f48576814f018c83781f7039a439c01980a71a960f5c1dd8d531ab214442ac80ab1aa9073687b83cd014d04066d785112115029e018803319f5025e004821919a6086483781f70d5a0eec678855919d2209c73a4009a0de14ec29b839d043207dc362835509260d24246834f033600246698cdb032a189c2ad830919e233a435182ef104e33d404b87e712e23394288858f21d6203c4018673077e313204bd06f0a7608640fb82930c22334467282b921d60f2440940098012025c6ee87e70c22379204bc00903ee073429b839d0d8a0d54249848d0336189c04b82530fce334430882b9217236ec4048e1a812f36bc4008002801307dc0e6808b020241bc2ad84930a6e066c1ce848d0d8a0d5431380810a2214ec05386a303b615bc6d8880d102a163c41090830012025c68183cd1b4e03b4692818121023d1a053c51120de14ec6db8e1100c21ab48678257102a09948418d350012029c68a41018a2207dc0e6906f0a76368c0ed8de30ab2377c101880d102a1ef484181011a56002468280a784a2029c68441db8d4642b489141cda0de17a43f381cd1b46377403085110bd6377c2ac873b1bc507368378537073a1b141aa8493091a066c313855b039a38442f58002839b41bc2ad81cd1c0636c428887f2839b0e8c2f585ef105a37ac89183cd0efe343c841803119dd022e10d81f703b6138c0458dab00c2448c3bf9083039a42c46e141cd83ee086c6d591230efe420c335906f039a334415c86a51011073610d8dab00c207dc1288d0b0062023407480ef1a62379c1f383eb0ac9022e0ed84e303ee07343f887e7209a36bc28885eb011541363f887e70d4614fc27181f700c2448c3bf87bd210620348758809057241348588dc6a09b1f9c0fb8cd104a2002468747f18d46138c0fb85e905261fc42bb482d9b4e367c1e58dae8fe31a8c4068813102a1ef422c90832246359402f82f1065642c415c8cd11b3d07360ed84e303ee07343f88db10c0e36ea3f8c7f11003018441f41cd8fe21f9c0458511039a36ba045c53f0d4615bc04587f380c21cea045c815210620340458d6505e2113485947f18d4614fc2f487e7039a36bc6b28db10a2217c402f8573101a205475290830fe242c43c08da28fcf1b1436087e6839b018478987bd101a1dfc84186a30a7e202415c873b01260024867850f005e073412982511a1d1e062ad906f216d138e10d821903ee33846698ccb0d461e04271882719d2156c3f98cda89c707dc85787bd101a1df43f782ef0d46150c2b784e31001209e36286c10bd217ac67287e784a647f23c0c1f7043241bc3f38cd683e70f9467441db84360d3c1a48307043207dc36181db03e633846698ccb19e2150c73c855f0f7a41bc347880d19ae1a6469441f3873e1b141aa8493091a066c0f98d651b6e017c2af862720de14d46cf82811b6507ce03081f30a76157c86d8dfc83e701841cf86c50d86066c837850d0a1e14d43c0882703e61a5a413cd771c2a1aa42fc41f38a8601843618493092e119434786990bf215cc6b38d7503e6203a3c0cdc3050237ea0f9d06521a9076e10d834f06920c1c10c81f70f0241bc41386c3209a07cc6708cd319e2335c176868f0a2a1a640ed41f3a09a07cc416504d8d8635b46bb8d691ace41a434b868f08861a641de90c7209907ce17690e103e639e46ec50e18d861df43bf82e7210642cc0498443006e1a5c6e6482d8d8636ac6d18db71b3e1a3c28a80370d32422a3c0c219104e086c0fb853b105a36ac6698d651b461e0487087288f0300240498d03006609446a291791b661e0488cc80d21c33a94139482d8a760864413821b03ee20b42ac8dfd19e2436e6bb8e790efe1ef4841880d0012024c3c08d150066385412891791ab120b629d8219104e086c1a78349060e07dc2b2882d05da35b46b490db0d22432487050db8926125c231482d8926125c23181f70a761f0c3de880d0efa1164278821b0d8a1b0434886992232436c12e8285051a172441650eb8a2217ac2b7482d8a7608640fb882d19c2433c672482d89e214ec41690eb0655446629d81f71bb21e046f286af1bc1436e348869903ee14ec3e187bd101a1dfc841877d08b20b9c278821b0432438486d85e9052608640fb857719c20cac04990eb857200bc0e650e19ada1e046bc86af1ae9436e34886990d82436c8708ce921660cb47288c42a1c317442258c4ca1b7112c5d950d3977219bc5d950cb8cf636dc1768d76a1731a8c70d50b787ca36fa853c15d1ad9427e2af845f0d2d41de0ad8d48a0df1b14361819b073a14dc28643a588460e92834c5410a86368a82fc5150a26372a107c0750092083c04e504d8a2a3eb2824c4230a3e18f22a5c4490a9619f281ec5430ae517fe2a885ff0b0d1a4e164869284af150c12b502b8ba2136a7f1c401019a3e627e1c4bd0e8d3ee61b585a1038d) (ReplayFast.packedGroup 6 0x123421b81c48393001c00282610a820724211842519da355c356815b1a5244646ba41c9892e123421b8005038b002458b4007800a0cbc004848d092e370c00384371bf6108c58b4007865e370c00280090772151c6a78425162d00161978009000a001c6e18ce100c607140e483b91a9e10940b08da11bfa07fc3858daa8393071419780071b8600146708037001237ec21190d50f821f143e48ea50fc21cc479983ab1bfa35b43858cef1b55071619780070d3200f43558dfa807b14d421a40078a820cbc0028009091a082c10086ad19a6080c00385351b820f82003ccd7091a125c21b8ced084641c46438ccb0e161aea002c32f001201240028535077210d40e48699038a095c28a800704023514101842104a2354c6aa8cfb03b200f47c0425780120cbc00283b90a6a10d40e285410d32095c1008d9f084237240ec880d1d4a09cc6b3870b039a3732003c009065e012400283b90a6a10d487e82b9038a23d43e08ea50f8a1d2482c80071089071634c8dc31a9e10940ae8d6d089641c4270873481ef112484c80d6800b0cbc0028dc31bf6429c355851f08961cd40af8d4e800b00142a081c504e635d400482010d5a36cc38582030842381c07b8e0e838b1f4c40a82010d5a36cc10184211c0e07647074005800a07142a086a70402367c2119070838b00140ae813984023592002c6a720be150424b848d086e001409c82730fa21fbc83884231b9a1874178854a820711240818da08273124c1da8497091a10dc82f800508c21a9c19786bb040610840e283c90fa620540ec8138838b0cbc35d8493076a125c23086a7091a10dc1018421079203dc09cce111b92112427140f7a0be01240048341069e07642f580f70b1e203c40d813902b60b840e282390b4d04e61a4834f0616347c13a8e00800b150400485610e16001413984211c6e35cc07b8d1e800b00242b0921905d2125c1da84930e16118c33586a70a820ffc36087cd0fa21f4c83282e70fc220542b6847500da1a8c12b84232186001409c46a38d4e15042f59071084610846e4447580121c2c35185eb084235ca09cc44b08ea329409c84a104211a8e1018d708c5b23b43168b248d3f18242b746939d4a1b1436188e50a1a15847878d9e8c1b2c8458b86391609181618481ff1d3515be362827724b115361058ce48a63080c6fa452587221c12271c42319450f2624b848d086e124c1da84611c0e371c1e4800288bf1a74651444583fe448a21ac0090d861b041dc85470cbd0fae6e890d51c2d0f5e58e85d115f10f26211869d0892328a1d3c55108890cbe0958009091a080c19783e08257002424683db02560f621cac009091a0e5466a83db0c1a0f821d1c48d092e241a1cac48d0b7e185c1ef435180122bca193c009091a201429283de817720bc419901f0e6e003405d42eb85de2c4212ac19b0a56019a10cc6051bc9083630e869283b71b14361839f1ce507362248ea68013083400440fd8d861584182869681df1b0c055c5610d19029e3618e0481171a9c694402f8d4e372a004c08b0012029c10d8dab005e1a640558dfd039a015c0ed80fd01de353a0edc48d0526094c14882511cda0f7c35d86bd09ba07d20e6c0ab1b8600dc0fb8dfd22461dfc8418061012503f68bc86ba81df1ffc4048dfb0572458a055c0ef1b8641bc2ac8df9092602ac0cd848d0d8a0d541ce86271bb21a0c6a6806103ee07344058d3100f203f412a41cd8dc6353a077c037039a33bc395906503b637d428d80ee83b7094c8bc83a71a9d07366fd851f01df00dc03081f721a102ae03081f70d8613c429b8dc3006e3c546ec854f01561f0c174869708861e1a055c037203900be10d80a70012022c0fb86c50d86066c017906f1b860e54055839f0a1a143c2988535037637d46fd80ef08be1a32077cdab032a0d24360834f061237f42a682ef22461a7c30e879f18b22d9c2ce84ee8157086c004802f1b5607dc6ec80ef00631b0c346868f08860ba4055402f814e002410d8dab03ee03bc2af85591bb237e4017869105d24092017c4430f0e202c01780311a6220ac68540ef8012086c6d580a7011607dc2498349069e0c246fe82ef22461df422c81cd051a37fc30c86071bce37e43528bb9148609940778d311a1606041a841cd83ee1b0c36087e71bea073434f8dff1bf61c0419386d0839b1b0462a8c590b422d9c6ff82910e0103ee37f818f0e0102ae8008328814f002410c821b19c1019e36286c3073e0baa004c08b043207dc00480a719a6335c2a185150156336c07d800100ce331478a8cf10d4609642b7882707e233a207dc2190156336c2a181f70d8603ec40687bd1e261f0c67882e9213d02ae07d806f2191029e00481f70d5a029c0318eb30a8202ac0e685768157018c86440a78d5a002404581f7014e367c03080ab22461ef440681da84af371c101c6130fcd076e2a1883f039b433c2f487e71b8d02ae6de8f151b99029e35681f70a2a029c832880f0aee15cc81e85e90a7a41a43f38db11b5e0f942f88da6814f07dc35680ab0a2a029c8418815207a0732053c1f70d5a02ac05381cda1aa36ca055c515006e07dc055853f02033e042b940ab8a6a145436286c306aa124c246819b02020e7c28686270a7615cc40a90830155040628a80371b4640f440a908319dd02ae6db80a780c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96429b899e88ff1bd423f4537894614dc43a902b1139152e23a84bd096f128c04f8249096d14de25d84d50fee1fe4805875722de245c84988fc8a63276c899897289c709f41ce839f06063caa270c0051b02108c6ca427d84fa09644cf427d84fa172c271427d89c20ffc13e8256866f0cdc8a544d1873e0fdc26384d1133d146e1bb911289c309644cf84a309c20ffc12c899f0a23172c26d44e18a0a13fc28884e10bcd14462e58259133e22fc25e851123a61fda288c259133e128c26884d489c7128c26d44e1873e133407283f6842f085c44e44d38946134a26bc4a106c23f0a0d8c1b11d8d134e1af8fc289a326842008888896f229c8b7892088ff23ac3014475813e234a21ac8db115621b490988f2874b0e146c543a1873e0e841d243eb86f216f436d43db86f23e0a13ec4b504f90f2615683aa87730dbc83d43ab8c9e0ddc17043a78e0e02521d2c4cb151d0e8e21e8661072b0e741d084b308710d46156832f86fa0c1a193c1250cd6119a107d00b09761b9c335820e85cf19546ce427d873a45720e5c21d0395096612c818f12fd0966203839f098e0fdc061835f031a22fc261901484af027c4d542558cce1afa10bc8c9019a25020d8c64d073a0e840d8420f873e0e846914199855a0dd484d4197832e06643c1409f873e085c4cf820f07fe027c42e82551db6172c10cc4bb0dd1083e10b899f09520e7c10784d504ae12dc25e84b9132e22fc4cd81451f4d083e10787f8813f0ffc1ce8757109e1a8489780af013d085e1ce83a1095a095426e8217132e10dc8809072842f12b412a8219042d095e20f84a1041e3b1c3fc84d5096e12f48be8145117d09561ce917707b6166405785fa8433108c21280de842f0e746e78dd109ae40e2107c84f0eae0e74792924b0c560424213843d132d080e74b82168393017c01a9190838b028407488308273196c7f9409786d6168425086cc81171aa406940098abe1fd2002c08b0012001477485370d861b040e283b9080e04e434c865f079a07240e68395012d07ce3418460827304e40f98407038a00240028ee91cda195458f81c920a504e60f98009000a3ba402b8493069212341a7849715d6083c579809d1cda1e9c0398b1f1f4e0c1c09c8189191e31040978e8483e7101c00480051dd2015c249848d092e07cc1a8809d1cda1e9c0398fa70392323c6f2844b1af107ce0028e6d0012001477481c50caa101c002906f00122c7c0e48dff0aae48820e6c6ad1bfd072636086190dfd07160028e6d001200147748341069e44b20d6c493092e11846698cf119b60bbc2248c3a8257377c2248e10812f0e8c2c5408b864e001202ec5ed2209001600283ff025500be13a8e94800b00140958097005e01746ec835119c10176004852b04aa336c1d3808b1bbd00be04b812b000a00bc6ec8005001206b4020c349069e154c2ab8de30c0a368a017c09704aa370c01781ff1b5609540cd81db0a6a37ec86a84230d561f143f0847b08864312017c09704aa370c095802f006e146c12a800900ba36ac0308cef05021cac6fd90650a6a0ee41d480411b8239da02ec2550012066c69681db04ea14d46988dfb00ba0a0204bc005012e07146de87811b91071604b812b038a0724017800519b6377c34f8da320d2073435688070e9a41dc6b441cd8402080a0e4c35103e5071604b812b000a07146ef81c90399080e34f8da2839b00146ef80090416086458e41c9806e00bc28880050d8a17a434f8da320d2018439d8de30ab244fc2f341c5873e025c095802f0a221b14361848d092e066c1f281c90a1a14d421b820b006e1ab40cd86c30d8a0e7c28881c90a1a14d4707847f099e108c00486c1038a17a4709806d1652150c2d08db10e0a2bc41438d2c8393158c2af8db10fe638420e2c0090d8a1b0c0cd81c50a6a0ee42868d550a7613420e2ce0f21aa1ab475b4097825607240e2853d005e17ac0e6820320ca095c0178511000a066c1058571101a1ef412c8dcb0a6a076c04b84451b3d096601b8dd484af04ac01785eb0a7a07140e682030b1e002431585110ace1b0410586a904ae2cd459b86190d7d095e3158497091a10dc83283eb0c3223c431642038a7a17ac288880f041615c20e6c02f0a22073440786ad0ad9073666b802f0a22002483283a91982370429a83a519d907260e2802f000a36f466d80370a7a17ac1058259208107160178511000a00241a88dbd0d5a0764407906511ea35241dc83a51bc1022e02485cb0012124c82a83fc807b057c6a4402f800a00bc1018ddc805f095429883e50012080c6e38e030a7a2bcc6728037005e371c004806d1c0e0ee401e8d530d321d32036d0c3209e022a017c20300122bcc2a64005800a04aa003c5e704fa0fda002c009000a001c2a0802f077200f434c806d1a521d344068ea504e634f40e28d590e163c3c6a241c58a820732036c02f0a6a1b0c00483b9000e150400283b50d8a124c24b819b1a8e07142318d6700da112c13984d311ce1f446cf850d05ce15843e382f11b990716017853500120ee40cd80051a8e057466b806322361ca475286931e663732017c0070a82001400486c3091a1b0424b819b086e417c0e4802f1b9615cc40688131d4a11641398d67038a109c6a3815b19ae1834799919b057237342218693065613c47be41c5892e) (ReplayFast.packedGroup 6 0x1b14361852701da143403385571bca462c6dd40ed8116386c040819d1b76023617789648117006c04080051b361b143618341069e154c03a808f0d6214343bd8e1681071a640e680750d4a386a040c08d039a011c67a808d1bfe02040418de5000a366c01a820505d2022c862844306921b041a7814b1af20c2c0e486870e5a327422c87e1065a11f4053c4a111290236040819d010637940ed80051b36011c67a8205006a149c2948e171ba210c43b9908521a9020e00d8081033a1b1436180831bfe155c28682150119020e1da8081000a366c0238cf50d86124c1a4834f092e020c18582090d32210a041c0051b36011c67a8081060a42e4104408185d200146cd804719ea08141a4834f1b760c241838f15014d016e0028d9b008e33d41028349069e016c17480831b760c1c04080a79bca3d94076877e8107016c0028d9b008e33d410280350d8a1b0c249834900f60784041807f03d6079469c81891bca211c0468dff0a822be434a8a78811b00146cd804719ea08141a0834f0a4e2fd470b82c71609016e0238493092e016c041807f1bca35e40468e1b08d60bc42288c3a811b020c6f28cf5000a366c36286c30ac2211c347808f0d3208246ff405b8036016c00f86c506aa124c2468dbb011a386c0c98de50102029c3138d79011e1afc29982ed1bfe02446e84193811a386c6dd80051b36011c67a82050d8a124c1da854f03261dfc1f190ff04ba35e403c8d3904ca384c2ac85e70c120fda0c9c0051b36011c67a80eda1063cfa046cdbb00b600146cd804719ea0814789877f0fa6023404081931bc902360028d9b008e33d410280351b76016c789877f0fa6420c177808d032637941e080ec83273ccc67a40ed9af236ec02d80051b3600d40c9835309260d2403e8d39031203b46f883e51c260a0c132892b152e2ecc09480c50e2d01d636190c0808f00146cd804703ee48d40fc8dbb214601d40ea8f0904b1011e0028d9b06820d3c12b8dbb042642ac0238d5d05ba136212bc257039e0c9c6ff821f0c2e0bec7c48e1a84af001413e92351bfe095c70d853f0605095e00d8df10d8a1b0c1938dbb033a428c21085610a1a346412b8e130a5e14f42f78f271ba10c9e0028d9b0a2e150c3568573101e203484a87bd1b4a39e46ae815b1af10c0e0028d9b0a2e1ab42b9880f212a36940af8d5c84fb006c0028d9b0d8a1b0c1a0848d0d820d3c24b821f04fa36ec0fc88e305f6386c2a9850d0a4e2fd42948e17086e1832018c55300610bee1a4834f0cd60c2474d427da146075412b4259891a0f8212bc48d07bd085e1af84a31619083e200874683631b0437a81e706ad027e1a5833d05b900ae0478586803709644cf821700360e7c25d809f0362269445f84730056265c3aa820f16460e8a107c11f072a095a0d8c99b013e09644cf84711349027e12c899f003612ec13e839f073a027c3aa87f709460d7c0b984d5015e0ffc795409f84b2267c1cf900f201632ec335809f1ff60494233844d1335027e04f8259041e267a04fc259133e085c04f81b111a5085e04f89ab042e058c36084b324b5085e0c6899f07423b1a0f8c7250855006e00d897e8057403c8058ffb064e1b9a00dc01b08ea22741818259133e0e74251809f114e171c5c383ff050e40ac43a401b83160c0c1438259133e006c25d847504fa141427f84f7073e142416b81f112821004251809f128e13543788ab30fee1fe4918893320161d5c28d8e1d005507c627f85050a1213dc16b847503e20ffc26841f188ea09644cf81f1119212ec10b817f201e1fdc21f41f184b2267c0cac401094640aa00dc259133e006c23a830313b6100425182872056250a034c2a705f500ae49380218976424a00dc4b700361a6423a8259133e141427f84f700421424015858503e2062c16b8391094610d424484bb04fa0e7c1c9839d080215ac26a8fed1f9a3f7c7718fb50ff61524034819504ca0c7439081dd0cda1734836910880570a441814027880240aa00dc3030056008400d802708fe12dc1488e80896f0a1c181448989fe141428484f705ae11d410b86c888ff062c23f84ff0a0a142427b827d06060a1c16b8699073e45ac346447f8d3211d418184ff09ee0a44143858508fe236c4a0856b07223fba23fc4ff09ee0c0c143827d0a0a14240c582d707223b9c7fc82651f8911d614a830384b2267c25184890606062c29b84e307fe09644cf839d08ea21a4450886d013e12f44538603113a15ac26a87fb0e4217ec2fb44758912138c1ff8259133e11d425e84b709aa246c8dc87f888eb062c2a5847508fe232225bc4e307fe09644cf84bd09aa1fe43ab87f72016403c2a58489236a337c874854d0cd60a3c29884b724be271a2a5c53704b2267c25d84e307fe13543fc87570ae21fec39084890316152c181839d22ce246c7f085fb8b32416a2b8d16711ad12de251827d073e245c4db882501860ff423684c9138d122612c899f09c60ffc0c584b70de22acc24484a3097613543fc87570ae2459c457457184b2267c25183ff097613543fb900f073e08440be866b024a119c0d8456d8416081c71f448989460e7c25d8869111e13543fb87f91e6a1d5c2448e1d0a3621f225bc25909c60ffc25b43a389ee14241ce83a2896f267c25d84b68a9b21d48b388fc8a6f0a5c14584e307fe)) (q (ReplayFast.packedGroup 6 0x1b041a7834105ba2c140e680610692125c246805f06122c2c29286fb00830c4c5894031808e123401886110c320104149808b07be01160228f9e8117011c0188493249101060238007006201ac02086f901031ab458f404180d600141a0834f072205740af8f4500820b7435781cd160901ae0028207040235f2033c4c1162101061a4834f060e2c2c249849708ca432c58c4031800e011c018815d00810186361848d0d82125c33086630a6610e202fc6af0cc63e6c21c40418082081c02f8d650d5a01840af8d4480c31b046d282c5216a1dc41c484590e020cac35780d280bf0104103805f00c2057c69e40618d5a1b046d282c5216a1dc41c484590e020cac35782ef1aed017e356851715c901060028341069e35f4356820100820b7422e815b1b02358428a8ae4808300146be804102ba3582020c5430402001436186c105da01ac0488d8108ba14cc6a086611fb61abc2268d968063001c002808b006235f43568201008207340ad8ae51ac101060028d7d04021ab40208d6105da41fa020c0051b2a0d3c1a082df091a125c0ad843b1a82109c604403182ba001c023803100361ab40ba8493040e022c002834f06820b7c2b386c506aa123436083910e021c1435d84cf061e110c0208db31b4e0b1c008894d181e367c31385f10a5e36ba020d03d1cf6204a018c007040e022c02386c107221c0434c90690ae620343de8ea5008200c473c8d688083368c018c2731e1e3592003c047000e1854018821f0b161ad4020815f0399016e1638de08083001c02386150062087c2c586b5091a125c0208529009641148544041869e001c02386150062087c2c586b30d6a0104002834105be123424b843718120d3c1a48309000a0d0416f84e100b6108c6d9805f1c29016e1a783490612367c02f8dcc8083087c2468557214607544774031800e011c30a800506821234360834f092e00c466780410b163e2435a8cf105be33b416380610aae07542c38ce50a5210dc66b842300b63072030ccf1000a333c1a4834f19a60c2402fc1f91605010630a8349069e08540208ced0766154c2aa8309035901066698005199e1b14361834106920d3c31586ab058e0b7c0208cf10d663042020c01b0cd60bbc184894901262fe2018c007008e010410a81f7000a03ec0408d95000a35f40308493091a125c1408d810a52017c6c283bb0062365a02fc0051afa0d241a7805f00ce0c240468d9681f7001c0238041042a07dc01a808101f6017c0f281e1025636da0f0c03501f6017c0f28005069e0d0416f86a503c20b1c40441e59b6638546778ed90889017e1a4834f1e2a0c1c02f41e19b660b1c008894d1b3e14a403340fb806a03ec6f08da3025710c43b78cee81f700d40318f3f0e561ca484a8ea5086243c46d98e1500631acc0184081800e011c30a86c10d6a03ea020c6150b163e2435a804107fe04ac2468081092e124c2308005069e0d0416f8205160a2c641638e1508923782095c005069e0d0416f858b0d32124c24686c1092e36546cb812b08c2361403184491b42302c31c8c9082570ffc2468081847a07f41ec4041800a1b0402080ed0111010630a8f89006a0784294823d0bfe161c102834f0692155c1848497092611840208b19161619ec0958db701021e6a0f0c2050c2a162c35a86c101da37b40088dbe839b00140e68d95059235020e6c2c71d5d064e5668aa702d7243456140d385e236da049c57b0ea101d60028d97058a356202fc6b300e9001e02380d300be36ac00282211b1a33841028349069e0bec6fe80071e2a35b41839138800f011c069805f1b5600146c68ce1040a088417d8dfd0d8203b43628493164e181c2ac800680bf006c0028d8d19c200d410286c50d8606740498d6d00be0724395872920ca425475284311bf605ac0ed850d1bb214ec786416b800a363429988bb1b85024e0ce8ce101263c540ed8dfd0d4a00146c68341069e05ac6e1853305be37ec35d819282d700146c68205219a05646a74093800a36346708035040a1b046ec806301261cac3949065212a3a942188dfb02d6370c29191210366107c15c86630d5e43c46fe416b803606740028d8d0d8a1b0c1a086c1069e117429982dd1a9e14343308667058a158434c841f01ee37f2069c0051b1a011c1a0834f02ea0e440af815d05ba353c01f82c5039a342c0f0802f02d6034a017c213084200ba0f0cd6d0926125c6ec84630896302a069cd6d000a36341a486c1069e0c1c6d581f905da2fec5f788950d56034a0e6c0051b1a0b146b683490d820d3c05790a3060e36ac1768bfb17de398c35041758d8203b630c84dd0a49022e00285170a263652017c02f1a59020e0218f1e8103097424983d70c2e0fd202dc61d0a421a748248c1b107215f438e8c190b4205d2023c0051b36011c67a820500b60204041808b1bfe145c07681cd1bca3c546bc805f039217e48418dbb102a3d0c2b9853d04ee384a0e6c0050412366a076c08b1c361af40458dff0102020c0238cf5000a366c07682091bca07340ce81db1f8e3b442968277051a383470985eb1931073604180051b3633d41028dbb04420baa076c081010600146cd8341069e385c16f81928117020404180051b360d041a7808b01da385c16f86b903270b1c60840ed8036022c70d804719ea00146cd8205006a) (q (ReplayFast.packedGroup 6 0x12d432b86c102c6133476f841507f60fdc0f581e1085a1b820f5c3fb07ee078475841e98eae213c92590350d95079604a889283c3164c2ad803683b703c47ff817283b3217443187570ed205fc0ead24b10221a820e7c4c30365072e3aa884d03931a8489780af0b321a6a0d9d00f201646bc37481af8186172c587401b803608c20d6c01b165905d600d8ad6829b006c155412b80360d8a080c01b029903f600d83c481f7006c42040e38036169206cc01b23bd034e00d91dc8153006c05440bb803607a2049c01b2349024600d8d1c811b006c91d408b8036038a044c01b1f51020600d80d880eb006c75d406d80364662035c01b0b5901a600d8d7e80c3006c2ed405f8036353202dc01b20e9011e00d91748087006c8bf4041803645ca01fc01b1e6d00f600d8644806f006c286402d803600b2018c6ff012900be05d863c804701dc88680ad08d1004602481ca800f0a2c14687048003001c356800103ee004401880070ace011c011802f0d7640640fb8493006e05a434f83f6806f07dc24983fd04ea3b3a017c01b03ee067400286c506a61b0c1a084930a66076c76e83fd07ea0f2c1e6825b0c323ca2011c011000a1b0c1a086c1069e008c299845d05ba1982011c01b002200141a7834105be30440e6805500620674011802f00fe406a017c005069e0d0416f8c1100020d24017830b062a3102017c493000a0d3c1a082df1822073408486c1193a00040fb80310d86125c42180ef1a5a24c401b8aca8047006c0088005069e0d0416f8c11039a015408486c1193a00c40ce84930692125c011815924762b2c01780ef006f33243aa924a805f0d24249834f092e11941858c8f09823102000c0110062067400081db0a66001c3568005069e0d0416f8567005e1aec60881cd092e4314249815908c900be00380110062067400081db0a661ab4002834f06820b7c862804709261b0424b866b1e2a00bc5828c1318221a1c7688931050a2a9c5a78cc91e9e0dac42680c3075a1db46048df7181d00be78a90c5033a076c299852f005e00dc40a9083007a0b1c6ba403d839a00f4163815f19d900f601a84ea806f06740ed850f0ae615dc29e82c70bd215bc707402f800a110c3608d911b2a00bc23d87e9102a07642bb8d930bd215ba017c639193a1a1c621839106263192000c01b002200c40ce80070ace001436286c30926123424b86ad000236142a0802f006e0ae401e85610a1a1fd428781cd1f5a20347528273233635840ad8cce807b125c0028493091a361401786c30d82118464786bb0a66199c20f8e8308f500de0188001092e0014249848d1b0a00bc00386ad0022159c1a0834f006e19ac2308c8f18163c8c35d4037803600c40008497000a124c2468d85005e001c356819d0d8a1b0c6cb85610a1a143c1db402f800a110c224844b1b2e03f46b040018036001c01886ad0022067400286c50d860d04249834f092e145c000853308ba143416e853b0ac215cc230880f212a00bc5828c0b0366078c01f8bf10cf63562017c01b000e145c01886ad0d861b140ce8011000214cc286845d0ac201d40178449076d00be1628d488003006c003851700621ab4008819d039e159c00286c50d860d04249834f092e0b7c000852f0a1a14ec2b0857308c21aec4068c8f163e304475284bf03c6016c1398c41089201a2000c005069e0d0416f80070a2e00c43568567005e377470385411f5a0b1c407880d1822425475286bb036609cc0008d71077a110c07e402f800e145c356802f00b607342a08fad101a2054752908304e60b1c79f8d7502b633b2017c005069e0d0416f80070a2e00c43568567160a304435d866b005e06bc5a790950526203c2b78fad03b2377a017c6c11826011c2d08c0f0df21bec6068bfd0976460c37340118062001c023802f006e145c35680111b7a081c2a08fad101e203440a90951d4a420c6d282731e7e351c6b3815b19ad004628b86c30926125c3568207002200f402082611bc21c3402140418a2e336c7d6870d101d00f610380410079010e40791951bc61abc421403da19a00f2020c207219a1ab428b8fad101e41940af90a3075233ea01bc0050926123424b8d811b0a1ab42a081750112010401b8cce8083082c13040378a2a0014851842119fe364c2f78202805f00c40038047000a01046c080050d5a06740ed850f005e333c105803700863e042bb4043800a17a42b78d930a7a17ac0368d910a5a3652020c031033a076c00380470d8201042f4856f008637242f780ed1b7d010e10386ad00860044287805f0a5a383c29e810080bf123402f83e707b1017e24986c101da0fea020c19d03b600bc10386ad0a1e15dc407881520ca42548418da50082010c754404199ae351c0e481591acd00be36080ed005d00c60038567000a00c4110806b0102017c0208109000e159c0028031044201ac3608b21008e1be437d8b1b1cd22c4a02fc0470722001c2b380050062088403586c11642011c1a0834f0e022c4c02f8b0505be19543158b17094a225202fc0070ace0014018822100d620ec0038567000a00c4110806b0d822c841a4834f06121a1c3358e51163101060038567000a00c4110806b0d82011c1a08349091a0d3c24b82dd160a0734030805f06122c2c04586fd0081022e023800700d6159c00280310442) (ReplayFast.packedGroup 6 0x1416343925e89ef12ec7f4432782c6482a0b4c32711bd054e0b4815288fb0ddc23e414f8996053a271c37d1fcd04e61bb813889a712d432b40118a560042268c5b31b8908fe0028d9a847708fc11d40a586d2029212fc26504bd02ee28080ba80d30e0c03440d9870603620a9c55d02a5006e048801a88f30d3423c44b784ea216a198c3310e35090e1b58242892b100458e44938d821b3a23ec1a10336450221cd02f07ed10b62e881d11f7d0fb61af84bd09a60e2c07590128703128c65a42ab86be044c65f4187833e066c1bc85bd04b500ee27186c100760de40c3904323560e444754187871a00ec1bc819f033612dc2828185070e141c28081870556179c249803b06f2138c05784b50b8e03a41508b63010e03d43a087b9085625ea155c03b06f2067c0cd85bd04b64924196424d86b6083a01dc019004a030401d421f83de013a074c6df0dc21ad4383403b89c61b0425a803b235603a426681fb0936087c8e2824d0dae0a7c014850b12623e1c0ac843d083909360cf81a1049a0d5a10fc4b501d21334271803b23561b0424d821f09f2006415583cb215210b436c42ab89c600ec8d580e903f613343608501003e0aac88683f715a21152155c4f9003202b4854421f89c600ec0fd821f131224144c78261880212ec830421f8076138c0fd86c1235609848218359043e03a41c587b70eae0aac15182eb07020574498438188020e2c3dc8721033a067c0cd82210ace17d42e5924685d745bc48a42ab807607ec14f4261807607ec074824d870e0a7a10fc1fb01d200ec271821f070a13448b2421f89c6013c21c803b01d246ac36084f90032410c369824d015a270423e83f912d503a6282803b8d820dcc1c683912086079c01d828b04e6345a01dc381071a0e443608373208612d436e8f6b09ee13e400c829d0076057c0ae821f09d20cbc0748261156642a475183ff07da0bac47f82ab0cb10fb605b89028657356c1628d9884c313a41f68495093213e4285866520e6333413086c901d637ba074c3ed033633dc19582aa80773dac14e838107da0dcc36f859903ce12d436e803b1a0e2d8c1e5850109f20064014819b0b061a64559864f0d62048c28480e91a42349c8668d1a8a1306740cd8d011a260cac404450589c6064227fc4a3200913de271819f03420e441b9838d03ca0a5c0d888e889df0e340f39042864f0c9c4a58319129113a60d0819b09d10d4e257835289c718ec37b897b031a1bcc283850109c613ae2f383ed161d138e0c684d906be0e2c3da87b720161d5c271866b09d6073c46544eba01643a418d81cf033a068446188b702960e0c18844e399be1b9c240817322ce02bc45684e18b8e1a6a26ccf67072509f60ce819f04f90e060b186c107011346377898912d6013c1898958896f171c12d44a5925a22044c792131171124e1ff83fa89130ecc4ea447f833a0dc41c8838d1b7636e4821444b8c6e18bc27744458342066c1ba82dc878b113466f430587660c141e2895912ba11cc4a743c5860a0c841e24305833a111422589bd12be11b44e68313060a25da225c44b129e0d7c7a8838a88fb06740d08776889724344c94445876627544ac890d13650f164ef895d121a26e21d9c47d078a112c1d989df0642257a1d9c4a909f2142c330835f071622543db83b30eae11121e2c47d089606741e28339182e11bc4ef831b12ed11f60c6819d08960e4c182819b23f211f41ba846f137a247476288a288fb0d7c0d0819b05ba0eec08488cf137a25dc25388c502e111d61ba83ba88b306840cd8eaa8897112c22c839308df066c22ec45d0c563c7222ec4a9112911660cd839323f20d7c0ce81a1139a26f425f84a7031a233c22c845d08de0ce41ba8307123a04940be87630eae459c451446f87260d7c0d0819b05ba04240b891310ea911764e684c112ed116625f819d0342066c335867b12ee0c341848125067205f416e8763021247ea225c5010a161a342258459139212fc4ef819d03420c34184812506720e141e288cb12ba120c0be44598a161404346819d03420c841868309024a0ce41c283c51166254c874900d21c9112e22589df139225d4228c67b1ca1112e18d897712ce19bc72843bd877a277a222d24b0212400a21cc35b06ba23fa21bc001015910d63db875722dd10c63aa8e1c87c7049419743c58342066c16e811f11210ef63388976877706840cd910f05bd0ede37485ed09a90ece1d989df12be18d44de43b38766253c318895c876718cc31c89b887030e041b99042873f3c0c2118efc8693131c1a44393831e0e4c181839f13220634467835b07530e2c1d1c1cf0f690e7e1b1839e87431edc0e4c757109e07221cfc18d11720e760e781ca872b1be457b43938606257c0c7894b06c70d7c25490310d4202bc34d859903f90cbe0ce81a1065d0d4e263846e86931be423743418956137a196c019004a23ac060432b99f20b1467e4327862a0c7c4b1430f9c3a260a182c14b08810c0e377863a85f7233c1c3894485d706740cd82eb058a357c1768d7a85d7350c1768d3a855722cc066892285031c1c833427d87060a0a139c0b711a9098605b891884b3196c8794257809e295a11ad0111c1108c611a8f58842b1b0405642138a4e41aa0a7c41b029e1192104c4bd1c11080e05b90d922dd07f61b08f1083d7)))) (q (q (ReplayFast.packedGroup 6 0x6401640c1896a1032014c35b172d0096242851a804707e47da4019833a067c0118019051e0a2401285e1018200a445c8881120a102408982790f0a4852089c0c1117209f46c4896309822612060c19d033e0e1c9234029830200960118019051e00a44c8848900460064147802913220a2448e91710f6a402c0ce819f09761ba42e580250f0a0a0c07288ce804b008c00c828f00522644144891d22e21ed480584bb0dd2172c12e838304f20bec4bb84c12376273200cc0290032269a00fc4bd20c100660b48023033a067c0c08113030e00644408867071a0a1c3c28871109a025a00cc11302d2133c0c881690302061c0c280290046141c27c819d0032007c0cd802507220a1c2e480c104e602744254187822605a40c08023033a067c44d898f118e0e3414387850eaa0baa089c1810226061c0c5898e830f05a40c08401030a062c011838702c600a40b481810942133c0ce870511c212ec26a87f9030e410c11f81f91b75061e15183751aa225320c2c023050a0a2c48284bb060d06060cd877908ba25320b4c02902d20e443828169072200a40c08489132106061c8802903020e44014870108ea0e4a0b4c1e5030a05a401182850052063c0c3416983ca063c0118185050a06740d0819b109605740af8f93088a05a20c3c3b311c10616014818f03030ecc482898f1102360c4c84023830206541c88023031e0792011c023032a0a441c883890a0e14040c085e7030a11fc0e584a1043e0bbc1768fd70316061c463421f90fe24a4013896e832b06140c08029032a258c4bb892912de3e741d987b512d6402c01041958052060410f870503ca097c13288a3128a06544ee426589420d8401d8895071618ac3da900b097632ec8998b970dd219ac2f686b913b1097e0c081cb131e2204496823b8942009a10fc02903020ecc0c684a4839706140118029132225144bb829108fe074447b4185839606140ce81a12385072e0118391071a0e3c148832f033a05740cd8159088a00048218575065623720c2c18d0a0e1404275818180460a5410f892d052a00a44c88881030222e40c891b5201e072a0c0c295005226442df818110ba1d5c42786a124963c9405781090c5611644a59057061d06060c0818d1311060620484cd09f2067400c81a109761ba437385cb0cd645a40c281810622258c5f98985248611942458eca843f00a44d38f9d0f6e213c3ab802900461a849258f25225e02bc084862b0b32116482b8304804700a4283850109f20674285802305ae087c1c8838d071e0cb417288a310e2219c439836b0476410c6dd825f04ca21fc1f18fca847721c400c819b004a36640608d17077608ec43c42e5843e0e3c1c683910052006401283bd085a410c06082e51a2d10b647d89450a0e13e40ce8dbb047e07e446c82970b923d2449f43bd8046142c27c85070a020b5c10f8391071a0e3c19680cd077a000482143bd915a006401280c1016e345a196cd371a72410a10fc023005206441d988b91102264448281a91259008e011821f02c600a400c80251146264448e8391071a0e3c82180c1016e346210fc0230226006401280c109f2062c14f89050ad21664204905721520f72089c18b1101008e014838914be0a6414f811300460e2c3da900b033a068425d832d19761ba40c281810cd6172c188821f22c20ef2196c38b0f6a402c18fc4bb0dd2172c74c421f87161ed48058cbb0f6e213c25089d303fa2e5c34e859907fe186c2c089a2822700a41d98489112642744874023899e006401280c11dea0e4414f86190c22181c8d58029063e044c01188a2822700a41c8829f0c0e184430c831f043e044c82b888c843f00a41c8829f0c0e184430c831f2356008e28084f907be0f7482b8455091a008c10f8304863f13348d5850109f222048b483df07ba11540c2848d0046410c10f837a862f18cc44a430788023ee2139c8d504e616847494187833a22dc454842d1161044e1b0838b0f6e213c66e846f10f100ee25081fc805300ec014838d1102044c44f8187070a0c7a0c3c03b00520e34440819d10ce0d7c0c3887f07161ed40d8d00f2016439482e8cde830f00ec014838d1102044c18d889e822700a41c6803b08fa06c2014c03b030e1b040ce81a103360cb4440839105160dcc1488873208621c4247822506d21b7426c88790052193444f831710fe0c1c0ac832a805321e400c8029033622340918e1d02261d548a48d3e89b300ec23e865b113e223431d847311250cb601d819d03420e240d884e908fa056444f8307063f0c6c43f41b1910206740d0887906260c8443f889f0eee148a0c3c03b10d60c7c0d88881030e13642954187807621ac18f81b10d82061c8d5819105420e1c82141b18d820e442774187863e00ec435819f0342061c1c681b0830f0c7c01d886b0d8222048d59043030e064218fc03b10d60e3c1bb8881063e21e20c3c3870532061c29586ed065914ae192889e8a53104c85d8fd108c507ce20984c9077e07ca292c4ab0691148e1c981908a2f361c56643019f8e38ba071c6f106e6038a17ec30105fa0d5a051c0650142028a28ac0110c0214ac0cd90870aaa161c2c486290035144e2aa80ad1cfd00d629080351e7e0b1c10287ca8a1f2074419407180e23dda286c4151dbd14262a8852b043642f2154c4bb0551) (ReplayFast.packedGroup 6 0x3e9a03ec36f1dd501ce156818300be43e2038c081031101be0278a6c80c7397c0ff8fb480b3130c1af81b30be5015e1b681c680ab01f483c405386c2128435286ab1e2e32ea01ac40707ed004612b8c0c800700d400186b501c615ec2bc85530aae15440298fc103f207fc7c68e67035a0042029c0e30d6a000c01a805500ae154c2ab85510aaa14ec224805900a60b8c7ae8205058a39244288c0a80a7112402a85570d32014c18a80f7083e10947368f9680a715ec2ab853b0336139c7cb8ee900a6335202cc44900de07e4177832901ae139c3ea841f0f3e07742e88f8b1cda3f4a02ac5530aae3c0c78d81f903fe0bbc77b8e2b033600443008053849e41ea01ac00300ae1ad407185530aae15442aa84f10a761a6401a805303c2015478281ff1c59015602a8e2500c608147768f4d01ad015603784490c3a0bbc02a4053806a000c02b86b501c6154c2ab8699087a0164029855303f201c42118eef1e16004430082ef049e41ec0cd407183f201bc2a980830022035c77c405980b2014e1cf8f0500a63bf202cc059084601bc0ff80d71c5901660ff8e26806b000c02b86b501c61a64213803503f207fc02c82c900e210f460482e30722316c03983190335020e171857b0aae154430080490496093c82a907b05c2066c1a181d105062f1a038c0030d6a15ec2a8855509e207842a9815b1c7901a67648704806b015c34c84270006038c2bd857900b20b2401a825d225100d635a857b0aa6155c2a8806907120c640cd8ead00e60b8c01a8c09174210f41c18071050501ce2bd8073049e41ec774843d181101ce2bd857909f613c427e899903960a6a034c069087a0e4462d406980e63354736823900d101ce171839117f901a603482e30afe03b2034cba117fa0a1c5a74059884e0b2407b4055a0fa43c2029c51f0205000e02b86b501c6154c2ab855509e214ec34c839102be000c0298035032a01cc7198e49058e112430e8521010619f4720883d00aa3ce40d0863c80a715442ab855301c61ad402b815f000601641c880010af615e42aa84f10afe014c79e8069059e0b54125819b054209740ca8e4b1b6a3a2c1ab81c504f23b320cac31902b2119c2248c5c80b33ef47dd80591c8e018c06b841f084639b47ca400382be015c35a80e30a761a640fc81ff00060bbc0cd806900de065471d4069872215ec2bc84fb09e213f402982cf00d20a82001c0e303fe07e40af8391000215ec2bc85530aa213c471e8e65106e014c79e8003059e0a842f68327212e39720d0c41f084642a4720407380c608146d08f5d083e108c7a98055215100d67258f5f006a3f0202cce47040a3d6a029c0530b21015e02c805702b2068202cc05903fe038a02cc5550aae038c0398057000215ec2a985511cae33647218e5b03f20bbc71a819b106e014c72a859121ba17b43f180591ca5015e03986b501c615ec2a985570aaa1a6402b8e431f463e9477f8205041a3d547c8815b8afe39b4076ccd5100a3b2425880ed07bd015e071807302b615ec2bc91290d6a154c2ab85510aaa1a640fc81ff1cb2396c7148e3505de08340cd8e4f1d5a04f41c1805701160a0a0e5c2ad00d1056e0b080738d6a038c2bd85790aa6155c2a8855509e21a64039815f039600440ad81e180e2012c85484b11d1210ea0e5c2e3035b1804125837505c20d0c57582832251056e0fc8f731ee23bc41068f6280e71a642aa85570aa615ec35a8fa31f4a06840ad80731dfe08347848f90834315542a985571f4a3cc418682f1033503a63dd87b30f6a402c25d84a1076e00ea071c57b0aa215540d68a7901c60ffc22a40e38af6068458d80e3162603a459084a306c22e5a0d6c57b03422c6c0718b130af203a4590819f09ad038e0d6857b03422c6c2bc85530aae154425d819f03962acc58b849f09aa1fdc807900b00422be40c58a79042243948d7812505f2030c4f680e28397128c59084bb1f72135457787f7050e402c0108af8835b15ec0d68b1303422c6c2bc85530aae15442aa84bb03961bc425181e107ae2be47d08fbd004211244318b190ed21ecc233812509aa43941ff845514f1078659084bb050e2bbc0cf8fb8839715ec0d08b1b097606b458985790aae15447df83d7050e067c5778fb31f722c845598b17093e13543fc87570396193c70e8b0483970dcc80383cf0db906b62bd81a10af206b40748b20835b2c6c25d84a106c2067c3a341a18aa215540ce40e98aa215540ce857b0af22c6c25d80e915de45c43dd87b3087e067e24a89fa81d30e242bc8379096a171c074419b8aa215540cd8c3d033b131c20383f4833715e461f80e3185a12ec1af84a3041e28ea0cac4490fca43c2071c195050e2ebc0c580e2832b2d742bc8c3f1476062c0c78aaf187a061e261818588024182071caaf0af230fc9098a3a803300640714181803207aa0bac01903c1002600c80088037006400d4169803206b20a6c01902e904ae00c814c822700640954033803200ca080c019020103f600c80fc81f7006407d40d980320362069c01901a502a600c80a881270064049409180320242046c0190119022e00c808a81130064044408180320202035c01900d501a600c806880c30064030405f8032017a02dc01900b5011e00c80468087006402140418032010201ec019007900de00c8036805b)) (q (ReplayFast.packedGroup 6 0x166411d42c584f206b452a4279806209e40c88a55058a0bd61b0803b071616643db875709420d8480286a1015e415c7a88b84858b0d84053803b071616643db87570d4202bc16282f506c20e2c3db87570d4202bc01d85990d32415c1b0838b1ea21ed4805803b014e14645e989ad182a12ec374862f08f617542e987e905ed0b161b0838b0f6e1d5c35080af0076166405382c505eb415c16bc7b520160d8425d86e71ea2117a162c03b0b320d841c587b7197e0424053862b06ea1d5c35080af230e43b466382af05620fa404880890812121213ec0a3220909e601880e3191909962e2865e806300c462e828f14aa099465882871925099652a828703160b1c13242678f520bda132c4a1097609e426a87f70ff2403c8058757109e363c350924b225e3c944858b91016202d42cf859b042246bc872914b0c3a151406480f903530bac17b4031806206a462e423b8eae07162048df31f5d06a652a81c517ba062c56c829503522e3a0e2ca5503160a545e48ac504121d8c3ab916f16f501ce1ba8163055a050c1c2885f237a0534039403194aa0b5c0c581c5006208ec64684a10802484c108827d06560dc420084a1097a3f8c26a87f9109e3dec13241c58316295411d81c517ba484c65841c594aa062c11d84c30d3212840e282c504fa0dac5ef89c5019a08241128f4f0ec61d9c7b78783109e1e542ea85d30c3e1b3413385a305ea0c420e2c18b14aa08ec11c81c5026a0d245ef8c2106b3120c10443498942130c200921309aa2e9417ccd510ff107161b684a1098607145ef89c5189a03341048f4f0ec6403c3b486790cea213c3fb88631e4a44bc26a86e90a3201742c780a2838b1284261840124263e3c26d8f990422135449a8bb30b3e166c2e780c50cea1fdc0e2874305f10cbe704832da20e45ba105c20b1c990b5e52a8c7109420b5a195cbe10ce2434a194c4bd0e4e082211dc23b15b10c9e2c086b6862319f43f782ee861f120412740a3903a0be2005c00b0145076600581d883ab002c0ea430580161c4a17dc00b0e110be600587d885ef002c3f642f18016200a177c00b0fb50bb6005901e85d7002c38b4101845e0402172ceb9082e022a16bcbc1004e31ca167c58121210b1e2008c8c858b0b142008b90858b2d0c8158b90856b4414287863c85370fb410b423b95be2a7411d8ada84fb12f47f18307168509961328be084f32a341838ada84e746d406682251e9e19ac3ac4265a0962e92131c757155602bc12fc4b51d92171c24d8623238a0f4c29990a9002e107212bc65b06ee1efc0448180849f4024849423d927a23aa10fc5bd099a1b040b18ec903f610245c3853307a602fc85441ff80aa186a0e8c0cf03971d5c005836d0952492c0b980f900721cca0e3c131054a375a0e2d00f20160bdc098413586de03de1568cc700b103b6156879881d3002c1b2838b0f6e1d5c254889503fa1a84925858f01421c4c22540e381d23e7202cc76310ba337c872866b024a39ba007c1630159003631590f480170164251800f001a002c1cd839909761eb40ff885d0ec61fe426a821f01ee07140e381cb229603b48d790e519be049433581d1139644cc4b4813506fa04e4185874f12aa0a9482883650f62038c13180d483a30e6c1cc80590f5a21740e58763229612ec25187f909aa46bc06185cb03a1072e0e5821e838f087c0e381cb831622f20e3c0f700b212ec251839b07321eb43fc84d507fe1ebc42a876310ba452c8d78cdf0b96030c6c480ed0396272c34e8f24838b03dc10f80590976128c1cd83990f5a1fe426a83ff0ec621740e2818b038e040e8a591af0b9608fa07bc21f00b212ec251839b07321eb43fc84d5031603dc45e80e3110d03de10f80f703161bc402c839b073212ec3d6876310ba0d941b486e70cd61ae432788b5120246bc143810281ef03dc02c84a307360e6425d87af10aa07fc3af899513520db477d40f7843e016425d84a307360e643d687f909aa0ffc3d7885503fe1d7c55980f702e602bc11e86cd0b323eba11ec24f047a2342127c18b043d08f602c84a309760e6c1cc87ad0ff2135407188a481ef087c559805909460e6c1cc84bb0f5a21741ac836506da0da43738961123e19ac8fc87dd05ce19548488ff3036e1ae44bc86fb01ee08f439789ce847f030c6c4421f80b20e6c1cc87ad0f6e10ac4be420d8caa0ee20ffc05909460e6c1cc84bb090d07e615a919c808f18a43a9864f008e1a0c35c41eb8d0619fc01b40938d82058c2ef840903f612d42dd849b07b2106420d80510122024a0f2c0af03f507860a584411daa32ac294405980b226720eec5c30dc1066e258819a836745c40d987b483a30ffc6c441c7838e23020e5c9cf08e227820e3c473119907160e289cb08e626ba0e2c47108da26ea076c39b07323b9407641b38362077c15141af9dbe105c04441ad8e0a025202cc18f00b225f20d0d14b035e46ba02cc18d00b222f20cdd0d70826059c0b2819b02920f047d3419b80b6465c01641958cb63b22030c63f00c103b61e280ec831312bc1a4417d8de62bda01ac4ad02c6131c49880e5161e00d42f28e7f08ae000424d415b8dde23aa081c87b124a033445a40f787360e6425f8ee517e503b61cd8399090e1dac0be40e387360e64243876b0ebe05fc075817281af0e8c7ce40838996) (q (ReplayFast.packedGroup 6 0x1ac2ee83bf0c320fd2041c4cf03223e1c267800f0012020c4c6800f099e06440f9821b1656051434180db8c52036c03581c30ca60ec4659808c843707cc267800f0322051459583bd08ce16fc1f483c1017e082a034c06903d6194c10d41f38106133c0078009131a133c1328190820f3ec420c814508ce0ef48fa87050d721af43298555073200dc26883e5020e3b2a06dc39f0035020e00784cf01b6002625884130322058c265917b0826047c0a28fb120e643d40048082826f07cc00d40db899e064406d800f06be16fc204903109462aac7fe80af02120f747368d6a81b73e1c132835f0716133c38388eb06be128c00787b520160f6c16e80db026d0f6e195835f08e63d4465e42dd85ba10045cb42dd988e44cc656426586be0e2c3db87571ffa04242518aab015e003c3148145073e0e648138d6a81b7036c07083751656053401681c1017e43b416e8d6b0562171c1324169896a05a21cdc5cb23c90c5e921868307350afe1d782bd817e0f72134c6ed11d505be15f85810ee9055662d8e1d17f9003e267800f0321023e20483f4801f003c13f8155011e087c1f0816f181211cc608416f894605bc239890d193905be6448317190d0556264816f02a907b62de826882ab133c0c8808f057a05540f685cb07c212ec73e41ed881216fc26483fb09a2186c070857d03d60f8a0aac28909920f6c15d83eb091618fc00d80910d0615e41df856508d601fc149815503d90af613f800f099e064404786ed057a0f821f1c5bf028a33ac1de820b017e0fa21f0cc5b17fa243463242bd811e12ec20485bf07c21bb41af82bd0cd6402437342bd828a3ec41de86bb08320af41ec43e1828a0e7c359857d1f62106400d43d5a01e402c8d791bf22950f3e264816f8002066a047c08f099e0644007c001001d023e047816f131907c65298e1d145905be0b788eb011e06ea0b7c4cf02de06420ddca53145a06e64868a5c82df051426783ec829f287c8158a58811f0f8c0a7808f08cd053e2678191078206e4105814f011f19ac047816e83730efc04783e307c219ac0b7ccbb10ca07c43c9408f87c6133c04781910992118c24c8497091624e41cf84a3020e0e8c1fe92030b960ffc26d410789160e6405f81b9238a1894206408f899e0644267840307c6105400083c1073e13247c3820b029e0fbc343867f037602bc1ea8107015e0e6433580c307e2134401b808f02de14d41e7808701e21cf48058cba82df094429c4107829e19ac20d84a30e960d0c0838109097605bc37341bb873e0f04105814f0cfe0e647c388eb083a0f741f381bb0e95107681190a90437023c35f41bb86720d1412d82a1043606ec12a420b8112082a20ac39f017e0f8433f8399082a06440dccf8703721d2a20ac399017e0f9c1f883dd081b13441d8803683730ce41a2825b03720a821f0c0bf09920ef423283e108320ec41cc803707be0f942684403899e0f8c1f6870687df05948db43ed80d2119c1cf84c900d2119420c839909320ef467583c100020fb4105808b07ce0e8c7a383de87db0fb40c840698d5e01a21f0c3bd08ca0f8420c839887db02fc26481630e0a171c764905b102e438a1f1c4cf1f9107761bc864b03b9082e10580bd00590f5e25e840287a72bec53d8b291fc62c921e7ced104420a8209fc13f1d190ef624590fa877727ac23989f28773070c7b485b8873317142d9803684170e6401640638416018a1dbcbd708e62faa1d9c0050f9d0e8e044841b07de3a321cfc3bf0d06119a038c38700e10e6e209811303d60eb481f4399807e42321c9ce891d1904fe0a4813e85ef19d417b438f8566124a035c06b003615f46b14381957611cc5604363882612c43d3413f827e00b21a9c31111d600c21a4c18b00a10c461c88050842f1bcc1a9405198ba014410b835f07161ed40e78ac483af0de40eb4217831a01460c883110062085c52a8c71043e2e3c802848100a102a66e980a880a300c42dd84b508120fa426683d900a23e7c8b485cb1cf9085e188803118ba16ec25a83e9015e085a188ca55062232c463880310d82013c60f835b06c62e3c05b83a7200a0e2c24e8481094e1ed43db824f193e402c3ab8bdd0c9a1b9c374816d0cd6172c0848231069210ec21e8ad90922105c20a83ad075e3cd401b82e507860f3406e802c85831e2c1ad822505821f7a1b1cc71009e307c1ad8379074e0e2c3db87570b8e387438a8c9e8623323452a840107020c421a4c16301ca133449886bb0a260ff2195c40107010c460188a550976128c83084d516de1fe41bc875711d6171c76487070e2a193c6338e1d18010bd625b828285af030c42f42c58b8616c401b42798976093a11dc40109460ca2074c5610d2d029e1b2817280633244018818f014d02ee35c8f890d7d029e0188363031a0e7455e4031814e0e2401840a794aa00c405389bf01762b640278c1f09863e743da900f201646bc37386e90192151407440bb814e08ec52a908f0359029e0c88c5d04762954053828905e9029e62e84a10476295438280a7200a038c5c840a7845a09e41c3836101ca24c40ac813b0076029c1c585990c561edc16b8f3b0eae43d421e86a1082a0ebc1d680af017600da13cc361014e0e2c31587b50d72402c3358cba847709e452a804f183e00c425482c51f3a24340fe87b7193e) (ReplayFast.packedGroup 6 0x225401d85190f761ed46738cc715560a9405a80b1026208a42d38819103e1eac3a487af0822045215ac5191ca21ba433982b485df0b3c236835f07161ed48058cbb17e619ac1d28c4a859f10242668163023e47e48a2865509621efc21d813f230e001410581af1efe0f0c00d402f8d320b3c0178a37141245c43da900b0076168c2ce84a1112a21dc25d86e91976175430e82ef106a01ec31e402f859e1c440178a710716128444a87b50c56402c1c484cf0e0a472c65d435387161ed4236900b013b2fcc51e402f89461c4434c838b0f6a1edc8058757013a285c43788950076339c55584bb0dd232ec28c8039084e17542e9861d005d02761a984a3112a18ac388838b0f6a402c26684bb0dd232ec2e5866b1d32023c35d814d15c602741714353844a1c441c587b70f6a1e4480584bb0dd232ec3c185cb0cd63a641d280c31c462912167c2cf06a62d5461584a120090d4e1c48b4d07161edc3ab8389169a128c8b78aab16b202bc44a803b0e1e166482b8b50859f0e2426782cf0e0a0d7c1c587b70eae1ed48058cbb0cd645bc5cd84a124c62252167c35300620d7c1c587b520162fcc65d846d0cd60e941b88b6916be117432a87bf21220b3c86e4371886a0e2a1a9c4bb028a0d7c1c587b520161ba465d85cb0cd63ec41de84970c5205140b1839f1d32010c0a683a31c3e0fa219bc6ed066b12d428d4247827a091a159c3831bad07160618334802f3f3c0e24013802e004c0ab4119856604647f843318eaa13241ea4327855a2fd42c292550aa6138a17fc91110b9008e1fd802307ed0a061bb8d2f05010b063ab82c102d90bae1c482ff05d630920b4c5c102d10c2e11980fc82f71bb40bd42ff8a3a0c8459742fd822e046c01642f38ec236a2175c325160d07060e0802c85c3174419b425184a236a20f4c36d03d10b5669680c3245d0a461b2914284ab08b41c1838e83ab03e40ea425389761d543ab875f20161fe442b914b0cd213520bdc3770c9e1d4c15685b50b5217f402f832682030dd40b18385055a41ec0bd82df237a46c40a7805f020109463b4886305e506ee11981ba84970d2c19e82e082030404686421d86621f7a10dcbd50cde30d2109c6bd06160c242c085792141081e0fc906084070ffc01f41f987fe1d5c01f41bb87063baa0dad13315a9066e3ae916682eb462404840238a06008a0a7c2d50765011e376804680fb0df403e413f8d86143209bc00906a5041e34081f882071ac4109409d843a1452041c35d1d8501ee1b68f5080f30da4101404b86be093a01fc85d0ec6040a015c37700821b72011cf7502e9003e1b28b4c801300241438009052a0f3c09b800f00120dc48f1837d0296478c69682911d9e119a007c023001e2632011c03f11d6003c09b8009007e008c2518001017606ec32986290056086c0ae804b073e0e640da82ea805704dc0078063029e0ffc015402391d628044fb80231409012e10d809c8047041c4fe400f80120a1c26481370012003c10d8023084234b41fe4023801204dc007821b099200040cd818b052a012c2c5803f11d602741ff80790046094c09f407989463bcc3fc884f0106092c1948250801f002401f88eb099200040cd818b052a012c09b8371040e005403c914f00f6116c6968ecf001d081e47584c90002066c0c5829500f2478c0a58d2d052a0dc41c6829080f3128c2c5807904aa018c103808307a60ca43188b0085d704fc01142018402119a007c00f08cd0b762b68e5e857b032406282ea85231324233846307260bfc2b0849924ad09465808f2f15f5092e599902b15fd086e0c58f06840f2bfc1948a808403106434741518992066a025c009050e012a03cc0630929012e01f88eb009500ae0158150809701e4209800905220a54100803f009600ae341802a82a31ae42938587077e154421940798946086c1008009052a0a4401f80bb0c56149c35881510b0e012c1df85510aae122c74480791e0e212c12991ea840300fc35e86830d7e132410081130d8a066a100c009052200fc35e868723c61afc31586831fba086c14a84a307320af4783813f0046054209fc24b04a22bcc7368049238a423409f4023804608041038f60857b128c35f862b052a0a4412ac06302a3125425d81510106135406687f91f6e2c02011c0231f09086e0c5800883e7062c77a41c39e021d8a0a8c49509460f5c041409d8992066c6c483f71eea140c03b846902ea0af404e41378522002206dcfdd04a9012e35c86bd0a4e012a041ca77205629fa03ccf4700f20f04233404b89921af423083bf0b0d00fe1c88008801f054401f82fc8013012c00784cf001101ae63e847318d5012e02580830f25012e06d804a80d30db4035404b80d2012c0f9800e80d3012c04188eb00d228745248a4d14a2041e1b6806b004101a62678083020e01a40c8410788023182034c4a3001e133c08380690a221342025c04b01b7133c8e3406b9e022172025c403001e133c0258add023e1c0c8c38629026d012e0078403099e012c38185bd081207ec7648b87017e408a025c1ef165618a4035804b0386086c0a284f101b50966259825884f7216413d8e8684cb0dd481b421b8992006c04883bf011d07ce8c4862903e61a0c00d41f38d721af432985790035070e1b184c9081201ac85490230bb20ee2035c6290992))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c37d921f16960cfc5ed87dd23f203fc1b88005069a05da19fca29083e0cfa0bac4090c5205d46c4433f8946459c3ab84bd20c20ffc01f8be2866f100490f8bec859f09b425e8337243e0b3a19bd21f14510c7e5148ab314410bc659d8a1b1b062eda167cb4b030a2fb2136d21f1549098e236805084af0d7c38c421b80061aea006c00d179d07ee2368136801b0bc401081fb167e2a6410d86c708e200c42098a1f023e00346c3421b843611cc5a0421b88e628848b78d870eaa1a7489841d580ca07540b841fb804207ec10d8bd11ed6095c5f584a3097a289c200821109aa41843fb8b49201e04dc22690e484af12f4238825704b20c443d14257876e11c42398137144206145a041fb8042086c5e8825703f6098c5f0846d17b204e42608bb884c711c42398bd302720c6c5d94257979e11cc12c8bc684372a8c552847108e62a7412c8a9a83f72f142388bc083df008413f41db82961a2c186856308cd074e3fc836f1ef5054e4f28401154100be3fb87f92016213c5f98b3b20662eea010c021005e062c5de414d83a609b2065c471185100860c58021005e2ff2024c4cd1a5a054c04740238942100402b84d50b321fe476991c4804300bc010818b148e008c09b803388e2318a011c02300a200cc33583a5043500ce25d86e710ba11c43ab916f16e9008e0b18b2b028a0a64011838510be02340a6809b15c5008e0198023086e31b45b69133067e45ba019c41f0f25008e21b8c2e8043062c01780330046032c526802123ea00241ba84cf0e0a294417782568047032c5058a4d00422174011884f20660122065c4a3013f009c630404994a20ddc32790ee806700bc01980090092014203cc46d14910126167822e806700bc52384cd02c6012402880330dda07bc5bb807908da2db42048655009607ec1fd4079810e027a019c04900a201e4236803316d901e625d916f073601e2024c04716ee01240f7808716d6027e251916f016e1d540ed900b01860c7a024c145073e18a45959189012200dc0448e990086165c08d8ae30092027a03cc22520c2032c03c425780d22922117c46d18b5008e2cc84bb149a282c2e8822510523dbc1ff80c3099a008a0ffc1af1d3102260448e988067102426681630962012c32a81ff08aa16dc2d5860f00661ada0ffc409099a058c0258e9903fe11520f2c04b057e07948b441fb899a058c3df81e5800206ba056c37505dd012e2ee813f0122010c1d68eb0808b12d42e38280807708bc846402f807600bc0228bab009645c41788b38809700ec017804517560e243da900b09ee32ec899847300a219ac5cf8e211745011601d802f008a012c513838904ae09642398a20809700ec0178045144e014c5144045807600bc0258337099a058c27f84bb071a01145a3403b807607ec516403b807600bc0fd826305e2058c3608389094640140f2838d09720144056847316a1098e0b184cd146a1b04251835f200a0e2c5ab87b70012098a0fdc1fb007600bc1a98009071201ec028435387120a7c0b184cd008907ee0fd803b005e0cde10f84cf001213343608163096a171c475825f072e459423c90de83f7128c017803b03f6058c2668045066e009c23984ff17110cde1c4825904af11c402841fb82c613342518045004e40145cc4045896a0ddc8e781fb22b607bc02280a8807700bc025803b026e01ee2388a5a8077095c029836107161edc3ab803b0b32128c50a8aab1fb202bc537905700f6298a178c471026d095e0b18a73071211c4028843708e62992025c02f009604dc12b84a109720d84107823904d311c415a425788e23272025c02f009612840298ca883db45bc5ce404b894640145c1402f805e012c13481ed23ea28620f6c02f009609a48fa813709720d7c0f6824f146507b6017804b04d247d409b81ed04ad09a6025802f026e12e41c691f504d2303a025c04b066e0bc450f43378656012a0bdc4b920c1012e0178389009605ec5128a190dda011c3d1805104f311b4510417b809600bc0bd8a330dda0e2426680931eda014412bc46d145d05ee327837702f6284c112835f22e2339c3da81091a6604c20bdc35f071205ec37680470f460d4c028404b805e012c0f2c4a306be40141c58b550f6e1d5c0f28aaa8203089403c404b8712128c1af8ce7200a04241d582af0096014425c846d0e8e0ffc19b82571711012e1d582af0686193c171814502c20124046402f805e012c0808137071e28b2080c02f009604045048a37012e40a48b84101805e012c0808bad1b062ce2080c389169a09e2025c101026e00241ba807300950e3e25c838c809712e42f48389099e1c1417784a300960d84107835280970e3c0258a28871f0d7c107438d88020d7c251874682030bc4071810114510bc61af8278805f00bc5e884bb0942225401d8f9d0a321ed480586e91976163c2a2861d0bae208c49782f0820313fc5a5402f805e04dc08086990472304c15ac4a108da0ad2177c65501fe3fcc35f86b90562451a080c2ef005e0e342518137112a3944315867b020228ea15ac36109720e2c44a803b056a1ed21c6c13706be0e348048cba871b19ac33d83a514890dc632a80ff1fe61ae435f82b10af21a5a177c02f026e0dd411c82ef06e2326a15ad00b05690bbe1ba823905de0dc67ce87b70eae128425c836108da) (ReplayFast.packedGroup 6 0x1ec0188a4706de24dc90d407b805e01ea073c98d005f00bc08f8013022e046c16c836f01ce3fdc90d862b069e04142388d8703da1bac62c411b822e00bc08f80251fee18ac28b4117805e047c009811705b20dbc0738ff7243618ac1a6811b086e00c208dc471173a2d9c1798f24822f0094544402f82360b640738139097a0094017811682732e042398b7881cf0dbc0738012823701f40128381112e0b9c8b7875f10ae0a3c0ba410582a200c2074c2bd0455039e156924e80ff11c4533407d87120b62033cab708e62ac2031d0471e41004e01284cf214a019c360801300c6046c0c8837f0272079c17b826f029e06f408287fd0db5018e0b082db0026019c2678025214a064403e813903ce01fc0a480630d8244dc2ab9089020a0b448f9407d8d820ab4193839103ce03a2009c0670d82133c01290a505b6004c1aa819f094612ec77987f70ff2402c3ab82d306a6418417a401380ce0b6c0b0802500fa004c12c812501ce128c0cf8ef30fee403c8724139804a39c2073ca7b08e62a02009c125099e0094852801305460e44900837f0f460abc10285cb1b5901f60b081390296376a033c4cf004a429403e82db0dfe019c073811f0236056417b8183022f00c4567846d08e2130462440e780fa133c16d86ff00ce058401290a500fe039c031c58b00c501fe009920105ee0abc03f815680cf0b641bf84cf004a429416d807d0976069c08b811f02360564033808b0306256c26481170236022c08f82fd02ce08cc14185e504f608042c5898d07ca12548308e9d15e9069e01281a6840b004c0ab920106960c2a0d3c4bb02c20494251819f09aa1fdc3fc900f109e439418f40e784ee039a033c031159e11c403341839f8e119c2c68e6b09ea3d5a082c2dd040a15b47c240e789923f1c13a8e89060101f62678025214a0b6416d807d00020d5203ec383099e1bfc156907b1dc205840c184e5000a052c03e86210e7e3f9c7f290891c3233cc3528a6680fb001415683830c920b3c073807d00ea069c138810481cf126424780e686ab0ab488181bb05f90c2e4b691fe85eb44cc57642d385a62bd20ddc16703750b6e14782d9899e00940c841058abe0412169d16f140500968108024837b0b6416941059d1248c407340e9a112018a012c0250316133c082893123a2423c0ae8705247247c40de80d30c863f7428482e2800f088400380e8820b062c08289311f0e47440ae8691037a0bd417181bf01a60b6c1b142f59f0e062c1678362837b24c40a08f87099a03941c383fd218a41e480b830b050504160c59238804b04143278371070e00940de80e5126213348e880fd075647c411982b101a60bd2012c1050c9e0ddc0c580e505460d5437685e100490dc62658145165601c408d925305c50416847810486c70144267878f08e211b42518a67200a2e2a1aac6190c261b6a1a9d13313f104160c584cf0e0e3e1c3d183770d8204120e9ca4503a641845b4434788022972197c4bd012e3ee4427820282d313c42798168863f29fc18f8a7481b3444406c40e981d21af2183ced70d422e32082c4b50dba041449842f780c6437442542cf8cba1924069410582c60412100c20108c509062608c4a83a7315c2008a4482eb025c183403f807e00540f78f6b006100fe09b802102a607bc00a803f0062487c0ba8a5506220d1c3d18ca082eb128c1298a5482030da41129033109a214c42a81310f1a1c8c1528243205a05c201fc36f14aa00c41888137151a479c0804015848205d40f78021079e002400a8f6b0012102401f8757109e0b3c92586a1225e3c9408480af0b3218ac1ee81d305c50b3e17b916f14ca11cc539424182a605d419783cf001212f416782410946094c532826d141d0b3e25182cf14b212f470481c319350b3e12982cf14b90cbe0f7817502a6487c12c84a3001212f41a9832f04810d4e004832f23020d1e25e8e090ec611cc3ab916f17310cbe129898c848329841978b8882eb07bc0a98021048200241a980158df646241b18629099210240ba8091002a0d1c04790a9077e010c1ee4353894627a419fc0271591090619f800906de0d4c1e783bb05ce361c8b780b7044a0dac31587550eb61e3412081a322560b7a1a9cf6b079e225a19fc3cf09460eec0138306866f2ba401389f4863f025c541430795ce11cc56940178eae213c00b41c386da070a17bcb8d08e62e72178ca0f08e62852173ca9308e62a2a0bbc17705c311cc56542cf80d24532136c5a106d60b82129c401065107e61aa815082ef13fc5454153801a2e8207bc4bd005f41840fc916e801b003401081ef005e0a540a98177005e0dbc09b80f709822eba0a9c177005e12ec250836f026e054c26a87f70ff2402c5f98f7b152d05de01784a304da04dc0fd831f066e12ec26087eb09aa19ac3fb900f21ca04947378bbb15662ec2017c02f02ee2f1c106d1f905ce074e14b8cd482ef2cfc0bb802f153212f437d80690dce19ac35c8e45143d00be0bb82cf03a612f436384a104a6281c5a38b410802047c26a820d06c600bc0184253897a2f341838a1e83a70cfc25e80692296337c2a2836d094223e45038b470802094c2e684d507ae3e3c350924b03a6167c01c810d05e20af417b433f8d8e11b40188a1f097a081c6c742cf82ee2a1455084bb060e27920bbc36f04da)) (q (ReplayFast.packedGroup 6 0x58c0c584cd002604fc17484b90886002c2678021126204ec15b805b00ce032c0c2847116ad019e515831b1469016e0c5805906f61c1449880e5070e058c266813f00020d5c11980fd004a194406983fd222e01aa02cc163099a04fc360864d1dbe00940d780671d3e0ce41a284d30e2a060402c85af07a210f401b908d02be016c1e18e8900da0212033c6c1099a058c3268025035e05040ac80fd087a016419e908d079a10e41fd40598e2a0f2c0c0400782c6133409f818b070e039449891d102760adc02c870506f6019c328800701a60ebc1fe91170a8e01ae28986bc80cf10f40e686bf01760eb42bd807480b3474449880e5099a12c40b186c10c9a009421e80fd075a03741e6812a800f458c32083870316058c09d815d09da444415181130af6001a012c11d075e10f2009c0250316004c02c8c5a8027019c01083650026062c0128a21141e29248b8822506261edc3c18a3d054a0e148d0898c80cf3e1c009c025002601ac033818b00420d942518bbf16da12ec112916f03361d5415282a7201630bc70586e680d7004c012806703162db425d8185211e31aa033c013004a062c5244013804a0e24028801300b313fc5bc401380b200841af80251442283c8b8822500261ed40988143070a217c3c881c480b30094005805909fe2d44189902116bd0166012800b145e0c4c8108a3c804b127c01284bb00b2387448687570ff211b426a83490316291c200818b09961e4c630804718c9016602c8f87004101660c58262804b00941558020804b0e242368024808f1bb404940259f0e0142009ca3d05fe0272005c4a30572002c010827f06de0ae4005800d00b208940128013007e12e4010804700ce083407f8337054a0dac7a0819b13e1019e15c800b007e11b401280211585016615c800b0042133c0c880250572002c01089e3004a0ae4009800b007e00840068027152208342368a8a804b128c15c800b03de019c02c82b90026002c01f800d00d611b41b782ad01fe009409a8a6480d7019c00982b9001600fc006846d00d6083401284c1147901ae15c800b007e11b41b7806700b2004c006806b23f203fc0d182a5044a01ec1b5878302621d8c3c48da91bd2090c520407b897213040e9406b86de0904012810114c1019e03382b9001600842678191055a016415c8013001600fc1b780ff08da04d45c640678572002c01f84c116b9016615c800b03de011e90f8013808e0ae4005803f0042004a023c2b9001600fc0068471008e009452d404788e22e02012c32d1bd1004e2388aca8017133c012800b0026275c0c891f9037e047c32a824b02420dbc1bf80ff05620abc023402f89aa11c45cc84011429004e0098025099e00bc0c8401380160094267801315660642009c00b0cb6047c0098121198647dc125834305620abc0df804781a6022c7d5402b8942127c5c6400b804a002c0338a8b00b201ac015804708da2a32035c0250016019c5458059005611b40358a8c80cf016401580b90016019c023807d16f5019e02c802b0172002c033921f00f60d7c03e80b316c101f623684c116bd01ee5b6846d16dd019e02c802b0172002c90f806704ae2d7425e84a309aa0ffc01580590c9e25443aa8ffd1556042405782e3096a3142033c11716e500ae09c800b8056002c251805906ee019c32786ed0db6183c35f4067804a019c80283ba80cf0a3c55d838108da011c55e402b804a002c02c802b00ce01ac03d8ad308da2b6a03dc3770c9e43bc2d78169066a12ec8b88ce70f6a042480583ab056200dc00186bb0cd61b9a035c1171591019e01580250016016490f8ab8805700940058059099e01ac1c48acf096a1c1c14085af0056076c8b887b52016019c17081b480d7009400584a307022b3c1bf83bb0026459c03d84bb0eaa06148058ae722662ad2005c2db00d6097415c807d04ba002a05cc3770d820d541e440b392a217ca005c29b09460d7425e917119ce1ed43db8111021a403c3ab8ffb02fe3b5c0cb800a80fb0a6c25184bd22e2339c3da87b7201e1d5c7fd817f1dae019407c80b90166045406a87390e8901ae02c806b00fa03dc90f8c6a81ef12f40c2921f149101f603e80f718d501f625e8185131901ae02c806b08da041403e84a3097a459c8308757243e080c639410580b201ac25e81850209045e314864f06ee0cd40b490ef0b5e00dc0f5821a820b487c523407da43e2932035c07d00d603de145801280fb12f40c2918480b3016403e8a0c81eb0db43ab884f241e05c203ec02500b227a416d805914ba294c2368a55065e2962017c28b005d016603e84a300b203d415c8b83097a0db45bf840109aa1fdc3fc900f0eae213c9258f25084e242487281d5235d03d614d828f16d5016603e80f5051e128c8b387570eaa403c25e9061080203dc0188da908da016462340f781ee01f207ac4a322ce1d543ab84bd20c20a6c07a8203006103d68078da908da30bc15682b280fb009454482d9051e009403e826115d101f616c828f004a360c564407b83be305a009c013005e01ec08f83970cb60fcc171407b931a01ec25e807d051e03d409c90610802326207ac07b00fa0a3c239813901cf12f48308401190901f63c9829b00f7004c043802505ce05dc05b916f07021d6c147874101ea1004564402f8026039c08f807d005e) (q (ReplayFast.packedGroup 6 0x3a2068c4050536025a035ca1f097a01ac51990930ba2218c7e5876902fe03440658877097a04a42368a2f000e07642388a37059a28d2035c0cb00d603d452c84a106ce12f484985d104da21747e5819701b903d653884a3068e40aa035c06b08e229bc0038405059a29341558a6080d7128c25e909310ba1d5c81583ff000e12d42e3806b07bd03a636586cd00bb18dc051805c81bb037409681d081cf0dd40dd8355055a3b8488181c0814f07ec0034017814e02bc00b40cb826e001a03ecfe300f902f60488ebe80ff110c267807e8177017c6b740a9896a13340d580a88173017c35e409798d611b46394093a01e402c0d891af05aa452a042c37501fd01c6602831b17ed012e204804a80930dbc1934019899a0062023d08f009100fe0b282548077054c5d3401f8472007a018c2b9007d00be05e803a801b0ae4006402b8992011a00cc163035d005e360825e800f006401580bb005e001c0158019003e12f42518b83006213542008b7f002e024a018c07b0fed00be00f8a0c800f001c00f8a888057006400f86c102a22dec00f801901722acc2518f6b000e12ec01787f720162a248078070803f00ac00c801f006245bc3aa80e70032000400f802b097a02e401881851ed6018e0a880848063296c00084710195007e01580b90032001c55980e9006245bc6c387550c56402c00f86fb2489007e8b787550002054403d801e806300ac05c8019156603a4251800b012e1bec01885810d7a1afc335862b00c6337a018ca2d13f60c546a88a3b10ba1d8c0f080710061025e00c802b01722acc0748a59079e025c018807b109903a652e916f0eaa039e1e7807b0061032e0a88a548057002c05c8007094600ac553828f13d22a6405b8225014902ee1e780308057001c08989e8803302ec00c800b16a2283c01580cb000e2a2c5c680b9051e0d645a040cb820a00ae00c800701762a2c50784bd00162d445c48401019600ac5c6825309aa0d9c7c787f70ff2166c5a88b8d109e0d9c3658757141e24241838171016a02c408582c3201e46bc07481308197006405d8b89017202ec00c8a0f0802001c54584bd00162d44251836504a613543fb87f90ff6402c3ab872102e205cc085810f0162032c5c5900b201e02e405d801916820dfc0038a8b141e24248d7914b22660af42e68b5f0456071a065c4b515161bc47ea859919be039c2fb40bb8032032c05d80f501ee24345c140f78172002c5048b5903860824147815281eb041405dc0f50196006405d80f7097a127c17881011c3902ee00c80f5017503de2398b9881eb032c00c80f7021a12f424f800b16b22d54504840109aa03d43fc40f78032127c06580f7021b283424f84bd1c3a1d543ab846d201e402c3fc817f0432135406185cb07fe10046c48b908203100412440f781721bc41b984bd00162d54504840109aa1fec39086df0b3217dc10880e78ace11da065c0190196001c05c800b150e24347b58a948197001c00c8a91000e00640058a87093e278c2008e1d0eae1fe4779405992a2213200cc0190172001c005805914a6032c073916f0eaa403c104828f178d032e07b8aa880b302e47b580590032001c073826115a5016652980198032001c005847308da2b2c608810101950066003846d0172002c00c86fb021a00c40c980590862403c80590e519be049433586b90d7a15f433386230b290166005833100b1043605c800b000e3dac00cc46d021a006401880f7022a06e200cc10d08da006400f8113022b12f41038e1c822709845644111867e2a6200fc2c7003e2b1200cc1f113d229543aa900f21ca04941cf8018821b303c5168187154d04167b580b88203127c25e8e1d0eae1fe410184d481ef05ac56640e588da31aa06ec44d1e9d035623684711959034e2368ad28197323c2398c808177002c5a8847316ad02e6003827e813b04f408c409390ba1d8c0384085991a01f62388c9880f7403c8058071878a4392035c0af014d016e09181650f4900b60a38383048e00b202cca2d22de2d3a009c4b1087610f420b83af00e1001e003801302c610dc1a4400f8962058c26581450826118c85d83170d8a442a003c0070026003c02d818b06ca01645c18f6d16d60c845c0405996d6005c8d6400f83160164003806b09fe11c463183ff0026058c7b68c651b0e18ac000800e80d705ec02cc0070946016403e818b07fe002c504801300d6050c1c2811900f501f6009807d0316282a03ec00b141212e419084d5142a1fe47b68d51142d0166003818b00b2016c0358013028604641c283ff00f70234036c11d075e387c099406b94760c4c523406794a20c4c522405ba11e008202cc18b0946001c25c801309aa1fe4622806d1eda005c528400f804a133402581fe800f12e400580070316003c02c805b0196019c2388c7c80b7016c810806a80b301b402c807588e229ba036c471149d016625c835f049e11c451390211485003e0c580070972110c0098059001e24ec0358b6509fe30ca035c18506562d6a007c18b0016003c00384b900d624ec520406b948e093c07181d3204228a2033c4ff06422e6202dc4a3030a009c1958b3c800f12e40c5805b000e019c035847118fa06145ba406b894612e4802838d08e22e62033c4710626293a003c05b0316004c17484430016133c003829e80b7) (ReplayFast.packedGroup 6 0x292c1908a6a8027000c342400d898e126a005c00300dd0026001804e800b1e2c10e4003801a000c00582890006002c06584b904720ae400280150942014c1b08009041e0ad2004c015000a032c22880030196002c00a800508da133c00682870d8e1c14029822d0012004c1c3801706ea290c1778046802b0014065835f07f2001400a832b0006002c006822d0012004c1c38017050e133c0228c56802b00141af80cb07f2000c005800d045a00240098387002e0a1c267804514890016001800b0012032c0068287099e005436384a10e0a007c002867b08e21fac2008097015a31f2002c015099e000c005800d050e1b1c382801f094208b40048013070e005c06584b906ea0014619401f8006002c006822d0012004c1c3801701960a1c1ba8a3917e611c40348a4f05de292200ac00300160034116800900260e1c00b80cb050e128c010801f18fe005461b40218006002c0068287099e011452840058802015c26a85990ff209943ab86a1015e096c0029115010200bc07e8930803f000c005800d050e133c022401786ea01cc3cb8143074a03bc91f40138006002c006828704fd001e360803f01cd000e001800d0512001a001c0170026000c00f80cb004209a460240218042000c1958bfc8043000c5164013802e000c0118021000e019c0094023800e004c0018067146d0086615832b180d004e25d8003001a029c5178c19002606141438b50802728bc5ff832b1831000e0068007050e000c00680070512001c004802900660034009831305360cac5649021187d004e1b284a3019612e400680210962318420084d50fee1fe4805807b109e07a45f98ab90d961244011842f185a050c31580128043128c06584b9001a025c013840109aa1fdc03d80208067003463283130536310c8108acc8053001c0068287000e003452e8a4701c60a2452c4003802e000c019800d000e032c238846d062600a414482cd008f28f41958c4680530c4c0068a43094600a41448c54806700cc00184a3001a001c0048289059a009e065846d185e01ac04b80158cf610043f54003800e009c00182cd001a001c14480cb08da011c530829b20420052023c4bb071a294a001c00d000e0a241bc80470966075c38a864d03ba16c402f8ebd0d760b140018c60808f08bc06540278196001c0068033004e11b423884a300fe00a41448cac806700cc06540278512019a00bc017001900868108e38802f0a1c003400d802e009c00684cd02c601b40034017819600340c580070972009c00680170042012c2368bbf17b60c4c3ce8bb10dce050c335830d0526011a025c027043e0032013c063004e005c025832b1799012e00b8bbc805312ec1264027802e009c5128a1d01c628a2013c0cb004e019c003402784f2005e0318029003e001c09b80170942009c02e8029002e001c00684cd02c6012c03684a1013d012e01480170942009c0068021000e04dc2368367003e12ec07289810096135403a885d10c2402c3ab884f0f2a089c350924b0d961b343c180b5016203ac085862f0c6e08a42d3881905da0bec2ea814c80eb133437486e717e6172c3358c2f011e031c1498d2c80970d9c3fb87f92016213c37486e70d961b342ea85d30ce618dc13e4017800e04dc00684bb0042012c1ad824f12ae0c4c3da87b720161d5c373846d0cd6005c10f8293008e031c6214017800e002400b80671935005e00684cd0042058c65784a3002d012e0038137001a13340b1804b0812087c2df846d03ca31ba025c007026e012c03384a3004e31fa033c4cf0479012e251802701c900a600684cd02c6001c0148a470096019c036c4090b7e0792033c00d0042001c025831309760d9c12784a314820be442f8143013a1354070820b07fe01b2025c007026e11b45294029800e04dc238800d099a12ec010816300ea0d6c12780790812087c01485bf057e019c025809d011101e609b8a7114de11b41668a6080eb001c5288a4f059a01aa014c4a3000e04dc796806b005211b453240298dda16f415d83eb0c7e024400d85790c360ffc014406b800e01e409b40638316003202ec4711f3a394415a87b70ce619dc22382a90f5a174c427875706da1a84792912f032e0172006c00d0852001a02ec0b10a32099a018cf6b032100560698136801b005400684a3022100564f4800d80ba002c1ba800d0062005403182090ed2218c26090e900d6065403a80ff055a30fa03ac07d197901ae104876910c611b43b184c121d2002c1ba8c47195a47d47bd8cae80c7005402e80310016130452082ad08da29840428074802b0174006823b001a0ae4018800b097a005420f90930ba23f2c0968129032a220c0ec8a5c802b002c11c82b9002a00c400684bd0982424c2e8885d10c63f2c3b48125025a46bc23680cf111628f403181cb14c9018e00584cf23ea3b24022864706a202ac737405d80ba2f34065806b00ba128c2008153097a13543f583d709b61fdc3fc80c9018a173480790e5089e1f5c1e3875706ca0b2c0cb830480bb128c03582090ed2218c8a580cd1e9e484c3b1832901a2174c2ea801f000e04dc339805d0d820b34031405d981e213c64d83670d9644bc0cb805c81a30ca4104876910c6452c2e985d5019a3d3c9098763109e007c0038137001211b406a8673183226d40688caf06ce)))) (q (q (ReplayFast.packedGroup 6 0x129c3db85c70eae31d434d40238d3228ec8b887b50f6e402c3ab90e91876456412c89b11871007e21583a101b9004e0f9804b052a0252005c00b0032004c0b1821f099a00ac0d591690c0e0302009c0190062002e00c801f1092062c00580130159007e03a80d300160c5404240198066007c00c805d0076029a00fc01f0192062c00c805d098202d200fc023000602d400c805d003e0ccc00b80b3014d007e05a84c300660254035801900ba011c053800900520a9c1488365003e0a1c254819b00f9011e00c805d0077002418980288047008c01980cd000602d2011c003016a130c01180a7006608d4004803a8047008c04a80328047000c1c48047006600240728003003200a4486802303f2018a023c0b5003201743638033012a270c00f4019808e00640c840478066025400c80b5008e00a40248057002e03348da8f4f0ec619ac33787570622387492f8062809302541be8389003202d4023802901d21a6400f801706ca46d406682730ec63d2c42785d30baa44bc7928519220a18bc051404386b6010a00cc04700520d9401980950316029c086838b0d821edc3ab8e1d00c6217c0fa80250031011e0048032808702dc160400d895a0032020c00300a1003e24090048007062c007818d000500ae10f80a8801f3e1c0c5800f0542058c0a2804703160634007810d042a1b047c384cb096a449c1f7802b0082026c0b0804d238a171c14f4041828a011c0c5818d001e04340b182151f0e002436084cb096a0fbc02d81610132082c14f402b9d6a00e419c808c80371d5c70e80d0801f063402380091f0e003c0b785050055003e007818d008e002400d802b8dda008200dc18d008e00240a2839f1f0e062c0158409003618ac0248fdd01b6010c29983d9093a0164034809701aa033c153804102020a4c03f4059912a004a024c4cb02c615f408183bd0dc9006e20486b90d7e19fc07d857d003602f2023c18d009501061b28225016e04c43aa822280770d6c0144039a0c6408c8774033806627c40c680e68067039c0c78039149a00cc1908a6e8067039c0198a710dde18ec073403980720104537803b064a280201dc047142600a40208a6f06362904156803b14e20d7c67181990cb6042481891ef14c1011e01780e6808300a40738f67007629c2019c033149900ee0198039949a063c073403389520db444c838b112a07f43da87b70a32403c80587570d42492c01c84c30dce452c87291af0a8a18742c7806501f202840d4402f839e29f200fc01f014e03943788056803f007c63e86ef18fd007e37e86f71979005e00f828f000a005c00f803b051e00bc039803301fa0c5418e809d243e01ba019c3730d8200cc04e832300de1bc4082403b802e007c1c8806d00e600ec093828f005e041402080fd031602c402c912e808301041bf836f055a036416f404180e6039c03783230ad602741b78ee1009237fc1aa403b850e020414780e70b32168403683731d1d00ce1aa8ee0805f0a3c0028287005e398489e828f0066020407385a100da0dcc8774033805e02741438e611c6244f41c88f1905923fd2017c0090095007e00f802f01e9007e1c88295003d00be00b8239053a005c07b818b01de00cc6c7802e80671d54004803b00f20c540708409012500be7b580ea803f025407b401785160a5c0c7800501ed005620384ad0f421a6a002c3910129000e00180ff000a00240374005802e000c07f831b001203f2001c017006600540858003051a007c00280150216005c1498002803f019c190803a800b005c01980150322007c1c587b50f6e1e44017832100f602dc002402f805e027a019c009002e01bc1928073055a46ac0c883850eee47240f180f7006602041ba81b719c646f4770862b0082042406f806c806745c43da87b70f2200be16b8082802f038c0178009002d00be071802f001203fa017c0e302160a340718009012e042c0178293021500be03480e300fe02dc1128005014a1d8c25480ad0356217c8da80c48043014c0108046805300a40178aac805300cc014863b011d000e00182ea821b000c0d6401180060042085c003074d04160018178812b000c04a410180061a2207fc003046d03f60018a3e81ef000c51140f580062d12077c003153d03ae0018be881d3000c4e840e7800629a2072c0031971038e0018a4a81c3000c5da40dd800630f206ac0031861034e0018c5281a3000c64140cf800631a2065c003191503260018cb0818f000c56340c580062afa05ac00315c102c600189ee815b000c63d40ab8006317a053c00318ed027e0018b52813b000c51840978006300a047c003184502160018c268103000c508407f80062dc203ec003172501ee0018b9480f3000c57e407580062cc2039c00313fd01c60018b1a80df000c535406d800629b2035c00317c901a60018bc280cf000c5f340638006329a02ec003189d015e0018cb680a7000c64b404f80063252025c00314ad011e0018c0c808b000c5e5403f80062df2019c003031e308a014c003184600a461486ef1856000c1ce8c22805f000c0c68c228053301451984c300e20c94584835f046a2ea414281b316a9009e25786ef09bd008e0018c4f19722b84611890d0982329c21b83108043000c4868c82803f000c4c5401780060bac63c8c0306462c5200ac0031462) (q (ReplayFast.packedGroup 5 0xdd40128a5d06c20ab485f402586be002c00480250046085c00a8a591592130c18d8235003e2f341928321163a03b401440258606002200cc7e3003d005600483890bd200540fb8019006a0a8200cc015001200944f48019141a009c52e815b064a008a013c02513d2035c004402580120d7c1c587b5039e00941af838b0f6e1d5c3da900b001200ac5558ea1002a0d7c1c587b70eae0024012802b1556129c5618407098e1ee43a087b520160e242e583fb018603cc2f68127086e014401390e9004500ae05780b70d36171c544402586be0e2c3db8009003607245664015802a002400d8a79006a0e242f482a0802b00241af801b08561ed43db87b920161d5c3c58741004a00ac2638407005a27a454489b122ce02dc561848102da093c37481091532172c1fd819d0462030c00a80f10b32021c12281a3005e431402a8220805f400c1df803c805b002420384c7071200d40208009241a43a450f8b3f004626c43778341178d00ae3ab835f0012072452e8acd170600d48b3830f17a1009621587b70f6a402c00d8009071200940e48acd006a2f449068040804b10ac3da900b00120e240ad85c7004643a40288025017e1a6a012c00911d613742e38379004312b41ec83cf0071006e1af83a900110066017800880170634004c0090096002c84e80528017012c00480b700220d6c1c4800b02160e2c80287b50f6e1204253900b0eae010c37386e901a205b4022866b0b9619340848025087a43d4189841705ca007c04583cd241200b2005c00b00210026008803f0012014c00c800b80160c84011401980220d6c025838902160e2c3db82cd00350026008832100461b1c02580090062007c00c80cb0d0e497c0104019805612a4363804b001212fc010891300221e7437485cb0dce19ac1908023007e0064018801f0d723af435d860b0af215f46e2803680630c4c008402b8d8e012c1c485e90219008e52d802b18c6013c1af802319320e2c3da87b7039e1d5c0e48acb193a00d45e7824f0902459c5558b81015e1382011c04f00462b2c0188b811fd60e7464e40318056318c017804e8057063c0274023831a013a00ec3f700ee00f4764801d110a341c095400b8d8e17a401181890015008e2dd80230dda00c415d802b1b8a00dc2bc80b880631bb401580231ed6177c8e7833b06720cf42cb803700be02ec18481e3053100ae31f810709161b62011c02b0d8e17a40c4800b0dda03048e780230d620cec19c821280571bb435f8fdd0c960242011c64b00c1007e00f8c2d031e037200fc023003e310a011c0dd00460c0c620402381ba008c5ae869922b206541af8c390716) (ReplayFast.packedGroup 4 0x73c3aa916702aa2dac1bb822d0b8e0994010400b898a05f2004c005000602ac004830318c900260018005073a02aa003c005000602ac003885d0ec60682003c0050006316c004801f148e129c3ab916702aa2dac00580230cde3a447a78c65019a001c5de400b800600143ab815506ea0ab40558f67198e3192004c40f0986001400180ab0cf636a409782510eca172c38f8453076a0672002c18f009600140c78009052e01c2004c18f001200440d2804b016e0da40c580c7002e3de492e87888013004c01f4003803600340018009095240140058a88801300345068003001207241354003804a29740068b8320760e2c3da900b0006003c3734003804a005464d800317a21784004840b0712009c011800d20760e2c3da900b21d201448078671003e261c566823f235d000e1c480270046009452e800d20760e2c3da900b21d2014480791b500062b32013c009098e009400a8c9b072a0022006c025002a00ac64d8027001a2b34261835f005100360b180250056005464d8001001212b42df835f07161ed43db900b0eae0fa400680af017e2aac24084a70dd232242e58417011100ae1b0838b0f6e07240044029846a0a245e84027804e009452e801500660024486832114a614940114027804e007c00a803305260c644fd4027945a))) (q (ReplayFast.packedGroup 2 0x2aa004c005000602ac003839d157100060028003015600040c68ab8800f000c002818d01550006002800318b6291c05584c3000e317426280090046002c632863100023cbc4868d87109a2ff45b5900f201633248da8ec1093200645de400b800a000c0038c5d148e316c25380ab001631849098bbd080e) (q (ReplayFast.packedGroup 1 0x8c36080ab0956291c00686f309ba31849098bbd098e0f3c62e866f1e9e030c1fb8b0f0bca178c00e902e801b000c002863b0155002e00180050606) (ReplayFast.packedGroup 0 0x1c001800500020024632800b1572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36429 : (runProg 6 (evenMask 217) (s36429,get4 s36429 0) p36429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h31 h36 h44 h63 h64 h72 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z998 28),(R Z4795 u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2050,Z5602,Z2050,Z2050⟩,⟨Z2872,Z6674,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z129 65),(R Z4006 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z5205,Z1193,Z1193⟩,⟨(R u45 Z2297 45),(R (R Z5768 u36 36) u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,Z6951,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z441 65),Z4319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z5338,Z1403,Z1403⟩,⟨(R u113 Z2514 113),Z6050,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u127 127),Z7219,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4525,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),(R (R Z5470 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2672,Z6364,Z2672,Z2672⟩,⟨Z3506,(R Z7545 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),(R Z4819 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z2140 44),Z5639,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4040 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5231,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u45 Z2332 45),Z5839,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3060 44),Z7055,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z505,Z4364,Z505,Z505⟩,⟨(R u28 Z1426 28),(R (R Z5380 u36 36) u100 100),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2531 49),Z6114,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z7310,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4576 u36 36) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5511 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2749,Z6414,Z2749,Z2749⟩,⟨Z3582,Z7601,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R Z4845 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2188 u108 108),(R (R Z5669 u36 36) u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2975,Z6808,Z2975,Z2975⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4227,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1315,Z5265,Z1315,Z1315⟩,⟨(R u45 Z2395 45),Z5956,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7098,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z543 76),Z4408,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1488 93),Z5424,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),Z6180,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3395,Z7366,Z3395,Z3395⟩⟩,⟨⟨Z926,Z4674,Z926,Z926⟩,⟨(R u103 Z1809 103),Z5536,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u102 Z2777 102),Z6546,(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3632,Z7630,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R Z4885 u72 72),Z1161,Z1161⟩,⟨(R Z2236 u108 108),(R (R Z5713 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2994,Z6876,Z2994,Z2994⟩⟩,⟨⟨(R u103 Z344 103),Z4270,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1356 u92 92),Z5303,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2490 49),Z6008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7148,Z3209,Z3209⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4463,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1504 29),Z5448,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2616 113),Z6240,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,(R Z7500 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z970,Z4723,Z970,Z970⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5574,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2823 103),Z6592,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3719,Z7789,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3773,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,(R Z4800 u72 72),Z1005,Z1005⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z5610 u36 36) u100 100),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u88 Z2876 88),Z6682,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z147,(R (R (R Z4012 u36 36) u72 72) u100 100),Z147,Z147⟩,⟨(R u88 Z1231 88),(R (R Z5212 u36 36) u100 100),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2313 109),(R (R Z5772 u36 36) u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,(R Z6958 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z459,Z4341,Z459,Z459⟩,⟨(R Z1408 u92 92),Z5348,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2518 113),Z6078,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,Z7248,Z3317,Z3317⟩⟩,⟨⟨Z776,Z4534,Z776,Z776⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨(R Z2678 u100 100),Z6372,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3527,(R Z7560 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),(R Z4824 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2156,Z5647,Z2156,Z2156⟩,⟨Z2942,Z6755,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z226 65),Z4190,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1266 29),Z5240,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5844,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u28 Z3067 28),Z7062,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z525,Z4374,Z525,Z525⟩,⟨(R u28 (R Z1436 u12 12) 28),Z5401,(R u28 (R Z1436 u12 12) 28),(R u28 (R Z1436 u12 12) 28)⟩,⟨(R u113 Z2551 113),Z6134,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z7315,Z3351,Z3351⟩⟩,⟨⟨Z896,(R (R Z4583 u36 36) u100 100),Z896,Z896⟩,⟨(R (R Z1735 u36 36) u38 38),Z5517,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2762,Z6426,Z2762,Z2762⟩,⟨Z3591,Z7606,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1121 u24 24),(R Z4852 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z2197 44),Z5690,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2982,Z6815,Z2982,Z2982⟩⟩,⟨⟨Z305,Z4240,Z305,Z305⟩,⟨(R u28 Z1323 28),(R (R Z5273 u36 36) u100 100),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5966,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7103,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4422,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1492 93),Z5428,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2588 49),Z6200,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,Z7372,Z3417,Z3417⟩⟩,⟨⟨Z932,Z4682,Z932,Z932⟩,⟨(R u102 Z1961 102),(R (R Z5545 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2782,Z6556,Z2782,Z2782⟩,⟨Z3641,Z7737,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3984 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z4894 u72 72),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R Z2240 u108 108),Z5733,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2998,(R Z6882 u64 64),Z2998,Z2998⟩⟩,⟨⟨Z354,Z4294,Z354,Z354⟩,⟨Z1360,Z5308,Z1360,Z1360⟩,⟨(R u49 Z2496 49),Z6016,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7174,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z688 14),Z4491,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5452,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2639,Z6260,Z2639,Z2639⟩,⟨Z3465,Z7531,Z3465,Z3465⟩⟩,⟨⟨Z981,(R (R (R Z4774 u36 36) u72 72) u100 100),Z981,Z981⟩,⟨(R u103 Z2012 103),Z5579,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2840,Z6610,Z2840,Z2840⟩,⟨Z3730,Z7810,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R Z4808 u72 72),Z1019,Z1019⟩,⟨(R u45 Z2096 45),(R (R Z5614 u36 36) u100 100),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u88 Z2881 88),Z6696,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4029 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1238 88),Z5218,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2318 109),(R (R Z5777 u36 36) u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3048 u127 127),Z7029,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4351,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1412,Z5360,Z1412,Z1412⟩,⟨(R u49 Z2523 49),Z6092,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z7261,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4546,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5495,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2688 49),Z6384,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3536,Z7588,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R Z4833 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2179,Z5658,Z2179,Z2179⟩,⟨Z2958,Z6770,Z2958,Z2958⟩⟩,⟨⟨(R u14 Z249 14),Z4198,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1287 93),Z5251,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5853,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3080,Z7082,Z3080,Z3080⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4382 u36 36) u100 100),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1469 29),Z5410,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2555 113),Z6148,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,Z7323,Z3359,Z3359⟩⟩,⟨⟨Z906,Z4652,Z906,Z906⟩,⟨(R u102 Z1757 102),Z5525,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2769,Z6436,Z2769,Z2769⟩,⟨Z3596,Z7610,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),(R Z4857 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2209,Z5699,Z2209,Z2209⟩,⟨Z2986,(R Z6847 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z317,Z4247,Z317,Z317⟩,⟨Z1342,Z5293,Z1342,Z1342⟩,⟨(R u44 Z2440 44),Z5978,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3195,Z7128,Z3195,Z3195⟩⟩,⟨⟨Z554,Z4444,Z554,Z554⟩,⟨(R u93 Z1496 93),Z5436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2602 113),Z6214,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3427,(R Z7391 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z941,Z4693,Z941,Z941⟩,⟨(R u102 Z1966 102),(R (R Z5549 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2796 63),(R Z6568 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3647,(R Z7762 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3990 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1177 88),(R Z4899 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u44 Z2248 44),Z5738,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3006 63),Z6891,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4299,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1370 28),Z5320,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u113 Z2506 113),Z6024,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3303,Z7206,Z3303,Z3303⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4499,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5459,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2651 u36 36),Z6276,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3493,Z7536,Z3493,Z3493⟩⟩,⟨⟨Z985,(R Z4780 u72 72),Z985,Z985⟩,⟨(R u103 Z2022 103),(R (R Z5588 u36 36) u100 100),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,(R Z6628 u64 64),Z2852,Z2852⟩,⟨Z3739,Z7844,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1027 88),(R Z4813 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z2121 109),Z5634,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2886 88),(R Z6710 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4033 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5225 u36 36) u100 100),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 Z2324 109),(R (R Z5783 u36 36) u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,Z7040,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z489 76),Z4358,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u28 Z1418 28),(R (R Z5376 u36 36) u100 100),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2527 49),(R Z6100 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R Z7286 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4565 u36 36) u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5503,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z6398 u64 64),Z2734,Z2734⟩,⟨Z3566,(R Z7596 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z4838 u72 72),Z1095,Z1095⟩,⟨(R Z2184 u108 108),(R (R Z5665 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,Z6800,Z2965,Z2965⟩⟩,⟨⟨(R u14 Z264 14),Z4210,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1307,(R (R Z5258 u36 36) u100 100),Z1307,Z1307⟩,⟨(R u45 Z2383 45),Z5864,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7089,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z538,Z4402,Z538,Z538⟩,⟨(R u93 Z1484 93),Z5418,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2574,(R Z6168 u64 64),Z2574,Z2574⟩,⟨Z3382,Z7354,Z3382,Z3382⟩⟩,⟨⟨Z921,Z4662,Z921,Z921⟩,⟨(R (R Z1787 u36 36) u39 39),Z5529,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2773,(R Z6446 u64 64),Z2773,Z2773⟩,⟨Z3617,(R Z7626 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z1140,(R (R (R Z4864 u36 36) u72 72) u100 100),Z1140,Z1140⟩,⟨Z2231,Z5705,Z2231,Z2231⟩,⟨Z2990,Z6853,Z2990,Z2990⟩⟩,⟨⟨Z340,Z4258,Z340,Z340⟩,⟨Z1352,Z5298,Z1352,Z1352⟩,⟨(R u80 Z2476 80),Z5994,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3205,Z7141,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4450,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨Z959,Z4710,Z959,Z959⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5569,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u103 Z2816 103),Z6580,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3668,Z7774,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3998 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1182 88),(R (R Z5198 u36 36) u100 100),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5744,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u63 Z3017 63),Z6918,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4313,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5330 u36 36) u100 100),Z1380,Z1380⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3307,Z7213,Z3307,Z3307⟩⟩,⟨⟨Z742,Z4507,Z742,Z742⟩,⟨(R u93 Z1535 93),(R (R Z5466 u36 36) u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2659,(R Z6292 u64 64),Z2659,Z2659⟩,⟨Z3500,Z7541,Z3500,Z3500⟩⟩,⟨⟨(R u28 Z991 28),(R Z4787 u72 72),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5595,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2867,Z6660,Z2867,Z2867⟩,⟨Z3759,(R Z7851 u64 64),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R Z4796 u72 72),Z999,Z999⟩,⟨(R (R (R Z2053 u36 36) u38 38) u39 39),Z5603,(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z2053 u36 36) u38 38) u39 39)⟩,⟨(R u88 Z2873 88),Z6676,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z4009 u36 36) u72 72) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,Z5206,Z1200,Z1200⟩,⟨(R u45 Z2298 45),(R (R Z5769 u36 36) u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3033,Z6953,Z3033,Z3033⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5340,Z1404,Z1404⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3313 u127 127),Z7224,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u80 Z757 80),Z4526,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),(R (R Z5471 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2675 u100 100),Z6366,(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3521,Z7555,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R Z4821 u72 72),Z1042,Z1042⟩,⟨(R u44 Z2150 44),Z5643,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2927 113),(R Z6747 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4042 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5232,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5840,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u28 Z3061 28),Z7058,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z510 u78 78),Z4370,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1428 28),Z5398,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2532 49),Z6118,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,Z7311,Z3337,Z3337⟩⟩,⟨⟨Z883,(R (R Z4578 u36 36) u100 100),Z883,Z883⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨Z2752,Z6416,Z2752,Z2752⟩,⟨Z3585,Z7602,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R Z4846 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2189,(R (R Z5670 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2976,Z6809,Z2976,Z2976⟩⟩,⟨⟨Z300,Z4230,Z300,Z300⟩,⟨Z1317,(R (R Z5270 u36 36) u100 100),Z1317,Z1317⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5958,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7099,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),Z4412,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1489 93),Z5425,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3405,Z7368,Z3405,Z3405⟩⟩,⟨⟨Z927,Z4676,Z927,Z927⟩,⟨(R u103 Z1810 103),Z5537,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2778,Z6548,Z2778,Z2778⟩,⟨Z3633,(R Z7631 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,(R Z4886 u72 72),Z1164,Z1164⟩,⟨(R Z2237 u108 108),(R (R Z5714 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2995,(R Z6877 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4274 u36 36) u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1357 u92 92),Z5304,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2492 49),Z6010,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u63 Z3228 63),(R Z7162 u64 64),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4470,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),Z6242,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,Z7522,Z3462,Z3462⟩⟩,⟨⟨Z971,(R Z4769 u72 72),Z971,Z971⟩,⟨(R u103 Z2008 103),Z5575,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2829 103),Z6596,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3725,(R Z7790 u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3774,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z1009 28),(R Z4802 u72 72),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u103 Z2064 103),(R (R Z5611 u36 36) u100 100),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2877,Z6684,Z2877,Z2877⟩⟩,⟨⟨Z153,(R Z4021 u72 72),Z153,Z153⟩,⟨(R u88 Z1232 88),Z5215,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 Z2314 109),(R (R Z5774 u36 36) u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,Z6969,Z3045,Z3045⟩⟩,⟨⟨(R u14 Z465 14),Z4345,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1409 u92 92),(R (R Z5353 u36 36) u100 100),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2519 113),Z6080,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,Z7255,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4535,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5491,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R Z2679 u100 100),Z6378,(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3528,Z7561,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R Z4827 u72 72),Z1065,Z1065⟩,⟨Z2161,Z5648,Z2161,Z2161⟩,⟨Z2946,Z6761,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),Z4192,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2356 109),Z5845,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 (R u28 Z3068 28) 44),Z7063,(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨Z529,Z4375,Z529,Z529⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5403,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u113 Z2552 113),Z6136,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,Z7316,Z3352,Z3352⟩⟩,⟨⟨Z901,(R (R Z4584 u36 36) u100 100),Z901,Z901⟩,⟨(R Z1736 u36 36),Z5518,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2763 102),Z6428,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3593,Z7607,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1122 88),(R Z4854 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z2198 44),Z5691,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2983,Z6816,Z2983,Z2983⟩⟩,⟨⟨Z306,Z4242,Z306,Z306⟩,⟨Z1327,(R (R Z5274 u36 36) u100 100),Z1327,Z1327⟩,⟨(R u109 Z2421 109),Z5968,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7104,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4426,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),Z5429,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2589 49),Z6204,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3418,Z7373,Z3418,Z3418⟩⟩,⟨⟨Z933,Z4683,Z933,Z933⟩,⟨(R u102 Z1962 102),(R (R Z5546 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2787,Z6560,Z2787,Z2787⟩,⟨Z3642,Z7739,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3986 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z4895 u72 72),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2241,Z5734,Z2241,Z2241⟩,⟨Z2999,Z6884,Z2999,Z2999⟩⟩,⟨⟨Z357,Z4296,Z357,Z357⟩,⟨(R u28 Z1362 28),Z5310,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u49 Z2497 49),Z6018,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),Z7180,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u14 Z689 14),Z4494,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 Z1509 29),(R (R Z5454 u36 36) u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2646,Z6270,Z2646,Z2646⟩,⟨Z3467,Z7533,Z3467,Z3467⟩⟩,⟨⟨Z982,(R Z4777 u72 72),Z982,Z982⟩,⟨(R u103 Z2013 103),Z5581,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2841,Z6612,Z2841,Z2841⟩,⟨Z3732,Z7835,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1021 88),(R Z4809 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z2110 109),(R (R Z5615 u36 36) u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2882 88),(R Z6700 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z4030 u72 72),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1240 88),Z5219,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2320 109),(R (R Z5779 u36 36) u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,(R Z7030 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z478 14),Z4352,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u28 Z1414 28),(R (R Z5363 u36 36) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z7262,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4562 u36 36) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3538,Z7589,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R Z4834 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2180,Z5659,Z2180,Z2180⟩,⟨Z2959,Z6793,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z255 14),Z4202,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2361 109),Z5854,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3083,Z7085,Z3083,Z3083⟩⟩,⟨⟨(R Z534 u12 12),Z4396,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1470 29),Z5412,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2556 113),Z6150,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,Z7324,Z3372,Z3372⟩⟩,⟨⟨Z907,Z4654,Z907,Z907⟩,⟨(R Z1762 u100 100),Z5526,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2770 102),Z6440,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3613,(R Z7611 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z4861 u36 36) u72 72) u100 100),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2215,Z5700,Z2215,Z2215⟩,⟨Z2987,Z6848,Z2987,Z2987⟩⟩,⟨⟨(R Z322 u39 39),Z4248,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1343,Z5294,Z1343,Z1343⟩,⟨(R u44 Z2446 44),Z5980,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3199,Z7137,Z3199,Z3199⟩⟩,⟨⟨Z555,Z4446,Z555,Z555⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2603 113),Z6216,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3430,Z7491,Z3430,Z3430⟩⟩,⟨⟨Z955,Z4700,Z955,Z955⟩,⟨(R u102 Z1967 102),Z5566,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2802 63),Z6570,(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨Z3649,Z7763,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1179 88),(R Z4901 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u44 Z2254 44),Z5739,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3011 63),Z6895,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4300,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1374,Z5322,Z1374,Z1374⟩,⟨(R u113 Z2507 113),(R Z6026 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3304,Z7207,Z3304,Z3304⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4500,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5460,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2652 u36 36),Z6280,(R Z2652 u36 36),(R Z2652 u36 36)⟩,⟨Z3495,Z7537,Z3495,Z3495⟩⟩,⟨⟨Z986,(R Z4781 u72 72),Z986,Z986⟩,⟨(R u103 Z2023 103),Z5591,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6654,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3741,Z7846,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1028 88),(R Z4814 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z2122 109),Z5635,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2887,(R Z6712 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u76 Z181 76),(R Z4034 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1249 88),Z5228,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z5784 u36 36) u100 100),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3054,Z7044,Z3054,Z3054⟩⟩,⟨⟨(R u76 Z499 76),Z4360,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u28 Z1420 28),(R (R Z5377 u36 36) u100 100),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u49 Z2528 49),Z6102,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,Z7290,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4568 u36 36) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5504,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2736,(R Z6400 u64 64),Z2736,Z2736⟩,⟨Z3574,Z7597,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3850,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R (R Z4839 u36 36) u72 72) u100 100),Z1101,Z1101⟩,⟨(R Z2185 u108 108),(R (R Z5666 u36 36) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2967,Z6803,Z2967,Z2967⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4214 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u28 Z1309 28),Z5261,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5866,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7092,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z539 76),Z4403,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2575,Z6170,Z2575,Z2575⟩,⟨Z3385,Z7362,Z3385,Z3385⟩⟩,⟨⟨Z922,Z4663,Z922,Z922⟩,⟨(R (R Z1788 u36 36) u39 39),Z5530,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u102 Z2774 102),(R Z6448 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1146,(R (R (R Z4865 u36 36) u72 72) u100 100),Z1146,Z1146⟩,⟨Z2232,(R (R Z5710 u36 36) u100 100),Z2232,Z2232⟩,⟨Z2991,Z6854,Z2991,Z2991⟩⟩,⟨⟨(R u103 Z341 103),Z4260,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5299,Z1353,Z1353⟩,⟨(R u80 Z2477 80),Z5996,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3206,Z7142,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z593 76),Z4451,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1501 29),Z5443,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2613 113),(R Z6230 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3455,Z7497,Z3455,Z3455⟩⟩,⟨⟨Z960,Z4712,Z960,Z960⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5570,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2817,Z6582,Z2817,Z2817⟩,⟨Z3670,Z7783,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3999 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1183 88),Z5201,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z5745,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u63 Z3018 63),Z6946,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z429 u13 13),Z4314,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1386 u31 31),Z5333,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3308,(R Z7214 u64 64),Z3308,Z3308⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z4514 u36 36) u100 100),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R Z1552 u78 78),(R (R Z5467 u36 36) u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2663,Z6350,Z2663,Z2663⟩,⟨Z3501,Z7542,Z3501,Z3501⟩⟩,⟨⟨Z992,(R (R (R Z4789 u36 36) u72 72) u100 100),Z992,Z992⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5596,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2868,Z6664,Z2868,Z2868⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z1003 28),(R Z4797 u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5604,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2874,Z6678,Z2874,Z2874⟩⟩,⟨⟨Z139,(R (R (R Z4010 u36 36) u72 72) u100 100),Z139,Z139⟩,⟨(R u88 Z1228 88),Z5208,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z2302 45),(R (R Z5770 u36 36) u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3034,Z6955,Z3034,Z3034⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5342 u36 36) u100 100),Z1406,Z1406⟩,⟨(R u113 Z2516 113),Z6068,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u127 127),Z7225,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4530,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z5488,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2676,Z6368,Z2676,Z2676⟩,⟨Z3524,(R Z7556 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4822 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2151 44),Z5644,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2928 113),Z6751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4043 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,Z5233,Z1254,Z1254⟩,⟨(R u45 Z2335 45),Z5841,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 (R u28 Z3062 28) 44),Z7059,(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨Z512,Z4371,Z512,Z512⟩,⟨(R u28 Z1431 28),Z5399,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2549 113),Z6120,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,Z7312,Z3339,Z3339⟩⟩,⟨⟨Z894,(R (R Z4580 u36 36) u100 100),Z894,Z894⟩,⟨(R (R Z1733 u36 36) u38 38),Z5515,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2755 u38 38),Z6418,(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨Z3586,Z7603,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),(R Z4847 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z2191 44),Z5688,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2978,Z6812,Z2978,Z2978⟩⟩,⟨⟨Z302,Z4235,Z302,Z302⟩,⟨(R u28 Z1321 28),(R (R Z5271 u36 36) u100 100),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2409 109),Z5960,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7101,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z4414,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1490 93),Z5426,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2586 49),Z6184,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3412,(R Z7369 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z930,Z4677,Z930,Z930⟩,⟨(R Z1815 u100 100),Z5539,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2779 102),Z6550,(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3637,(R Z7632 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R Z4887 u72 72),Z1167,Z1167⟩,⟨(R Z2238 u108 108),(R (R Z5715 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2996,Z6879,Z2996,Z2996⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4276 u36 36) u100 100),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨(R u49 Z2493 49),Z6012,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7165,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4474 u36 36) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5450,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2626,Z6244,Z2626,Z2626⟩,⟨Z3463,Z7523,Z3463,Z3463⟩⟩,⟨⟨Z979,(R Z4770 u72 72),Z979,Z979⟩,⟨(R u103 Z2009 103),Z5577,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),(R Z6600 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3726,Z7792,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1016 88),(R (R (R Z4803 u36 36) u72 72) u100 100),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2083,(R (R Z5612 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2878,(R Z6688 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z162 u12 12),(R Z4022 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1234 88),Z5216,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2316 109),(R (R Z5775 u36 36) u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3046 u127 127),(R Z6970 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4349,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1410 u92 92),Z5358,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2521 113),Z6082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4536,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5492,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2680 u100 100),Z6380,(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3531,Z7564,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4828 u36 36) u72 72) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2170,(R (R Z5653 u36 36) u100 100),Z2170,Z2170⟩,⟨Z2952,Z6762,Z2952,Z2952⟩⟩,⟨⟨(R Z244 u101 101),Z4194,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1281 93),Z5243,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5847,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u44 (R u28 Z3072 28) 44),Z7064,(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨Z530,Z4378,Z530,Z530⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5408,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u113 Z2553 113),Z6138,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3355,Z7317,Z3355,Z3355⟩⟩,⟨⟨Z904,Z4649,Z904,Z904⟩,⟨(R u102 Z1755 102),Z5519,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2764,Z6430,Z2764,Z2764⟩,⟨Z3594,Z7608,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1124 88),(R Z4855 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z2199 44),Z5694,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2984,(R Z6817 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z308,Z4243,Z308,Z308⟩,⟨Z1332,(R (R Z5275 u36 36) u100 100),Z1332,Z1332⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5974,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7105,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4430 u36 36) u100 100),Z550,Z550⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2590 49),Z6210,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3422,Z7374,Z3422,Z3422⟩⟩,⟨⟨Z934,Z4686,Z934,Z934⟩,⟨(R u102 Z1963 102),(R (R Z5547 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2789 63),Z6564,(R u63 Z2789 63),(R u63 Z2789 63)⟩,⟨Z3644,(R Z7758 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3988 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z4896 u72 72),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u44 Z2243 44),Z5735,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3000 63),Z6887,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z360,Z4297,Z360,Z360⟩,⟨(R u28 Z1368 28),Z5315,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u49 Z2498 49),Z6020,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3301,Z7202,Z3301,Z3301⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4496,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5457,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2649 u36 36),Z6272,(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3488,Z7534,Z3488,Z3488⟩⟩,⟨⟨Z983,(R Z4778 u72 72),Z983,Z983⟩,⟨(R u103 Z2020 103),Z5582,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2843,Z6620,Z2843,Z2843⟩,⟨Z3733,(R Z7839 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1022 88),(R Z4810 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z2115 109),Z5632,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2884 88),Z6704,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R Z4031 u72 72),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1242 88),Z5220,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2321 109),(R (R Z5780 u36 36) u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u127 127),Z7037,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4354,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u28 Z1415 28),Z5368,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,Z7263,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4563 u36 36) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),Z6392,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3540,Z7593,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R Z4835 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2182,Z5660,Z2182,Z2182⟩,⟨Z2962,Z6797,Z2962,Z2962⟩⟩,⟨⟨(R u14 Z258 14),Z4203,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1293 93),Z5254,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5855,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3089,Z7086,Z3089,Z3089⟩⟩,⟨⟨(R Z536 u12 12),Z4397,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),Z5413,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),Z6164,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R Z7331 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z908,Z4657,Z908,Z908⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨Z2771,Z6442,Z2771,Z2771⟩,⟨Z3614,(R Z7622 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z4862 u36 36) u72 72) u100 100),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2229,Z5702,Z2229,Z2229⟩,⟨Z2988,Z6851,Z2988,Z2988⟩⟩,⟨⟨(R Z323 u39 39),Z4254,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,Z5295,Z1350,Z1350⟩,⟨(R (R Z2459 u16 16) u64 64),Z5990,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3200,Z7139,Z3200,Z3200⟩⟩,⟨⟨Z557,Z4447,Z557,Z557⟩,⟨(R u93 Z1498 93),Z5439,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2604 113),Z6220,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3451,Z7492,Z3451,Z3451⟩⟩,⟨⟨Z957,Z4702,Z957,Z957⟩,⟨(R u102 Z1968 102),Z5567,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2805 63),Z6572,(R u63 Z2805 63),(R u63 Z2805 63)⟩,⟨Z3651,Z7770,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1180 88),Z5193,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5740,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3012 63),Z6903,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4302,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1375,Z5324,Z1375,Z1375⟩,⟨(R u113 Z2508 113),(R Z6028 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3305,Z7209,Z3305,Z3305⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4502,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),Z5461,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2653 u36 36),Z6284,(R Z2653 u36 36),(R Z2653 u36 36)⟩,⟨Z3496,(R Z7538 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z988,(R Z4782 u72 72),Z988,Z988⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5593,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6656,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3756,(R Z7847 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R Z4815 u72 72),Z1031,Z1031⟩,⟨Z2133,Z5636,Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R Z6730 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4036 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5229,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z2329,(R (R Z5786 u36 36) u100 100),Z2329,Z2329⟩,⟨(R u44 Z3055 44),Z7045,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z500 76),Z4362,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u28 Z1422 28),(R (R Z5378 u36 36) u100 100),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u49 Z2529 49),Z6106,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z7291 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4571 u36 36) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5506,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2743,Z6410,Z2743,Z2743⟩,⟨Z3575,Z7599,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3852,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z4842 u72 72),Z1112,Z1112⟩,⟨(R Z2186 u108 108),(R (R Z5667 u36 36) u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2970,Z6804,Z2970,Z2970⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4215 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u28 Z1310 28),Z5262,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u45 Z2386 45),Z5869,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7093,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z541 76),Z4404,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2576 49),Z6172,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,Z7364,Z3392,Z3392⟩⟩,⟨⟨Z923,Z4666,Z923,Z923⟩,⟨(R Z1789 u36 36),(R (R Z5532 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2775,Z6536,Z2775,Z2775⟩,⟨Z3619,Z7628,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R (R Z4866 u36 36) u72 72) u100 100),Z1148,Z1148⟩,⟨Z2233,(R (R Z5711 u36 36) u100 100),Z2233,Z2233⟩,⟨Z2992,Z6861,Z2992,Z2992⟩⟩,⟨⟨(R u103 Z342 103),Z4262,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),Z5300,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u80 Z2481 80),Z5998,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3207,Z7143,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4458,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5444 u36 36) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2614 113),(R Z6232 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3456,Z7498,Z3456,Z3456⟩⟩,⟨⟨Z962,Z4714,Z962,Z962⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5572,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2819 103),Z6584,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3691,Z7785,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1184 88),Z5203,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z5747,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3023,Z6949,Z3023,Z3023⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5335,Z1400,Z1400⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3309,Z7217,Z3309,Z3309⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z4515 u36 36) u100 100),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1580 93),(R (R Z5468 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,⟨Z3503,Z7543,Z3503,Z3503⟩⟩,⟨⟨Z993,(R Z4792 u72 72),Z993,Z993⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5598 u36 36) u100 100),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u88 Z2870 88),Z6668,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z1004 28),(R Z4799 u72 72),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5606,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u88 Z2875 88),Z6680,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z141,(R (R (R Z4011 u36 36) u72 72) u100 100),Z141,Z141⟩,⟨(R u88 Z1229 88),Z5209,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5771 u36 36) u100 100),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3035,Z6957,Z3035,Z3035⟩⟩,⟨⟨Z455,(R (R Z4330 u36 36) u100 100),Z455,Z455⟩,⟨(R Z1407 u92 92),Z5347,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2517 113),Z6070,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u127 127),(R Z7226 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z760 80),Z4533,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1593 93),Z5489,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2677 u100 100),Z6370,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3525,Z7559,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1050 29),(R Z4823 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z2152 44),Z5645,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2933 113),Z6754,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z5237 u36 36) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5843,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u44 Z3066 44),Z7060,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z524,Z4372,Z524,Z524⟩,⟨(R u28 (R Z1434 u12 12) 28),Z5400,(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,⟨(R u113 Z2550 113),Z6130,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,Z7314,Z3341,Z3341⟩⟩,⟨⟨Z895,(R (R Z4582 u36 36) u100 100),Z895,Z895⟩,⟨(R (R Z1734 u36 36) u38 38),Z5516,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2757 u38 38),Z6420,(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3589,(R Z7604 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4849 u36 36) u72 72) u100 100),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2192 44),Z5689,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2979,Z6814,Z2979,Z2979⟩⟩,⟨⟨Z303,Z4238,Z303,Z303⟩,⟨(R u28 Z1322 28),(R (R Z5272 u36 36) u100 100),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5962,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3158,Z7102,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z546 76),Z4416,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),Z5427,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2587 49),Z6196,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3413,Z7371,Z3413,Z3413⟩⟩,⟨⟨Z931,Z4680,Z931,Z931⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5544 u36 36) u100 100),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2780 102),Z6552,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3639,Z7735,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3982 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z4891 u72 72),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R Z2239 u108 108),Z5732,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2997,Z6881,Z2997,Z2997⟩⟩,⟨⟨(R Z347 u72 72),Z4292,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1359 u92 92),Z5307,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2494 49),Z6014,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7172 u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4490,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5451,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2628,Z6256,Z2628,Z2628⟩,⟨Z3464,(R Z7530 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z980,(R Z4772 u72 72),Z980,Z980⟩,⟨(R u103 Z2010 103),Z5578,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2835 u127 127),Z6608,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3729,Z7806,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,(R Z4806 u72 72),Z1018,Z1018⟩,⟨(R u45 Z2084 45),(R (R Z5613 u36 36) u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2879 88),Z6692,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z4024 u72 72),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1236 88),Z5217,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2317 109),(R (R Z5776 u36 36) u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u127 127),(R Z7026 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4350,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1411 u92 92),Z5359,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2522,Z6084,Z2522,Z2522⟩,⟨Z3320,Z7259,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4538,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5494,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2682 49),Z6382,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3533,(R Z7565 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3842,Z35,Z35⟩,⟨(R u93 Z1076 93),(R Z4831 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨Z2953,Z6766,Z2953,Z2953⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z5248 u36 36) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2358 109),Z5848,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3079,Z7065,Z3079,Z3079⟩⟩,⟨⟨Z531,(R (R Z4381 u36 36) u100 100),Z531,Z531⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5409,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u113 Z2554 113),Z6146,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,Z7318,Z3357,Z3357⟩⟩,⟨⟨Z905,Z4651,Z905,Z905⟩,⟨(R u102 Z1756 102),(R (R Z5522 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2768 102),Z6432,(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3595,Z7609,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),(R Z4856 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2205,Z5698,Z2205,Z2205⟩,⟨Z2985,Z6839,Z2985,Z2985⟩⟩,⟨⟨Z314,Z4246,Z314,Z314⟩,⟨Z1341,Z5292,Z1341,Z1341⟩,⟨Z2435,Z5976,Z2435,Z2435⟩,⟨(R Z3183 u61 61),(R Z7106 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z551,Z4442,Z551,Z551⟩,⟨(R u93 Z1495 93),(R (R Z5433 u36 36) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2591 49),Z6212,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3425,Z7390,Z3425,Z3425⟩⟩,⟨⟨Z936,Z4687,Z936,Z936⟩,⟨(R u102 Z1964 102),(R (R Z5548 u36 36) u100 100),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2792 63),(R Z6566 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩,⟨Z3645,Z7761,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3989 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1175 88),(R Z4898 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z2245 44),Z5736,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3005 63),Z6888,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z366,Z4298,Z366,Z366⟩,⟨(R u28 Z1369 28),(R (R Z5317 u36 36) u100 100),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2505 49),Z6022,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3302,Z7205,Z3302,Z3302⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4498,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5458,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2650,Z6274,Z2650,Z2650⟩,⟨Z3489,Z7535,Z3489,Z3489⟩⟩,⟨⟨Z984,(R Z4779 u72 72),Z984,Z984⟩,⟨(R u103 Z2021 103),Z5587,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,(R Z6626 u64 64),Z2846,Z2846⟩,⟨Z3735,(R Z7842 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z4811 u72 72),Z1025,Z1025⟩,⟨(R u109 Z2116 109),Z5633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2885 88),(R Z6708 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R Z4032 u72 72),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1245 88),Z5223,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2323 109),(R (R Z5781 u36 36) u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3051 u127 127),Z7039,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4356,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u28 Z1417 28),(R (R Z5375 u36 36) u100 100),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u49 Z2526 49),(R Z6098 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,Z7285,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4564 u36 36) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2731 u101 101),Z6396,(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3542,Z7594,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R Z4836 u72 72),Z1091,Z1091⟩,⟨(R Z2183 u108 108),Z5661,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2964,Z6798,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z261 14),Z4206,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1304,Z5255,Z1304,Z1304⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨(R Z3100 u92 92),Z7087,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z537 u12 12),Z4401,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5415,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u113 Z2558 113),(R Z6166 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩,⟨⟨Z920,Z4660,Z920,Z920⟩,⟨(R (R Z1786 u36 36) u39 39),Z5528,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u102 Z2772 102),Z6444,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3615,Z7625,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z4863 u36 36) u72 72) u100 100),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2230,Z5703,Z2230,Z2230⟩,⟨Z2989,Z6852,Z2989,Z2989⟩⟩,⟨⟨(R Z326 u39 39),Z4256,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1351,Z5296,Z1351,Z1351⟩,⟨(R u80 Z2470 80),Z5992,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3202,Z7140,Z3202,Z3202⟩⟩,⟨⟨Z564,Z4449,Z564,Z564⟩,⟨(R u93 Z1499 93),Z5440,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2605 113),Z6224,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3452,Z7493,Z3452,Z3452⟩⟩,⟨⟨Z958,Z4704,Z958,Z958⟩,⟨(R u102 Z1969 102),Z5568,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2810 u39 39),Z6578,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3661,Z7772,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3997 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1181 88),Z5194,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z5743,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u63 Z3016 63),Z6911,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z406,Z4306,Z406,Z406⟩,⟨Z1376,Z5328,Z1376,Z1376⟩,⟨(R u113 Z2509 113),Z6030,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,Z7212,Z3306,Z3306⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5462,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2654 u36 36),Z6288,(R Z2654 u36 36),(R Z2654 u36 36)⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩,⟨⟨Z989,(R Z4785 u72 72),Z989,Z989⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5594,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6658,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3758,(R Z7848 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z4816 u36 36) u72 72) u100 100),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R u49 Z2908 49),Z6735,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z194,(R Z4038 u72 72),Z194,Z194⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5230,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u45 Z2330 45),Z5838,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u28 Z3056 28),Z7054,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u76 Z501 76),Z4363,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u28 Z1424 28),(R (R Z5379 u36 36) u100 100),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2530 49),Z6108,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,Z7307,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4572 u36 36) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2745,Z6412,Z2745,Z2745⟩,⟨Z3581,Z7600,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z4844 u72 72),Z1114,Z1114⟩,⟨Z2187,(R (R Z5668 u36 36) u100 100),Z2187,Z2187⟩,⟨Z2973,(R Z6805 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4216 u36 36) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u28 Z1311 28),Z5263,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5954,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7097,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z542 76),Z4406,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1487 93),(R (R Z5421 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2577 49),Z6178,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3393,Z7365,Z3393,Z3393⟩⟩,⟨⟨Z924,Z4673,Z924,Z924⟩,⟨(R u103 Z1808 103),Z5535,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u102 Z2776 102),Z6540,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3620,(R Z7629 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R Z4884 u72 72),Z1160,Z1160⟩,⟨Z2235,(R (R Z5712 u36 36) u100 100),Z2235,Z2235⟩,⟨Z2993,(R Z6873 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z343,Z4266,Z343,Z343⟩,⟨(R Z1355 u92 92),Z5301,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2482 u108 108),Z6006,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3208,Z7146,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4462,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5447,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2615 113),Z6238,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3458,Z7499,Z3458,Z3458⟩⟩,⟨⟨Z967,Z4722,Z967,Z967⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5573,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2820,Z6588,Z2820,Z2820⟩,⟨Z3710,(R Z7786 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4002 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5204,Z1186,Z1186⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z5748,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3028,Z6950,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5337,Z1401,Z1401⟩,⟨(R u113 Z2513 113),Z6048,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3311 u127 127),Z7218,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z4516 u36 36) u100 100),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1581 93),(R (R Z5469 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2669,Z6362,Z2669,Z2669⟩,⟨Z3505,Z7544,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z997 28),(R Z4794 u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2030,Z5601,Z2030,Z2030⟩,⟨Z2871,(R Z6672 u64 64),Z2871,Z2871⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36429 ok36429)
