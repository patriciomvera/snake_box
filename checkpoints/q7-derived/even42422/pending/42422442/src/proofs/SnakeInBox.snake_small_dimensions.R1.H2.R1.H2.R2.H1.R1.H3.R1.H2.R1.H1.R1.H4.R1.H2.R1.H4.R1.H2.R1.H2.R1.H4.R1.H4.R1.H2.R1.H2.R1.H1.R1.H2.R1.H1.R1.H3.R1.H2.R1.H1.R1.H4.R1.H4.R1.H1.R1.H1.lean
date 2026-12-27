import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s38259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 9003074058645175894072) (lf 57349)) (node (lf 10551960982613777367054) (lf 6346391609265000529936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733))) (node (node (lf 13356032135) (lf 954870333050617872) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 6420178589958019465240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464460) (lf 954875276826361932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040935654) (lf 9002839847275296391180) (lf 16040935654) (lf 16040935654))) (node (node (lf 87420906365063) (lf 107214061027368) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 783713199668396062) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 828747553117241358) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693418338862694456) (lf 135249997512726) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954862087250813060) (lf 918839882200670272) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1414164371881738282) (lf 963865983540641832) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056395) (lf 1062939682415673380) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 16509747280) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1107994367903793222) (lf 1204363)) (node (lf 1351717) (lf 954842291477217296) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 82472499068936) (lf 7986798631) (lf 7986798631))) (node (node (lf 684626317392527492) (lf 774702703288090648) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062944631225090188) (lf 963853888912687128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 698134917183275016) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657385143260479568) (lf 130851414065166) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44531361898505) (lf 138551552344104) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 8264916051025648255006) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 85222083919892) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 108862657576996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429659287) (lf 112163272900684) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150015983770) (lf 112155421147176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 134156391448686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 140753461166160) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 783705505234534416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637979273) (lf 8265006135112823734324) (lf 15637979273) (lf 15637979273)) (node (lf 16040960235) (lf 1153011673687425032) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 1008889885857701912) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176664260774) (lf 7822203197156533583896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576213) (lf 108861583835156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 9297969747952281223198) (lf 12819308695) (lf 12819308695)) (node (lf 5973401625) (lf 1044920335768289302) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 117660831105102) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 7527055302971760164908) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1044942876092203076) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 878288798419763216) (lf 4764803079) (lf 4764803079)) (node (lf 3825541157) (lf 8265006115321614434320) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162629) (lf 9298167918430513791028) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 8781695088973470040072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401546) (lf 918821190502998046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362444817) (lf 9298023787849274884120) (lf 4362444817) (lf 4362444817)) (node (lf 12544308436063486509076) (lf 85221547048972) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 1044916484390387732) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704425477) (lf 1135002774548742190) (lf 5704425477) (lf 5704425477)) (node (lf 35737953542169) (lf 7896161313535881281566) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905638552) (lf 15838961772) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260681) (lf 134153572876356) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850667668) (lf 1135024766928781398) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047702584) (lf 7896071249239915102252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 130852286480464) (lf 1892547) (lf 1892547)) (node (lf 3539277) (lf 9002893914660080746552) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 7969885260326791331908) (lf 548875)) (node (lf 999903581552459926) (lf 7526983229984559317008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868503918561476612) (lf 810743595673223214) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443613413) (lf 1108016360619688046) (lf 16443613413) (lf 16443613413))) (node (node (lf 9739988966106397196292) (lf 1008885487810928656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 711652309242986520) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806791) (lf 8265105227498765598796) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040902830) (lf 1062926485121794060) (lf 16040902830) (lf 16040902830))) (node (node (lf 96217938911367) (lf 105564055535656) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 86866653413406) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 1044920335231418382) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056435) (lf 7969876227838769135638) (lf 2056435) (lf 2056435))) (node (node (lf 47830836387863) (lf 954868685058244672) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 918833285130780712) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 140754334023716) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 130856380121176) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3277173) (lf 9003083073541012045894) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 6420241635954756255760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 963865983540903982) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 101164197019656) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 864774695634100248) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 6641602569237720039448) (lf 3154436111) (lf 3154436111)) (node (lf 6510223439) (lf 738675560167014408) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 1153012773601722382) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957261) (lf 810742494416699427) (lf 5435957261) (lf 5435957261)) (node (lf 134702859460757) (lf 7527055295275178770462) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 1130533258775068692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 129753378816036) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10671546503) (lf 963882483530252364) (lf 10671546503) (lf 10671546503)) (node (lf 532541) (lf 1135019264605519912) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 882806692436803640) (lf 15101321431) (lf 15101321431)) (node (lf 3195187) (lf 17181868148) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 9003074076237361938520) (lf 13221568645)) (node (lf 15503581351) (lf 9297942718657935556624) (lf 15503581351) (lf 15503581351)) (node (lf 127556637982856) (lf 7896125296833490157620) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 9002758780282980319240) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167751181) (lf 1135014318682636312) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 7084360455804573614104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 698136016963354636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 129752305074196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 878300895061114926) (lf 14161207443) (lf 14161207443)) (node (lf 16577405079) (lf 7896071241543333707806) (lf 16577405079) (lf 16577405079)) (node (lf 6510288921) (lf 16845668388) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 118759604551736) (lf 3285391) (lf 3285391))) (node (node (lf 10330573028832560988180) (lf 138546787237955) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668568) (lf 108862053679174) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260741) (lf 1153055656032239652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 774708755769425936) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999397) (lf 9298077826646756917264) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124497688531386436) (lf 8265060184905422045248) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1135037413930598604) (lf 666609716033650700) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 25840603766799) (lf 954852741804097566) (lf 25840603766799) (lf 25840603766799)) (node (lf 532521) (lf 9298077831044803428376) (lf 532521) (lf 532521)) (node (lf 134704738771141) (lf 1062934733606715404) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 9002983966861419020308) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 9298167906335885885470) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 16846340214) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 118760544075846) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 684626310882066448) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 7822338316140471222316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 135250333057104) (lf 1925283) (lf 1925283)) (node (lf 3178833) (lf 1044936275599687736) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 140750642348100) (lf 1138821)) (node (lf 303139) (lf 8264852992934283558928) (lf 303139) (lf 303139)) (node (lf 14295867589) (lf 9297969756748374245422) (lf 14295867589) (lf 14295867589)) (node (lf 16443547813) (lf 140754334695542) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740061028098951421956) (lf 1134986279256612880) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130303739125925) (lf 9297870665461944008728) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 1135023662652096590) (lf 43435743043599) (lf 43435743043599)) (node (lf 909421) (lf 8707836057283482812428) (lf 909421) (lf 909421))) (node (node (lf 783713206245908618) (lf 116561319460904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593222676) (lf 1134993975837786142) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 698140415546802196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208915598835772) (lf 972859988790345750) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10256777031044749778950) (lf 1008911876090257472) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1564827) (lf 1008905279020367912) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 891803996086911014) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 129757942218856) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1098997064119550032) (lf 1409359877)) (node (lf 810742502000967812) (lf 774698305979777040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 9298113871936450363438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 918841536568459288) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 7822194189957278826520) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 828747552714588168) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 1153040261392826382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 864785690951942188) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1130538756333289492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042656) (lf 17181212708) (lf 17249042656) (lf 17249042656))) (node (node (lf 7895918115861830975622) (lf 1135019267223158860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 138546787237928) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1044936279022436408) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 8560036937906308562980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 8781713156148537688168) (lf 11074183301)) (node (lf 22542605918217) (lf 7822230214356251344912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 963869282075787316) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 8707691939896383438856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835723) (lf 774708756708950046) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154452497) (lf 7896017195049270280216) (lf 3154452497) (lf 3154452497)) (node (lf 64327403610181) (lf 10403020812) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513849524) (lf 17181081620) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677893651) (lf 918829992434565166) (lf 1677893651) (lf 1677893651)) (node (lf 855785096216887446) (lf 7822338308443889827870) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441764505) (lf 16845930564) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 134152767569976) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 1008922871206674499) (lf 119307280507029) (lf 119307280507029)) (node (lf 516127) (lf 810742496161595436) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 1071965573368102982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 972868784883367974) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 878297594512916496) (lf 10134560903) (lf 10134560903)) (node (lf 7046766601) (lf 1134986279256702992) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 1008911876090347584) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 118756651761676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789794827) (lf 1008913529518686238) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920812058490978322) (lf 1134990677303214104) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406084) (lf 1098963530625744908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815033) (lf 101165136543766) (lf 7986815033) (lf 7986815033))) (node (node (lf 117108257235077) (lf 963869287243235380) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 918828887084204072) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1130494776941264932) (lf 1810587) (lf 1810587)) (node (lf 3260687) (lf 134153707094086) (lf 3260687) (lf 3260687))) (node (node (lf 19059081228) (lf 7084234350616960499728) (lf 19059081228) (lf 19059081228)) (node (lf 140750441906360) (lf 954857684640317484) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 1130533264412213352) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 8707836081472738623544) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 9003056050843736145988) (lf 1138823)) (node (lf 1351843) (lf 810727101253877776) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 7896071250339426730030) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 878288798956634136) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 864774695634141208) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 8265105231896812109908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726417) (lf 90169483231246) (lf 7315726417) (lf 7315726417))) (node (node (lf 9346855575561) (lf 123151745089571) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 7527046288075924013086) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 747682760227078164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224653533) (lf 1153040261929697302) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671562903) (lf 1135012667535679552) (lf 10671562903) (lf 10671562903)) (node (lf 2056371) (lf 954868679756480552) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 17181769832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 1099005860212703312) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9297933711458680799248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253833) (lf 7527136372163099492404) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 17180983304) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 954846689523949592) (lf 1140957195) (lf 1140957195)) (node (lf 131404458746023) (lf 6641611576436974796824) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 675621313334919188) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731932296) (lf 107213927071788) (lf 9731932296) (lf 9731932296)) (node (lf 12416606375) (lf 810734799580200990) (lf 12416606375) (lf 12416606375)) (node (lf 5973401685) (lf 828747553654112278) (lf 5973401685) (lf 5973401685)) (node (lf 17248813248) (lf 127554489745446) (lf 17248813248) (lf 17248813248))) (node (node (lf 48929945346069) (lf 116553870327875) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 1135024762163740712) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 140754334187576) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375425) (lf 8560118002699601379364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 98966985793588) (lf 1153055660864077932) (lf 1105927)) (node (lf 7046766631) (lf 7527136352371890192400) (lf 7046766631) (lf 7046766631)) (node (lf 15772246155) (lf 8265096207105371308084) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 972852292208951304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 878297595452440606) (lf 112711552835717) (lf 112711552835717)) (node (lf 385041) (lf 864774696573861912) (lf 385041) (lf 385041)) (node (lf 12544308436063486623812) (lf 828747552983023628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 828743700665794580) (lf 2023543) (lf 2023543))) (node (node (lf 3556974613) (lf 963865983540813870) (lf 3556974613) (lf 3556974613)) (node (lf 1107989974287171734) (lf 954849988058923038) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272277) (lf 2056272) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 118760409858116) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007061) (lf 1008923970718318659) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564847) (lf 9297969755648862617644) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 127553751547984) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 1153049059096592422) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 9298122862643030704144) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 9298113881832055013440) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 17181016076) (lf 909359) (lf 909359))) (node (node (lf 81604190059559036492267526) (lf 94568939094056) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466515) (lf 8265105198911463276568) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 698140415144149006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852466233) (lf 127553416003606) (lf 7852466233) (lf 7852466233))) (node (node (lf 954846693886673028) (lf 1008905279020490804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703129) (lf 1135001672419213352) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 891802896575283236) (lf 1826971) (lf 1826971)) (node (lf 3227927) (lf 15570108496) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 7895891089861657165840) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1108013062084804712) (lf 7315693605) (lf 7315693605)) (node (lf 3408215) (lf 8781695115361749106744) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 1153051259327840312) (lf 90119)) (node (lf 105014031999119) (lf 6420178585559972954128) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 140754334613612) (lf 16443580645) (lf 16443580645))) (node (node (lf 7305658333200028598407) (lf 963849490866135056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 963882476215320652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 7969876222341210996748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387271) (lf 98959536488483) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 810734797835272222) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 882790748645785614) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338057388088) (lf 17181098006) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1008901980485435432) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1071946881670430756) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 2097232) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3408241) (lf 8560262136579375169606) (lf 1335435)) (node (lf 29140078370853) (lf 963849490866176016) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834057990151) (lf 7896125293534955274286) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 675614716265152520) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 783709901133471768) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 1008889885857480728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 698139315229851656) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435957263) (lf 783720896249823267) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 9297933719155262193694) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 137998642053140) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 11006509092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671546515) (lf 954875276826345539) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 954875276826345512) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1098969578946330662) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9003056061838852423768) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 7822203192758487072784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143113) (lf 9298023803242437673012) (lf 15638143113) (lf 15638143113)) (node (lf 15906726091) (lf 747672310303211528) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 1008913529116033048) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 7895990173451506008088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 9932767252) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 16577454265) (lf 7527136360068471586846) (lf 16577454265) (lf 16577454265)) (node (lf 6510288981) (lf 1071941933532561430) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 17181229094) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 123151745400899) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091053) (lf 783720898397323308) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095064) (lf 1062957274601717828) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178821) (lf 8781695104366632828964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 89619861667856) (lf 1543626759) (lf 1543626759)) (node (lf 2751766537) (lf 9298023783451228373008) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 918839882334961728) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 9003056017858387312648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 918841536971112478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532525) (lf 918817892102406168) (lf 532525) (lf 532525)) (node (lf 119311307530437) (lf 972862741059141644) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880279) (lf 1098959680724140052) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704687637) (lf 1135002771931029550) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 9298113863140357341214) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 15973179502) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 135253084520516) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 1135030259721961539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 138004682096720) (lf 1892515) (lf 1892515)) (node (lf 3359055) (lf 8781541992974418231352) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 9076689904751377694788) (lf 548883)) (node (lf 999903581552459918) (lf 711647911196475408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940561512599404548) (lf 7822230230848925761582) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 1130538762373087342) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740061023700435124228) (lf 1008885487811190800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315234853) (lf 7822131139562495524888) (lf 7315234853) (lf 7315234853)) (node (lf 44535523106831) (lf 9298122895628379537484) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 1071933684510752780) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6420178585566483398790) (lf 112155286634531) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 954849988058611742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 1071941932995690510) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056427) (lf 9076680872263355498518) (lf 2056427) (lf 2056427))) (node (node (lf 47830433718279) (lf 954868679756505152) (lf 47830433718279) (lf 47830433718279)) (node (lf 2056381) (lf 98961281417256) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 828753601303609382) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 134154915053656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 1044953867785797712) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 6641602564839673528336) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 1008901980485697582) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 9127460872) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 864780748853870616) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 7084324427007554584600) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412305) (lf 1130493675550572552) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 972855590743834638) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 810742501865848876) (lf 5435957257) (lf 5435957257)) (node (lf 134702322458773) (lf 783713201815928862) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1071941933398343700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 130852890460196) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171532423) (lf 1008918473160097827) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 116553870327848) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 17181884534) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1153052360986968152) (lf 10000375941)) (node (lf 1035923583015338118) (lf 7084360451406527102992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874094915720) (lf 8265060178308352278580) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9224444023324234301610) (lf 1153012773199069192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 89620801191966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362461229) (lf 7527082313574408159256) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 698139315498287116) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 130851816718356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 864786790262095907) (lf 14161436819) (lf 14161436819)) (node (lf 12013854871) (lf 8265006123018195828766) (lf 12013854871) (lf 12013854871)) (node (lf 12691792317210438565912) (lf 11141341222) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988168) (lf 138551552344142) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532543) (lf 9297942734051098345516) (lf 532543) (lf 532543)) (node (lf 140752589652184) (lf 138001997496390) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 8560118003799113007142) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 774698305241579536) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 954842291477528592) (lf 57727112224777) (lf 57727112224777)) (node (lf 12248998395249496195084) (lf 9298077853035035983936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1135037413930598572) (lf 82472767504396) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43432789811215) (lf 954849988058832926) (lf 43432789811215) (lf 43432789811215)) (node (lf 335889) (lf 954846689524039704) (lf 335889) (lf 335889)) (node (lf 119311307415701) (lf 1130533258238197772) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913369) (lf 9003056024455457079316) (lf 7986913369) (lf 7986913369))) (node (node (lf 117108257235091) (lf 98961281540148) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 783720896249823272) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 2097307) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 127556637229126) (lf 3244301) (lf 3244301))) (node (node (lf 1269907) (lf 6346364587667236257808) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 7896125292435443646508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 138005219033168) (lf 1990851) (lf 1990851)) (node (lf 3244369) (lf 1071957873766563896) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8707836088069808390212) (lf 1204357)) (node (lf 319523) (lf 9297870661063897497616) (lf 319523) (lf 319523)) (node (lf 15369609413) (lf 7527136368864564609070) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 1135014318145765392) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125901) (lf 774702701744554008) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 1008923970718318670) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449944145) (lf 9002983962463372509196) (lf 7449944145) (lf 7449944145))) (node (node (lf 783713206245908614) (lf 117653515862051) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740197) (lf 6420241643651337650206) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 10403086356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 208915598770236) (lf 1107967979624726550) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 87421443301523) (lf 1008913531800387648) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 1135006070465789992) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 91269867634726) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 130857453863016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 1108004263508508752) (lf 2483101701)) (node (lf 1026919682631049378) (lf 7822194185559232315408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637995717) (lf 8265105211006091182126) (lf 15637995717) (lf 15637995717)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 83568118751256) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 7895981166252251250712) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 1130504670667014152) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9003083042754686468110) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 918828892922937388) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 9297942726354516951070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 10403102742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042624) (lf 101166210285606) (lf 17249042624) (lf 17249042624))) (node (node (lf 1253401) (lf 1135019264605519939) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 963886874261880872) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 1130531062167699512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 8707610890496253411364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 1153052362060709992) (lf 13221666949)) (node (lf 57727112241189) (lf 7896017190651223769104) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 1008905279020580916) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 8781478916191355863048) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743109) (lf 774706001822973982) (lf 95117487743109) (lf 95117487743109)) (node (lf 385065) (lf 8264952076524132401176) (lf 385065) (lf 385065)) (node (lf 48933972254741) (lf 738675560435449868) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 8560027921910960783380) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3556941843) (lf 95668451000366) (lf 3556941843) (lf 3556941843)) (node (lf 1107989974287270054) (lf 7896125284738862252062) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272279) (lf 13288824902) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 135252279214136) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 1008922877850550356) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 7822230229749414133804) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 1107976775717748774) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 810727102260609040) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 8265096187314162008080) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 1135012667535769664) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 129751768203276) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25840603750407) (lf 1134996726899245086) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482931) (lf 7896161310237346398232) (lf 1482931) (lf 1482931)) (node (lf 8117540287063797563540) (lf 1130537656284774412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986683961) (lf 108861718052886) (lf 7986683961) (lf 7986683961))) (node (node (lf 117110136316053) (lf 963869282075697204) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 954857684640038952) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 828752501791981604) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 135253218738246) (lf 3277077) (lf 3277077))) (node (node (lf 19059408916) (lf 7526956208386795044880) (lf 19059408916) (lf 19059408916)) (node (lf 1597507) (lf 963864884029276204) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1071984265065775208) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 9002983986652628320312) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1153049061109858372) (lf 1204359)) (node (lf 1368227) (lf 864770297587630096) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 8265006131814288850990) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907717) (lf 107212584583192) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884109) (lf 918817891967893528) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 9298122900026426048596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 893033) (lf 91268994875406) (lf 893033) (lf 893033))) (node (node (lf 1140973581) (lf 123151745310760) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573461) (lf 774706002561171486) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 828747553519894548) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 9076843001849941131286) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118208171548823) (lf 1135014321366990912) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 963875879145439272) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1062940781927301158) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 130857722298476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 1071986461069115472) (lf 4630618117)) (node (lf 1368103) (lf 6641611572038928285712) (lf 1368103) (lf 1368103)) (node (lf 15637995657) (lf 864790089736650804) (lf 15637995657) (lf 15637995657)) (node (lf 860201) (lf 8707601867903835865096) (lf 860201) (lf 860201))) (node (node (lf 3020005387) (lf 954870333587488792) (lf 3020005387) (lf 3020005387)) (node (lf 131403384938639) (lf 7084333434206809341976) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 972862740790706184) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 954857689941966892) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 7822230222052832739358) (lf 12416606359) (lf 12416606359)) (node (lf 48934106603545) (lf 882790749182656534) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304157438144) (lf 129753513033766) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301641) (lf 116561319460942) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 1135030259721961512) (lf 12953559213) (lf 12953559213)) (node (lf 193520556769360) (lf 891820488761327684) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408193) (lf 8707691955289546227748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 112163272884259) (lf 1153055660998295662) (lf 1006706695)) (node (lf 31338833174537) (lf 864770298527350800) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 9298113875234985246772) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1044909887320621064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 810737553727979550) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362444841) (lf 7822284261949826400280) (lf 4362444841) (lf 4362444841)) (node (lf 12544182333624451366932) (lf 1130504670935449612) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974963) (lf 8781478922788425629716) (lf 974963) (lf 974963))) (node (node (lf 5704458261) (lf 1008901980485435427) (lf 5704458261) (lf 5704458261)) (node (lf 1107989973884518550) (lf 963857187447881758) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622493337) (lf 14496784472) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007049) (lf 1008923977362178134) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564831) (lf 7527136367765052981292) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 138004279394384) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 9003083055948826001446) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 79170072240144) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 9298167898639304491024) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 8265105220901695832128) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 9002749775282748817420) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 107213926793256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1990835) (lf 9298122867041077215256) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834291348) (lf 10403037198) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7047159865) (lf 129752439291926) (lf 7047159865) (lf 7047159865))) (node (node (lf 954862087250813074) (lf 1008913530995081268) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565532881048) (lf 864786790262095912) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 1130512369127571492) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 15838576720) (lf 3277079) (lf 3277079))) (node (node (lf 1288081172555022350) (lf 8264825971336519286800) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 140754334580840) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 9003056044246666379320) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 9003083065844430651448) (lf 155655)) (node (lf 855771350710796430) (lf 6641539514444890226704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1099009161364930670) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122313) (lf 963849490866397200) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 7084261376612771282968) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472097415308) (lf 1135019264605536332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407344877742) (lf 1153029266142167052) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938927759) (lf 98966985670696) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 864777994169024542) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 891797947900542990) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693417238545760312) (lf 7305739397988488773654) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 17044108140563) (lf 105558351282211) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548467) (lf 1135002771930857512) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130534359360454692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 127557845188696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3457393) (lf 9002983994349209714758) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1008885487810969616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 8265060175009817395246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 878297595049787416) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 1134990677302902808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 1130484879457419272) (lf 5436465229) (lf 5436465229)) (node (lf 7986896979) (lf 17181032462) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140957193) (lf 783720904101576748) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 6641611579735509680158) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1044920335634071572) (lf 135804653068487) (lf 135804653068487)) (node (lf 9335178535360133824700) (lf 118758262374436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 954875284275494988) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 963882476215304232) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1107976778201088038) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 17181818990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 9076843038133824847960) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 7895990169053459496976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127557845958852) (lf 918833285265195060) (lf 127557845958852) (lf 127557845958852)) (node (lf 15906726059) (lf 8707610875103090622472) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020005381) (lf 1134996726496591896) (lf 3020005381) (lf 3020005381)) (node (lf 1071961176664260750) (lf 8264925054926368129048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 118757188632596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 1135001675037114412) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 864777995108745246) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332377) (lf 1098963531296833558) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 108863999754296) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846101) (lf 123158389325902) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1071964473856475204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 9003056033251550101540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 107212047712272) (lf 2617368583) (lf 2617368583)) (node (lf 7046766629) (lf 918813494055895056) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 7822338327135587500096) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1153049057083326472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401540) (lf 86866653634590) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 368657) (lf 7896125281440327368728) (lf 368657) (lf 368657)) (node (lf 119311307530389) (lf 1044920335097200652) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 1107966880113098772) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801122309) (lf 1135014320159031342) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638497305) (lf 8265105202209998159902) (lf 31339638497305) (lf 31339638497305)) (node (lf 778315) (lf 16846274670) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 17181474884) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667656) (lf 1135030264486920288) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197728441) (lf 9298023798844391161900) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 134150821412944) (lf 1990891) (lf 1990891)) (node (lf 3408207) (lf 9076689898154307928120) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 972885277557784644) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 7822131135164449013776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 7896017207143898185774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 140753461534830) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740061028098481635332) (lf 1008913528579162128) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234829) (lf 7895918115857467949080) (lf 7315234829) (lf 7315234829)) (node (lf 61028331806735) (lf 9298167931624653324364) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976937) (lf 140746884251660) (lf 7449976937) (lf 7449976937))) (node (node (lf 711647915559436422) (lf 112163272884264) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 963857187447570462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 1130534357884059662) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 891795194960723990) (lf 2072701) (lf 2072701))) (node (node (lf 10256524826167014998022) (lf 963875879145463872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564851) (lf 954862082686615592) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 135254426697816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1062968266563715152) (lf 1089541)) (node (lf 125906229502117) (lf 7084324422609508073488) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 1135002771931119662) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 864774695835664408) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 7527046284777389129752) (lf 7449468943) (lf 7449468943)) (node (lf 5436465169) (lf 747682759421771784) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 1071934784022380558) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 864785690750451747) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 7822203200455068467230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1130534358286712852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 134151425392676) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14429708439) (lf 1008918477656555596) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 117653516173352) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 101165472284728) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 6789149506826970382372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 9076897081329353392216) (lf 11074117765)) (node (lf 2751782949) (lf 7527082309176361648144) (lf 2751782949) (lf 2751782949)) (node (lf 127557845958792) (lf 9298077846437966217268) (lf 127557845958792) (lf 127557845958792)) (node (lf 1941613) (lf 828737103596027912) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 86865915215902) (lf 95117487743115) (lf 95117487743115)) (node (lf 385069) (lf 810731501045317656) (lf 385069) (lf 385069)) (node (lf 64327135158341) (lf 1130484879725854732) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 134150351650836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577355927) (lf 9298023791147809767454) (lf 16577355927) (lf 16577355927)) (node (lf 123709622509781) (lf 12349300792) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 129754720993336) (lf 3326211) (lf 3326211))) (node (node (lf 10330573028832560971784) (lf 963886874261880867) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1044943975603830854) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 8781478932684030279718) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 963849490866487312) (lf 3825541129) (lf 3825541129)) (node (lf 12249124497688531386380) (lf 954868679756595264) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1067481769849749676) (lf 107761535320076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43433863553039) (lf 963857187447791646) (lf 43433863553039) (lf 43433863553039)) (node (lf 532497) (lf 963853888912998424) (lf 532497) (lf 532497)) (node (lf 134704738771093) (lf 1071941932861472780) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 1153051256911921172) (lf 7986913337) (lf 7986913337))) (node (node (lf 117110136283283) (lf 107214463942708) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 810742494416699432) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 2097403) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 129755660517446) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 6420151563962208682000) (lf 1269899) (lf 1269899)) (node (lf 140750441922748) (lf 8265060173910305767468) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1130533263338471512) (lf 1990819) (lf 1990819)) (node (lf 3342675) (lf 1098979471933440056) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 9002983993249698086980) (lf 1335429)) (node (lf 352291) (lf 774698303698042896) (lf 352291) (lf 352291)) (node (lf 13758931077) (lf 864786791201767470) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 630578719991365640) (lf 1892455) (lf 1892455))) (node (node (lf 9731907719) (lf 734173610880778264) (lf 9731907719) (lf 9731907719)) (node (lf 103915460010125) (lf 783709901133512728) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330887) (lf 1135024762163740750) (lf 61029271330887) (lf 61029271330887)) (node (lf 909417) (lf 9003056020057410568204) (lf 909417) (lf 909417))) (node (node (lf 783713206178758790) (lf 117658683621416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 6641602572536254922782) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 16845537300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 140747555340310) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893331) (lf 1135012667535654947) (lf 10268893331) (lf 10268893331)) (node (lf 1466539) (lf 918839882200645672) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 972868789379727398) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 1062977062656868432) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7895981161854204739600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13356277897) (lf 9298122879135705120814) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 107212584894488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 8264916047727113371672) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223377) (lf 882790748243132424) (lf 6510223377) (lf 6510223377)) (node (lf 8389566579) (lf 1153052356020912142) (lf 8389566579) (lf 8389566579))) (node (node (lf 9731948684) (lf 918841537910636588) (lf 9731948684) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 7084360459103108497438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 738675561106538518) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 11140726822) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 13745439023113) (lf 1135019269370642508) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 1135023662652096552) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 1130533261190987832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 9002758795676143108132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 9076897090125446414440) (lf 13221798021)) (node (lf 3825541159) (lf 8264952072126085890064) (lf 3825541159) (lf 3825541159)) (node (lf 15772262603) (lf 1135006070466002996) (lf 15772262603) (lf 15772262603)) (node (lf 8389500973) (lf 1153022668803866632) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787525) (lf 878296495940796446) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461201) (lf 9297969744653746339864) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610133) (lf 747682759690207244) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 747678907372978196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704425491) (lf 107214061289518) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974287270038) (lf 8265060166213724373022) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622509721) (lf 16845946950) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 17181376568) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007063) (lf 1135023665269669972) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 7896017206044386557996) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1098987171132375110) (lf 1925349) (lf 1925349)) (node (lf 3293511) (lf 140748629082150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 864770297789153296) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 9298113855443775946768) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 7896161332227578953792) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 130851279847436) (lf 1957999) (lf 1957999))) (node (node (lf 43432789794823) (lf 1134993975838007326) (lf 43432789794823) (lf 43432789794823)) (node (lf 12148170899) (lf 8265096191712208519192) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1107970729880502284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597337) (lf 10066984982) (lf 7852597337) (lf 7852597337))) (node (node (lf 117110136283269) (lf 1008905279020367907) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 963864884028997672) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 1130504672546062372) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 17181491270) (lf 3162391) (lf 3162391))) (node (node (lf 19059408908) (lf 684626313432203280) (lf 19059408908) (lf 19059408908)) (node (lf 565315) (lf 1008900880974069804) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1130534363923857512) (lf 7852630117) (lf 7852630117)) (node (lf 3539285) (lf 9076770962947600744504) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 9003083072441500418116) (lf 1335431)) (node (lf 1400995) (lf 918813493921382416) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 9298023799943902789678) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 666607517010395144) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268778629) (lf 774702701744513048) (lf 10268778629) (lf 10268778629)) (node (lf 846771849111306380) (lf 83568118530072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 9298167936022699835476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893009) (lf 9530114062) (lf 893009) (lf 893009))) (node (node (lf 44531361898509) (lf 123158389325864) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 7822194193255813709854) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 882790749048438804) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345131228) (lf 91270471270436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 112161125417036) (lf 10268893319) (lf 10268893319)) (node (lf 2056363) (lf 1008911876090232872) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 135255768875116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 1099009158747635792) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 7084333429808762830864) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143173) (lf 7822284277342989189172) (lf 15638143173) (lf 15638143173)) (node (lf 15638249700) (lf 8781388844198808289288) (lf 15638249700) (lf 15638249700))) (node (node (lf 5167489035) (lf 963853888912908312) (lf 5167489035) (lf 5167489035)) (node (lf 131404458745999) (lf 7527055291976643887128) (lf 131404458745999) (lf 131404458745999)) (node (lf 102158438002440724053245970) (lf 1044920334828765192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 101165002326036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675923) (lf 963864889196724268) (lf 1543675923) (lf 1543675923)) (node (lf 16577405107) (lf 7896017198347805163550) (lf 16577405107) (lf 16577405107)) (node (lf 6510288983) (lf 891797948437413910) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 130853024677926) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346057) (lf 117653516173347) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980123837) (lf 6641611587432091074604) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490649) (lf 107762542051396) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 8781478931584518651940) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 684626312694005776) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 7822284257551779889168) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 8265105214304626065460) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1071931485487497224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 810734798842003486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020234769) (lf 7896071238244798824472) (lf 3020234769) (lf 3020234769)) (node (lf 12544308436063486623764) (lf 882790748511567884) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974951) (lf 9002839851673342902292) (lf 974951) (lf 974951))) (node (node (lf 46732801155093) (lf 1008901980485607470) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1008893184392675358) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 15570526312) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 1135024764781297750) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 864785691690139692) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 129752774836304) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 1153052357631524902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 107212048023568) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 711652306692849688) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 9298122889031309770816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927759) (lf 7969822179145682452492) (lf 7449927759) (lf 7449927759))) (node (node (lf 87420906365067) (lf 95660598951971) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 9298167903037351002136) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 738675560569667598) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825560) (lf 130851950936086) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7822230218758660702340) (lf 1135006073083625524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516157) (lf 918829986595848232) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 15972810832) (lf 3424537) (lf 3424537))) (node (node (lf 1288081174635470870) (lf 9297843639466133225488) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1071986464089030764) (lf 7852564517) (lf 7852564517)) (node (lf 3490135) (lf 9076843020541638803512) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 9076897063737167347768) (lf 548871)) (node (lf 999886538786652302) (lf 7084261372214724771856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565911115702338) (lf 7527082325669036064814) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638241445) (lf 1130537662861443182) (lf 15638241445) (lf 15638241445))) (node (node (lf 22541666230281) (lf 963877532305375248) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 7526983234382605828120) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 7896161338824648720460) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040935598) (lf 972854491232206860) (lf 16040935598) (lf 16040935598))) (node (node (lf 96217938911371) (lf 98960543219752) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 918821190502776862) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 85221681266702) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 7305793441184017317910) (lf 2072827) (lf 2072827))) (node (node (lf 17044108140551) (lf 105558351306816) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548459) (lf 864790088797028392) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 1107975678689460260) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 129756868477016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3482023) (lf 9076843028238220197958) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1134986279256391696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106338197510) (lf 954858784151945262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 91268592222216) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 810737553325326360) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 6420241640352802766872) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 10402988040) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 878297596391964716) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 7084333437505344225310) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1130531059751780372) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 127554355527716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14429642899) (lf 963882476215304259) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 1008918473160097832) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 140748629696550) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 135256305746036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 8781713147352444665944) (lf 11074084997)) (node (lf 11745419399) (lf 8264925050528321617936) (lf 11745419399) (lf 11745419399)) (node (lf 118760544960648) (lf 7822338320538517733428) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943819) (lf 8781397851398063046664) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489029) (lf 1134990677303123992) (lf 5167489029) (lf 5167489029)) (node (lf 1071961176664227982) (lf 9297942723055982067736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 140754333794312) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 127553281785876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 1135014320024813612) (lf 12013723795) (lf 12013723795)) (node (lf 16577405095) (lf 7822284265248361283614) (lf 16577405095) (lf 16577405095)) (node (lf 5973385241) (lf 11007123492) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 12348686392) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846089) (lf 138549404860494) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1098986071620747332) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227973) (lf 1153049058962374692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 774698303698001936) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 7822338300747308433424) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 7896125303430559924288) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 78074720927756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 107212987547678) (lf 1171471) (lf 1171471)) (node (lf 4362412049) (lf 8265060162915189489688) (lf 4362412049) (lf 4362412049)) (node (lf 121510599237781) (lf 1130531059214909452) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259798) (lf 140747421122580) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 83418980840614172431630340) (lf 864790088797028387) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 9298122870339612098590) (lf 3825639465) (lf 3825639465)) (node (lf 190221820510282) (lf 16510050422) (lf 190221820510282) (lf 190221820510282)) (node (lf 3178765) (lf 13288210502) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850651272) (lf 5829855753602429288464) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115624304824) (lf 918828887218683948) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 138005084799056) (lf 1925315) (lf 1925315)) (node (lf 3457359) (lf 972878680488017976) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1098986069003206724) (lf 1106053)) (node (lf 1335331) (lf 7895918111459421437968) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 8264952088618760306734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 140753998405750) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061028098951421958) (lf 1134996725959720976) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 95119232770189) (lf 8264852997332330070040) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 963886874261880910) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976913) (lf 8560262104693537964044) (lf 7449976913) (lf 7449976913))) (node (node (lf 783705509597364358) (lf 13086867496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1008893184392364062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1098963530759962638) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037500) (lf 8560181045397803286550) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10256777027746147745798) (lf 1008911880586788928) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564843) (lf 963869282075574312) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 882796796832153638) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 17181638744) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3408249) (lf 1071975465952673872) (lf 872488965)) (node (lf 125905692565637) (lf 7527046280379342618640) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777927) (lf 7896161322331974303790) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 918817891968114712) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 774702704026288152) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223437) (lf 1130494775062216712) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 140747018469390) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 864785697394393132) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1130537656821645332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224555201) (lf 135250937036836) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14429642887) (lf 1008918479804039244) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 123151745400872) (lf 499765) (lf 499765)) (node (lf 123160269340830) (lf 138001057972280) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522869) (lf 7969741127546529169444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 1153056759033544792) (lf 13221601413)) (node (lf 31338833174565) (lf 810727102998806544) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557845942408) (lf 954862082686828596) (lf 127557845942408) (lf 127557845942408)) (node (lf 8389501035) (lf 8560117987306438590472) (lf 8389501035) (lf 8389501035))) (node (node (lf 112709673787531) (lf 107212987236382) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362461225) (lf 7822230218754297856024) (lf 4362461225) (lf 4362461225)) (node (lf 46734814781461) (lf 698140415009931276) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980596) (lf 135249863294996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 864786790463569966) (lf 1220629) (lf 1220629)) (node (lf 16577257623) (lf 918821190637289502) (lf 16577257623) (lf 16577257623)) (node (lf 14564384981) (lf 13154607172) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 130854232637496) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 963886874261880899) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 7527082324569524437036) (lf 516143) (lf 516143)) (node (lf 827427) (lf 1130531063107223622) (lf 827427) (lf 827427)) (node (lf 3162439) (lf 1153022670817132582) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 783705504496336912) (lf 9597689991) (lf 9597689991)) (node (lf 7046897705) (lf 1008885487811280912) (lf 7046897705) (lf 7046897705)) (node (lf 130305886871749) (lf 963875879145553984) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 9395896332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603750411) (lf 1008893184392585246) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 1008889885857792024) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1130534357749841932) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815065) (lf 1153055654958497812) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516071190661) (lf 954862087988478004) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 864785690750451752) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 130855172161606) (lf 3244303) (lf 3244303))) (node (node (lf 156134677839884) (lf 6641512492847125954576) (lf 156134677839884) (lf 156134677839884)) (node (lf 140750441922744) (lf 9298077842039919706156) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1071975468972752984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375445) (lf 8560262128882793775160) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 9076770969544670511172) (lf 1597573)) (node (lf 417827) (lf 783705503087001616) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 7822284274044454305838) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 9076428662987640897544) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 711652308504789016) (lf 10268778631) (lf 10268778631)) (node (lf 130304812884133) (lf 810731499300388888) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 1135030259721961550) (lf 61028197523471) (lf 61028197523471)) (node (lf 909393) (lf 1153051256375050252) (lf 909393) (lf 909393))) (node (node (lf 1187857) (lf 117660831105064) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 7084324430306089467934) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215052822) (lf 738675560972320788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719037) (lf 8560262110191096102934) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87421443301511) (lf 1135012670153392192) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 105558351282216) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1044926383417786406) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 135255500439656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1071984262045827152) (lf 1409392645)) (node (lf 1026919682161262724) (lf 8264916043329066860560) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143175) (lf 9298167915131978907694) (lf 15638143175) (lf 15638143175)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 954852741401444376) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 9297933715856727310360) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632502292496) (lf 85221278613512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389566549) (lf 82473304375316) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731948680) (lf 94563235029036) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 747682760361295894) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304157438144) (lf 118758396592166) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301653) (lf 116559171977294) (lf 31337759301653) (lf 31337759301653)) (node (lf 1024061) (lf 1008923970718318632) (lf 1024061) (lf 1024061)) (node (lf 193520556818520) (lf 1071957876786708536) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 9003083094431732973676) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 9297969740255699828752) (lf 2751782921) (lf 2751782921)) (node (lf 13758980235) (lf 7896161325630509187124) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 882780299124572168) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 783715955963707422) (lf 112711552868493) (lf 112711552868493)) (node (lf 532527) (lf 7527136356769936703512) (lf 532527) (lf 532527)) (node (lf 64327135043605) (lf 1130494775330652172) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 8560036929110215540756) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677893637) (lf 954858784151855150) (lf 1677893637) (lf 1677893637)) (node (lf 1107986675349635222) (lf 9298077834343338311710) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384921) (lf 1269840) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 13153992772) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 1135023667417153620) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 138003205521488) (lf 1990885) (lf 1990885)) (node (lf 3342663) (lf 8560262118987189125158) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 918813493921341456) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 8265105194513416765456) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 909391) (lf 135249326424076) (lf 909391) (lf 909391))) (node (node (lf 43433863667727) (lf 1135014319085289502) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 9298113859841822457880) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 698139315632504846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597305) (lf 118757322850326) (lf 7852597305) (lf 7852597305))) (node (node (lf 810731505810817156) (lf 1008905283517022260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526425) (lf 1008900880973791272) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 882795697320525860) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 14496235600) (lf 3211543) (lf 3211543))) (node (node (lf 156134677839884) (lf 7822104113566684741648) (lf 156134677839884) (lf 156134677839884)) (node (lf 581699) (lf 1135001672419491884) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 8707908139066776682552) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 972886377069412422) (lf 1597575)) (node (lf 1466531) (lf 79170072018960) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 918829986730311726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 9002677715489687502856) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268844169) (lf 774708756306296856) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763674276) (lf 954846689523728408) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 9298167937122211463254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 860241) (lf 127552879132686) (lf 860241) (lf 860241))) (node (node (lf 1140973577) (lf 138549404860456) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447573) (lf 7895981169550786134046) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 891797948303196180) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131196) (lf 101166076067876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118207768879239) (lf 112155421147203) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 1135012667535654952) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1071947981182058534) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 17181802604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 1108016358136594512) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 7527055287578597376016) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14564237449) (lf 7896071253637961613364) (lf 14564237449) (lf 14564237449)) (node (lf 7449976939) (lf 9002749773083725561864) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 963877532842246168) (lf 3020038157) (lf 3020038157)) (node (lf 855780147877691534) (lf 783709903281045528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 112434676543674628493180980) (lf 107762072190996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422740499) (lf 963877534184423468) (lf 3422740499) (lf 3422740499)) (node (lf 12819308711) (lf 8264952079822667284510) (lf 12819308711) (lf 12819308711)) (node (lf 53332287348761) (lf 85222218137622) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846103) (lf 117653516173379) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 7084333445201925619756) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 138001863278660) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522881) (lf 8560262117887677497380) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 711647910458277904) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 7896071233846752313360) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 9298122882434240004148) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 140746615816200) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046280383705464964) (lf 864777994370547742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 368681) (lf 8265006119719660945432) (lf 368681) (lf 368681)) (node (lf 12544308434414017740820) (lf 891797947766325260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974935) (lf 972858889278717972) (lf 974935) (lf 974935))) (node (node (lf 3556941829) (lf 1008913530592428078) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 1134993975838097438) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272217) (lf 16846225512) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 130855037943876) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 1135024762163740739) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 138004547862608) (lf 1990887) (lf 1990887)) (node (lf 3490125) (lf 1153055656166457382) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355901063) (lf 954842291477438480) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 9298167925027583557696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 8560117989505461846028) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 95668450738216) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579221) (lf 774706000279437342) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 747682759824424974) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338862825528) (lf 134150485868566) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 954862087049461892) (lf 1135014320561684532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 95662746484776) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 16375513168) (lf 3375389) (lf 3375389))) (node (node (lf 1288081174635470862) (lf 711647908646338576) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1130534364192292972) (lf 6778560549) (lf 6778560549)) (node (lf 3277145) (lf 8781713129760258621496) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p38259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7040e38ec4a39b47348e78f2704ce3d2a8e7c26b04e63c7a8e6ce2f1c5209a471251cb8432013411851c986e20db456451c7a38e3b147a481b71ded471e8e38ebd037e3ada8e3c1c503723bc28e2c14102ed1b5e2c386d18ab2170a339c6d70bae1b42337c6730baa19ba8e1c6b90d7631e28e0c7330b9146fe3098238a37b190434151bb8152036a8dcc6a70d9d46de2c587329d1f0f641a84e7f828206c273ece8f1cfa46dc73f4e8fa3723a4c37b8e8ea3731bec37c8e94a36f1bd47404fe79fce40e481586f91fd13f9e8db90310dee3f9a8dbc6fb0dea3fb206fc0a901bd46d63838734a367199c39851b187aa44328d7c38f053d172e1fe85870b12107a2e4c5cb0ad217228d6c8570f6b0e043e087b4a3570d3c29551a9869214aa8d3c5ab0b85469605480dca34707b406e51a1815204328cfc31502ed467610e82790055466e3748de4a30301848c051998c4a1a02826c3d507cd401e311842787ee109a7fad0070dee1bd47fa5007a00e1bec826519787ee01b42144829904220a28cac2f30741464e37686eb1fdd46461c4839b0539463e10d86310bdd4636846875ca317052428d84c8a31318c4039824aa30f0a9c3434e17825204ac70b5185a30a295c35b8a50a30b1ae435d8a74a307022c3ccc79922fb20ec3af47a18f4245f404547e9a2ca1fa28c0c3f7084e45fe04587cf8f9e45f641c875c9097212c42687eea2f7006c010810ca2f309dc15f5177895212d450f51758d6e34ba8b9c3bb224545c626c916f90861fce41987f2a2db3e043748f7ea2d717bc38486ad0b091e8610987a1048545a6312863c907f084487482288ea320fc3a89167902216da418c8430e021d4e3a9883088170fd4205516590721f3a8b1d1631e720934793516384ca096478e51618ae2160c23e4225842208928afc9e906de286a8aac3b10e1d0c5e18b86090e2a1cc486a91548d531c2435451558ab21b3218bc6090e2a19ac33487330e620eec2c491550b860a4c2bb85790d0e435484190bf0d9e0c5c1d0515d9ace356c3778d5ca2b70fd42f8840aa2b33e047bc86ef1eed455e13b83a0a2ab1ccc1dd868721aa420c85f82770d9e0c9414e46a98d5216128a9d1530252046c74e51539cce048c73751518d921c828a7c14102f14536229846a81cb066c2d6820c81c3038400880e4a1230f6c848514b8b1a104423e5149879a03dc0ff51478d8a1b042f751458dbe1c9a8a1c3b50cb21c4a8a0c81710321ef2104c1e9041144fe28a90eb0f1d44f62db84d503e51c8e2c887228e8712a433b904083031c1c39087230d4e18242f7417b82f6004c0c043f18432011c3088325046d0fbe1f8838307dd1d0600687430e8144ee323845a886301fc21851398b7244de3959135a0da203a3bec8330ef910c61ff85270c6610c2899c5f3044944c6301863ca25f0bec1d0512d8b1a1202895c2f306a544a601081b0a24f0ff410c80550055449625f858488eb182c23a841ea24709dc14e4d0d9a1a342c2c247cb901a1f2a890c83b0f311e7e028832b02f91d3e3a7879e816b07b405a47ff90421ffa88fc62f0c6e0b02889c3190c221aac36a47598f2a16e43ac881a8f17444c3c5511d8cea0b123c8c7550f21446e40785b8a117183433647e7a1161f9a88cc6410d01445e87f883ca22b165c24d85b90fc71f8c889c84d101d44460b581710055443e2f286cea21b09dc162510b8b1a13ca884c633220f0ffc2185105a1de16e23b9c3ff0c6e10c23a4c7490ee5440e3e3876b90561daa880c3bd07d91dce3b98166a1ff21343f150fd90421dca87dc6a70d9943e62c4847c8f5f1d643d750f78e0e1c8a87ac83b0f8943ce40787f7909a1fda878c78110211d563aa87e6a1df41f440850ed8fee213441e47fd90321ff2875c7530ff543a63e5880d0f39439e2c88482a1cb0eec85a50e38f5a20cc3c150e183d207b408650df8c8219aa86ec62d0d01436e13b82c0a1b3436437a86f71e9143667a586f91f09435e7a88f8b0df63e5286ac5df0bca1a02869c5d30baa1a02186c2ef061943462d19084a19f1d5c42350cd83ea1c4c05b864d21691d6e3ad884b0e5520963aa8824a1370ecc84d50cb8e524326836883ca18f213c862d07d2151430e2d190c18cee1c9a85fc3bb07cd42a61d790a8a17b0de483450bb843a087c1d050b98b4642de1e58677216742cc1f050b584ee0a8a859c7870e5542c637686eb1e9142be22b8584a15b1c1c1e186670e4942ae37586e91f0942a635c8710a14f42541f050a58f761e0642087808f5721043d550a38802100c2c250a18a7212ec26e509f8976145284ec1f30e22053c35984f4a1371954389509985e6425e13b83bf0741425683e87baa12705cc0f3509183d20664104508f8f2e423641c87a08d1303dc83946878d0e1774344481d81d641ca089cea10223044400c81128f7f1d643df473f8e7e20742e8508b904e214a844c679210f169c39550858cee1caa841c3d50e6542060a0802a841707a4105507f897e13d283ec841107d41ee037810ca0f307fc83bc7b920eb21343c550738b4a19dc1e8872b20e307fc837c8550f2720643c9506d909a212a835c38506a541a61dc83e6a0cf0efc14f4787909621343dc47578eae1e1a745ce890d223a2a832c4a920c7165c2dc5061875207ca82fc59b079207f282ec45508f5) (ReplayFast.packedGroup 6 0x1b4155848921ad4a2e01f928aa40b188c036908d240a0902152c141054a39fa273c2bb1099139627384e4a46f01ac91b52a386ee0f9a950c2930c8a02aa94fc3d307d14a76284929b8b6e1d1c408529980ce4894156921ea52f0bcc19652938c6a092a917c27f0bdd467e1dc832e9d333a64791922f068e3cbc8cf84430c563c943759292a52b1b7c576522f9d323c7c91784430c563c9437c9293a2623cb2917cf1f1e4e1bc437b8f2f245e3cb2948c7e9084d1c5e38b8672a51b13bc20f4f218bba19a2055c0ab05013a6674c8f1d1e463c84033925b0fae1e9c31182a90489440e2fb80a500760a34065910308153c86946843b1e414a3e8699168a51b467c791528b89a61022944c6010c794a1e305841ea50b0c9c27852838f661dfa940c3d507d549fe3179106a4fb161c279519380ca464a93dc58908f549e60b6814ca3bf00ec8ef52778d4e490a8f5c5fb0819090e12191eb085149d615482408e8b1d1407d52738aea171a938c3d7040949be31391f4a4db293c1b18a5aa4d7086c0158fb185f205327d6cfb11f7209647d652698b9a102a3a2c76f0e8947b68f68428a4cf13cc2bd847ca4cb15d42e152638f2a159a930c5ab040d497e0528740a47f115c05a4d7b9af235ec2c2523d88c6102a91ac065055218641204fc38d3e1a5c7e15211a00e480e8f591f2a3e30a1417fc2ff0701477e231915aa3bb0ca427850d7a1ae401a8cfc69f1e4d464e92d86230552435a8a8d0d524854536427907d213545161ed91338b56082a86cc6252231435e3eb87a704813ec613782551f612136318824a908343f4006483b8372484241cc6210f4120ce851923c905707a491f43178c820c5a413d0d921ad207e02d92349033017c8f8481787fa477a406c06d2405202e1fb91dc9013050c8cf48078dd2464a108c2112265201638391509007167c8a247c189464532114c2110451089e1088226880f0fd4203440987ea1022207c3f5081d09161098244847b084c11e442987ee10a2120c213048108fe109823e884b0fdc21247958f821e523c4c7c10f111ea640c87a88fbf206440b47b790321f7a3a6c7b70e991d963db87648e9720343a547d5901a1f523eec8270fb91eb641987ac8e8f21043a3438190820e023edc8410fb51ece42687b28fd720ac3f542f190760bc23b4c83b0ed11cf641c873c8ba3207c2e845679016159a400c8050acd1fb640385668f6720042b347a99012159a3a3c8030acd12f63f684bc87031ecc1c042f18f520bc2006c74700191d163a2800c8e7b1cf4006474b8e9600323a6c74d0019479e38a860923cd49762f2866aa4b7188c036848b084d48960339224a4b315348ea51f380da47ca8dfc219237d462e201918aa00f01b480340e583d2039289dc40122751c8e3838722a29316948a4525787aa42fa23ac3fd08e905360f5814c8d631c243584281843a0a02125c21b0495116e200845a8473086411c4237843208da119c219046508d610c8234883f0ff420f464b8e16192a390c7070e411c7e383871e8e3b1c1c38e44c988061322118c2190461081e0f48206841b07a4106420583d20812392c7070e4949561db8710a15b16448564ea780ce01b47535253872a0e3c1a9482180561784125477b832600aa152c0fd00550a86150838705491dc60a781e08323064407c877b10421dc2928c075220d493e01080daa49b1904334518987b2426215cc21b23120acc15c9246a4970bf40be47a78f6e1e9a924c4570901491e19c83a0a48b17b42f186e6a48718b437351398b3244e2920c0a10022043a91fc3db04091fc642087f0a46f0fdc91b523d8d5216140a484c88ee702043b9440d87ea1032121c213048548ee1e083a0a473046404551fb8c1247ea91bc505085147a610991e88ff7159c3fd8833100948d630c91f0a46701ec8835231824a022a917c6a7245b18d4373522b8c821c5433452298f8a0232292c13d0372063a291c5250a4513962728584a44f163427a476d90721db23d8c84d0f620e028f8c21304ae47c2047c601011d489630d8497084d13ee02280a089ef13dc2b584faa447180c8b45221884e487e07d921d8ede1f4a90dc6032433189c31e5217872a0afa90ac387057d484e1e98351070a0f9a908c03f09a604f4206818f0f861dd641c8774a41f0c9c1bd4315863e0c541d0520d864e05ea905c605088d48262f085e30055481e19d83a0a40b0a9c087520387ee47748f991eba3d61f52238c47708e21612291c5230b0947be03091eea4031aac1d040918e2a1cca047c6410cd900060478001012147fe1fa8035081947f63128684a3cb479433451fb8d4e1c5436651f98f021e328bec27f07411f168be87c4a3ef00d438d51f58d4e1b9a8f9c2130c46090a8f8c2a9048147be1fb861f0a0610a28f6d0f50fa147ae40687a48a3b15d423d451b8a3a146c2c251e9855609028f3c66b23cb1794366471b87ea17ec268840c8a631c6c1d0452f8a5e15cc29851e38aa2478625f852ca3bf1a9c30785eea3bb187c28784288ec702341acc80d0ec50d5e1ab838d06b1476610991d88edf20ac3b751db801e06c28ecc61900d2090a19bc8210ef50cce19b83850665475e83781fca3ab161c8e9c5a90b8547460cd85ad0a590e9e1d38c43076a2f321d3c3ab074a0e9c5ec51cfa39e3af40e18f48a39f)) (q (ReplayFast.packedGroup 6 0x3432a2fc1ed03d20452a2ecd8f0552340aa2dccd51992334c154828b124d51560f581ed28a951661268f22a8af07b40f4811521c20a9c08b92e0a8ab08d410c85d90055514e0f581ed28a200aca23c5e1288d51462f185e90d01513e1e483e0926707ac0f68933126a00aaa26d44d08ca118466e544d99c2119c6de48d583d224e449a88d501ee340c2338cc8a89751242208ca9995209341318cac995335bc12b8ca8a893512413282591add51266be824d1b2d511e2f38680a88b018498e492783d607b449389250055510e1458cd283f706240fd48058b1e0f0440254418c6e020495a543f864a08caa1ec0c903e950ee20183ff0a5550e6305860909e150de38586470b0950d610e821b057d06ae0d281ab005550ce2cc8746a86312fc2a784f2858f0cac163542f87fa100423d46c78d861b1c2f7542d87b616b40d68208a857177c2e986d2a853113c22394278c52441aa12c3db03320812103c5ad0336081aa11c5ad03360822a10c3db03520812a0fd40d283b43c42db541b8956165ca0cd40d282f43c42dc54158f1616eaa09c57b0aea14b2a08c1ff281f1e2c2db540d876602fc0fa540b81ce04d2a04c64308b5501e25d853b09b94f9e1e893e6858f184411c42c3858e0e3c1615405816e04c29e5c5a12795494e92982c0833f067c0f254038dbe1452a00c7f920fa4da29ffc6df0976114c9af8728a7fb16a42aa85c2a7db162c9f653fb898e05329fcc3bd0e5e0faa9fbc3bd21ed4fd61de93f38e5e0fb29eed3dd1085421e1e890868f5f1ebc3825089879a4222188c3ad04460d9c18853f18c1a08d29cfc14f273d4fbe1ea90bca7db1cbc87b46ad8d5a13229f5c3b926b520c636f883124a94fa638093630e514f9e8378200a23b039c88e53e58c1a08ca9a9c58726a51a0e3168682a7c708cc308860d0e494f8683690d0a7bf0dfc187446d88a611b228ac4bb0a72145241bc5a90b8d1ebe3d78836a7bb1fcc26e53db848e3a3a9ecc3cb2763167c9d853d78dbe4f561e58728a7a70f4c95153d190924da29e7d34d0a2920d63ef8834909712ec29c86df09ba212c39453cd8b4241b49e5c3d12761432e2d083d10dbe432c9b453c98b12170a9e1c0d327854f1e83690858b4a0f4484253c58cf21caa9e1c0cd00554f061798330a77f035c3339398a77b15d424047b78f6e11a29ddc0d702714ee622993b78cee12729dac4c302994ece1238103057d1fd63c487f4a7631b7c39453af907a42a29d6c5a501ee08029d5c29d2753183411b53a790861c429d2c3b70c9a1c4a9d1c3bb26b54e8625f852aa73f1acc198539d8b5215542e2539b88a612729ccd26509014e5e3299395876e1c4a9c9c17306614e4631d86fea71f01e4015538d80de04529c5c7df0b654e2606b82a2a70f16ac8485385877a4d6a9aac3dd26a94e0e29e85baa7030f448388728a6ff1f9c24c537d8b46114c9b9537b816e193415153798cfe1caa9bbc1631ddd4dd60ac81f2a6e71cac3f3849ca6e30cd49b7c395053d4db60a781f2a6d71adc38845658aca11b29b4c6b724a94d9e8648710a6cb1c049b1c75310a14d8625d872d26bf1ea442a535d8fe613629adc3d507d94d661ea82c4a6af15cc27853538b524d4a9aac10522654d4e2a685c4a6a30414162534f8fba1e129a6c7fd10a91ede3db8846a6971844119534990861d4c3825347876242a40ac88470eae07ca9a2c45b0b094d0e42287dd08d94d0614e827b0cd14cfe30486cf0bca19a299ec3d320d30dcc834533b80a208c299cc3d104021ca499bc183266b1b641aa53338c0e08ca1f5c3d306ee0faa998c05f0c4602343e78428a65f17fc96c532d839e39fa995c9f513da03dc4f353298c0e4c9e02382348f33070496b879900014ba602092e921d21c6a992d2a50eb9420603b9080a647188c12053218da61b3491dc2f324754c7e3f784dea63b4b640929182a6370d64000479f89da1e7a98cc12500014c5e191817aa62b04e450e51eb89ae47aa3f6c7550fd9139e03c84e683b307640bd53138f4a0d6404553118f32089a978c05125e1492e2ff924aa61f16b4105530d8c0e45a2985c283026e038295ac61300aa4ad2984c0510c220cac11b53078be64b62982c61300aa107a981c3d3217944ee056913aa6031eec1f052ff8bca17543695239805e016c91c52fd88ba102a97dc1c70001037e2ff840b044a117414180dea5f3015495b52f7881a102c25d92f588da1f743f651e98c3a47a2979c28901954bc630392ef864608da976c61d10314ba618292e8a5d717fc20552e98bfa089a91ec5ff24794b9e30d802f024e12248c052e588aa192a971c2f306a94b86045918d04814b7e03e92b6a5bb18dc12552db8f9e022295cc31d25711d9e39e876701954816037812d0152481296cc0390512089296bc03f25ab0c0c11352d38fe62002968c611046d4b3e17983d906a94b362b4852ca5970efc85a52c981ae11fa963c17320fd4b160238073256d4b0e3038234a58315cc2e152bf808217fc95d8303257b1f343a78226a577134c20652b9852a08c295bc62b0c0e4ad61258237231208d2959c613046d4ac61dd83e7071e0a8a957c61304694ab603881d301414aae0238230a553448411352a786ba0782925c041081a089c265924a890b186412f824088ff11fc2b68484a54b42348f950d78c46) (q (ReplayFast.packedGroup 6 0x1804a4a4d0180c207b40f59127005e36a470282571b164c543af80891a361f1c3b5946f1a02139c34b8db69a3706cc0f681eb224e36a40f4840b081217342658e0f1c1a13f468d81b1036a34e298ad0f50ed2102ca3785cd1a02109c27384891b6d38160f681eb224e36a410c808b16e224343af802b21ea014411584091a36058c5c442c7805e000ca418ca3197618042c181eb0ae207b4141828929021d7c3ae90f522ca0b1c6b9912708fa023c0f681eb224e1a5c6e28def1b6e47aca1f8e049ae7160c2bc85710afe35ec6b980611a560d141a38d351016361a695c061195234aa163d4810eba45943af8289050600bc0019483194632ec1369315293a4b9c1638d83011e45842e78d2b9ade496c311945719f9173e1fe81eb03da086ca3c42c7a5ce0fdc87a8283005e160c0f5857103da449c23e808f1b8a102c2e785fb1c0a0b1ca228d2aa93b43d4144828303d607b46bc91271b760fd420585cf0bf637541638d1f288b02eca22531584da51fc651858303d615c40f680611af2449c23e9314a9030a24141947f19465204030805f00ba36446bc8d3d28aa0d140288dab1a3e09b40e08000a90300bca3f82df011537be6c18db725e234aa65dc1eb03da339465d82891bdd511687a874102aa102265dcce5197a37646e6947f03d607b465d8def9afa449c2244cbb9976018401781ed03d2098c973808b263a37cc3af85cd0ed251bc6849457022a0aec6cb4cbb80c200bc0f581ed08c637048938d7d04c64c742e684a52301328ea418d5d0006180465186370c7932c614e866e994732c46f78cb7194252041ff858303d615c42bf81ed293a0864893802b08fa32d40288463194610dc65d84f3288952760019481293a1904300858307360e242b8829d0866528623e866ca93b37bc65b8cc38d2e330a658cdef195a32dc65094810006160c1cd81eb072215c42bf81ed04aa32a4658912725e210dc23e8cb5194613cc65d846309a643641608cc3055630826f7d4810b0607ac2b8857f03da51fc6f7825704da32a466a8d931b16449c978843708fa363c2798d191b2a118c269813914cd37bea3f9481000637bc66a805f293a525c045875d211a47a486c8ceca93f022c8c691e8a65f1a5c6de4defa8fe5204001949d21b200bc1ff81eb03da4cbc10c802b00a2527c02f808b0ebe1d7487a908d23d237846e28d2b08c64a2c21b8deea93f4cbc0f681eb07fe086401580511b26363c68c846329421d7c87a928b293d528600081c3293f10dc6ca532f805e527c6c98d8f1ade4cbc874923ca93f00bc02f808b0ebe1d74890908d23d2360c9978dc4a93b10cca40d483073607ac1c481ed19ca32f46ec8d97005e049412b805f29023704893829d1afa0a2450a8133263a1734a2b548180be095c092802f08c6022c3af875d21ea423420585cd10320904a408d08a93704bc50b4db184da36c2a4cccd51b3e364494c8cfea8bf0b04a2f5497805e00d466e54958c5618f2a48d49105ae0b34516510fa21e19aaa49ca41278f41949e3880ea92328a41718a3ca91f186c8c0548d84c609b46b9548b8f3a1f2c20551ef806600bc66942c780a20b1a8bfc06122fe47baa44c6951ac5521e34a8dd0a90b45fc70754838d3e355aa40c2a728bd51fe095812519c151f609c90e0a533029408d8497253151ee3169118a60f09949835479882a00aaa3bc62f223151d602991c4a45748ac318862d1b4948ae70486351b3d383e03084289c1b07ac02881789b4f369c88c8e049b4f18246d38e092456383a6d3c6090d4e47ec7068da728e719048c7528583d615c42bf8179250a05da96dd2db101551c6115829ca8c701841339462a8d7096ca31c1c7011948260f581ed241151361cd839103da07a4312862b05820452a22c4d31745366e202946b107e102a46ac12908c628ba001cd6111aa0e241cd82a30b0615c42bf8003288a0a346cd94630092011424184f3013651c46de944d025228baa38c28d08ce2fa4517947102523482a38c4d31ab551be052811b0195518e0018ca69b370e241cd82a311aa366c0018ca7288a01246a785710b060124241828d08ce518aa36c69d1a41518e0238b710136110c5179449023604a42738d06a88b160c2b88ca10092011c02284831b021a6c672944d0886332c66e85710afe338c27984d317d1000e0018cd0a5b301840f681e9022a0aec66a82570c46515a001c0030f371a6c6ae400391aa00b4a3185f904c6511401682630bf24b643cd876b024a0a3498e800301961194a2684331b9151ae2b8857f02c605645f48aad0aba13caa34c40b28cf1f140455463a8c6519634e8f22a8c74c346cd545b83da07a415d8114a8a7181c31e510388ce440aa21c1c1036a35cc1a28d349bfb166ca084ddd80a6345a6e1c1151a19366e3488d6299d318ac12548d587120e6c151945528a60e241cd82a303d60e440f6945b1b0224cc46a82c1043600ac6748d9b0d2233b26cdc3fd08ce353a674c3fd19d2370c2318ddc91ab36040f581ed124e23546fe82ab1b36208610d882091ab249c0f681e9022a07ac0f69461043600ac1fe88d49b033604a218ce8a8b7514c1c4839b0546160c0f583910ae207b424183fd0056086c160945f28c2249c6c0945b19d13606144828d1b015186a3082ad0552367aa30c5830af215c42bf8cff0556) (ReplayFast.packedGroup 6 0x343612b8d9e9a034524676d07707c1337648b848d0916374265ac08125b9245e2c185790ae215fc6838d0d0912341246ac073119f357412c8d4a9137095c1388d96908321040b347eb8c5e46f2345c1bd0a0a4cc2163c00319a2046c0928cfb00de329a001c00311aa32d416390d91bb10b1e163868b0436267465a8ce111aa07ac0f6863909ce341c08d87eb008e00ac44d826f1b5a0d1c1f8919b1bd1226e1ff81eb03d2233c432809f088a226c49f89110a9e06c448b81891a7d24fe265815b1c1a34823f5ccb519c21a2c46a84e71a0e046c163821b133a160c2b8847d07360e2414e893f1e46099466e87ea99a7118c01d82890bfe32eea458224996b1a7c001868b0b0615c4163821b133a11f446a90d909ce3344094839b03d60e240f68dc108c600ec65a83ff0056011c022829d1afa349414485ff1b3532d668481eb03da373424589a114ca026c01549838d2a33b2499c04502fd23566ab82c70d16086c4ce800303d607b446a860d008e08dc015933d1266353c2318cd09267160c2b8847d121a0ba44c148d5858e1a2c4998cb50b0615c410d899d08fa000c1cd8389053a334c65d88d5265e3712669c1eb03da00ac2ec85e70cd932d61418cc3196a24fa661c04728a932ee34f8ce4996b32d4672869319d932d614486971b0524fe67082891e4524ce345862b2512000a3e5cd4704c23532345ccb507120e6c49f829d1aae0b1c0018391057e24cc345946111f65124650828919764c1c3ce87cb1986477ca2e4cc380921faa65dcd090552365a650cd6f055233f247dc64123f91a2e499839107360afc3458389127e0a7416388fb124a0a240648d7912a210d48b048fb858e23ec4cec1eb03da0ff4024802a91f7355c499812907361a2c1c4893f053a0b1c2c181eb0af215c42bf81ed08fa23ec0158cdd289210ec6c8824d1af524ce1c8839b057e1a2c49f8d57058e337c66a8cc919a6093409182a907fe07ac0f6893311fe00aa499c09b142d1a2e49f8d5707360e4465a82bf0d1633546648cd3049a122c1548b7e8d170e441cd8cb5057e160c6508389127e0a746ab82c70ae21a2c23e8cbb08c624cc4ce828911ab026c46a499d825235bc7538cfd0c46122c05282a9244124ce0f581ed005624cc680899c8d170e441cd82bf03d607b40249209005617a4661868b28c13406144848b19f9330ea2588fe997735dc6818d8f0512122c1548bc2996b0e241cd893f053a355c16385830ae233446518cb5198611f4a2481291976337604d8a1d0192285265dd4491975330ea2480491977351c14487ea996b000c1c4839b127e0a74163808f08824582651c39b0722517a650c389073624fc14e80030b0615c41fe85d90bce528249fcd5703da07ac89385830ae211f41638cd103da07ac10c80470056449c6a785710afe118c4868d4b04b209546ae8d4d08864bc42798d5b1a26134c4d248fb87fe354a3f5c1eb03da23e447d802a858f0e6c1c881ed03d2328c1638cb71b9251fc3f58de1127e0b046c98115055604cc6838497148124fea418ca3197618ac3f5839b0722092ca3e82c48fd7000ca418ca321b232ea2e7c2570c464602163c2c70b9e24fc25287ea927f07ac0f691ef224e525a3f5c5cf19461fac66f947f0006520c65d893f0c2a186c88c8cec927f01848c0842704ae098c13687d719aa334c66c876525e20d140448ccb036a333a3f5d483194632ec16384630fd6000c34b90d91b891fae2e7802f28fe0b1c22e9483194632ec001839b03d60e240f69127053a023c34b8d831ba2098c03091810b9a4c722e7c2c708ba520c6518cbb00060e6c0f5838903da32842318cb5224e0a740478cc2858f000ca418ca319760b1c86c8cc2858f51fc0019483194632ec30082c719be173c12b949519a9173e03081eb03da173c6699127292e3374045875f21ea102c34b85cd19da460424592d91991173e030800307360e241108033053a022c3af875d21ea45949758cdd0d2e33b404785cf19aa496c311945719910b1e16387eb04c60e241cd8221053a07ac0f688f916e223eca3c91608fd70b1c017947f2906328c65d80030b060e6c0f583890af215c42bf81ed0fd60a746bd80611a0209b4654948d1ae6086c1a283470fae34d42998d870eca143c044893f17d6510c0158ddd22c13406030802f28fe4b9c0458d830eba023c8b291610b9e34aa3f5c2c70006520c6518cbb0c02160c0f5857103da449c23e87eb03da07ac89382191a022dc44868447005601441158d1f171205640b18a9b0aba2e8a680c257292a36423f5c5830ae207b40f5912708fa0b1c017947f2906328c65d80611a021f443e987d721ea1da43f5876528de022c044825704da06cc6c584891a721024265815b1c1a369269ccdc51a72340a6d2cdef1a32139c67b4d8b83da07ac893821903d212dc5f38b4f1342111c2cd802b0a6a16dc1159411102231141be878126e934062c1857103da07ac893847d058e51fca418ca31976000c680826d0b0615c423e80032906328c65d8601143a04cca26863c9a73139c6c74d0180c207b40f59127005e340469c8d1b1b16401c21392691b1d362e244848b21b2160c1cd8579072215c42bf81ed03d20b046e14d39a5e201843e687650116022412b8d1b036607ac0f48d19036a34dc1a481b11b4a13f430f8e0e9a37)))) (q (q (ReplayFast.packedGroup 6 0x42c1ff8d8b01060134040869f010a3584275875f21ea44842f8868328b63c8c985821089d7020404584eb28b61a0a275c05b1a0d0e5e0ae82268217020c0428d61072e042c0168035006600c4275874f88f2353a275c1ed01c60a646bb8d170c16107c275844c8c2f1e84406410b927e35840f6810b0d3e185c08b80dd01b617c414182990f9a1d3c79146178d3e042c05b893f1ac207b46e4806101161d7c87a91210be2038c14182111992260a2f8c45d22b61e82085cd610c8224fc007804b0c2e17c422e80d5021643d48ad869f0f41185e026804b001e24fc14180d3021644841088d468217042c0f581e90ebe1f44045808d023e06cc6a98617085213f487081b119ee06d467c410b83da07a4030805f00b6364468282bb021517c6026804b009e02dc49f80e1022e333c3af808b00c2017c02e8dbb1a3e35e46c88d3d0be21e641a28daa999f24fc6b09121199e34746bb85f3044e19b418486091b8d333e87a8d611992347c8f58dd50c1219b2664c93f00c2185c04591810eba459466484288e9f1d3c1084397872e04ac341c6951bc10e5e0418683290e02dc49f8d6103da018430b918101161d7c3ae90f5224245942148695199e33246e2839708f2084414180e2999316742f8869f1992102a667c59d016e013c0268dc51b0617c4975869f1993114c97b49838f4207b4406c0e305323c8a3d0c4791b791a0e6b0802d006a00cc34a839783da37146c184790532038a041c003010601e41cb8d7d127e000c0418079072e1a0c3d0802f13051e860018059127e186416387a08d07000c02c82c719ca365c6f9802f293d0e5e0418d610c82000c03b80791b2a0164163893f0d060e5c66f8d911a7a00bc045875d211a47621cbc93f058e000c02c8d95010601e403b8d610c821a0c406947b072d203649f802f01161d748469165101a34dc8c38484901b24fc40591f30cea358491591188d0737346728d971a8200bc311880d011637e43ae8da90d050e5e6678cd5101a33d2041cd9501063734682893f19be358491c875d211a48d46c88dc3290d020e6d88d9500060164163893f0106185c7078cc9005e022c8c0875f0eba43d48b28cd1072e1a54685439780fa33e433a869f072d3346001807d1ac2122c24b83971b86350a1cbc059003a202c1cb823b245635846de8de11bd2190440b8de50dee0d1c6d64397847648ac6b0860d001e007c1cb857f0be2102c206845d099633846688237064a0d1c35894731c1133869158d610dee369a668d1191b6d332630b893f199233443ae9165084e122c6704e0f927e383c0178cc919aa464c6704e0f80060164163893f01161d748468e0f23e633fa707c00300b20b1c49f808b0eba42341c8839b057e24fc91a86872931020e0018059058e24fc6728d09005e022c3ae908d0106350403e8d971033188c40c40839a1233940018d95010a060c70780829d4f0a9c8de4e0fa53237cc3188e0da23235826d8c00307360e446d88e05848e0afa6f7ccfd244a360a6eec497230136c604282c7127e526c8c882c7010a04bc1668a149b2b0e44001807b0736020415f8d610fd624fc6ca8d0b0d2a34226caccd10eba42346be881f25da37ca6becd970d2a367a668d23919a135168828712927f35846868db1113635f446a8003010234346d88d7d11aa000c6a2889b00f201f41cd8579072215fc1388dcd1a8234246ee8d95068e0b146f985331bf20ab449f4ddd9b9a125c6f98dc38c6244626bec27104c635f26d8c7cb194d36563208d0d072e15fc44d8d4504e2098c6be860d11aa000c00f800f231e08dc19283470d6135161388db09a1b343430092189a1b36543e58d4511aa329c001807d00fe01dc86c8d0d1bba370c12b8d909bbb095c67f4dc3800601dc1c8807d07360afc163849728c204bc5204d95a5120e5c1c8862b06b5235602688d49a8b1f2c68d8ca89a77012c0984d1183420782661c1cf01412356306829904691f2e6888d4b00e623540018cc30f95344646a82551a99235646a81db1a220d1c68d915c9a6b438468cc12d0005344668888d5119e027490492889a23025c46ac39b072215c42bf88d51a3201bc039807500e20afc69b8cf91a7a096412682a91a8234d486c92f107e2350c2208d111a8a13e424b8d3b09ae309a68cc8d503d607a40018cc31b2a34cc0d883491a313656a2483451a6a09946a04cc38532330a68cc5790afe10ec221852891ab23544cec00f0086000a46ac8d5133a3654037807300ea512422181830af215fc68c4d95933a23540c185790afe0284001812d1b2a512421d84431a3314ac9428d19049a3a626cad20903060e6c0f58579072215fc0f6821b068e092c01582c507fe14cc74c826521b235724cec8d51b2a267410d944a9b2b01cca25493f8a1e30a246ac60d046e08d414c800300e6235422088ce91ab0a64001806f00ea0e441cd8073057e0b1c19183f10ae215fc27c88d521b2518404a8a4313da290466e893e91ab23540014d198afe15c42798579030614ac6ca8d911b1e346428284d303722bca6d4c2a7211a09026d2ca2b019229326cdc39b071207b406e80e1009a0a7a6c5c1eb03da086c040802a9b0f17fc0209183044935ee2c1857103da038406d804f08f535ce128808a9adf169c0ff4d3f801e045269cc079022934ae6f091e91b25) (q (ReplayFast.packedGroup 6 0xccc68c84f6a4570db41b78aa2a44b0094086522183560822904c641053d47f622b8e0ca3df0e541c3839b224d47ae1ca8387065d4796083802a85ef0bdc35851df9eaa3e643788faaa3b30cbc1988051046925064a089430bdd46fe32a8beca34716944e2519b85ea00aa8c8c58d082236ec2785183876a50348678712a3031acc19a516188aa115c140515d84fa0b228adcf791e46094c79a513f809e113a893d0bb245e0e82882c04d2585440e02691ba9feb3ce47a086e91e7d3fce17b83a09c1f03a40ff4dd9877e3762706c209041601dc0874e09809e107a6fcc2e705aa2e0a6f9c44f24a211126f7c41108f537a605782809bcb03ac2d281fe9bc310442ae84f69bbb35ac8c44dd9853e375618983a09ba3129c2364dcd84f64b926e4c7bf07c1371e92a814f0d6613da6e2c5a103fd37061e481fe9b7b0f6c1d04dbb8af611ea6dbc6530e2536c613b90669b5b426c867940c9b5709dc14f4da984c64c726d3c05f28d5367e2c593be9b2f0f3c9e24d95894611b20fdc5a103f5364e08d91029b23169c9c04d8f875e4dd26c5c0392479360e01f92ba80cb019493a44bd87f612f2178c21705e135f61d9943c99f3169c67c4d79876e07d26bbc04125d5352e03693229a871844a1f4d41807e47aa69ec071265934de30382369a6b013495c4d2b87ae44ca68fcff50dd21bc43778ff28473183411c481f8c1e207a68ec3ff1b15346602a92ae9a2f0ef49f64d0b80aa46fa683c3d120ea41b46834d0987ae508a683c5a719f207f436c81830a59341625785b89a0716ac2ad85c499ff0f84852943c99fb0ebc2a485b721e24dd267cc3d10e5133de1db878120fa07cc9cf925499eb056c678c3b703e533962cc85b699c7203c2db4ce18b2a16da66fd13f03f933761c78383053d21060528037108133662d0818903f933562cd85b92272203c33a90752362039c0ff4cd18b6e44d43944ccf83320f6c1a84ccb85820b14054938e99930efc9b7832e99770eac9b54ca18cce1c8a4cec0c103e9260e28487468473013414c8238922f1824a39486d87b60822242c05f0909219687a91212495207e029928c8f3b01042ff840c8c2f07ac0f6861689d718248f2449580ee0452041c083194e125427584ef80de3462275c495127e02544ce81eb03da13ac01583ff0f3913ae1c8821b286a23fc6a582a919f512564ce893f1ac207ac0f684950006468c06d8cbb08ba11e414184ef043600ac69a84eb10c913be24a800303d2468424a8003133a358465d91a308f207b406d828308ba24fc1cd81eb07220afc27584ef194221b4438802a89df24fc6b0899d092a000c8d1845d08f207b406d8283103e1e8421d89171b8113ae27787a109d512564ce8495127e35842bc857f00ea01cc04b806f00e214ac4c182c7234632ec23c881f1d31260e1c8839b057e07a450b89e913fe288c0c48d37055233e240fc1ed01b60a0c8d1845d127e260c3d0c5ff103d1d3e2ff80410f41125624a84390e9d243e06b86688e9f1d3c49f81eb03da12544ce94831b9a37646648ccb1b2e086c0158d351a12122c4874ccb9992464c69a8d08999301cc0378d972326342265dc1ed0532036a4c1cdbb1b7a363c8c98d02922f1a7c6de481f808232ea3d0d1eb06124af23cec90f1aae354c2458cfa8e9f020c2218ca689df36f40918d0289d73c8c0918cfc892b020c653423b808217fc112408381061e846a940838476020c0f58495005e00c4275949723de332c21e92f119c63364277817f06561d3a277c08309d6125401780311996525c21e8ce323de4bc466c84ef0e9f1be467844eb892a00cc6a38d610476125401a81ed05321d3c071449599aa260c0308421047624fc6b0879d11aa1254275808b0eba45946f7881f122e33749128de0903f018449f808b0ebe43d46b081ed2302334430d828301c6117423c92eb1b8912566b088d5043602dc49f81eb03da07a403c91a10056045c1fe8cc900c224fc045875d22ca1d7c87a8de11b7a3c8c30d92eb0bfe46042148453092a4bda3cec06107360e440f482c1103e044408b808b0eba42343ce481f999e10842759181122e337440f8d9289d704ac2754cd58106189470649839ac2020c86c8061127e0b1c045875d211a3584041860119aa52544c14cd5800601e40f4839b07220b0408880850271333e30d86231b3d260e210949928c24c8a3cecd6323d2352a11dc00f01060e6c1c8823b0c56260c66782c504951d8e34181c10ec61e72668c75f0eba44848b284270b9a186c1128d82999f1e844c1800f005a24fc87081171aa6355c664cd6319471224a474983810608ec3158e0c847708ec3d08d61010624fc86c800f1b2200b46cf8ca30c3633fc08f8ddc84771e846b08083127e436411d802d001e328c40f8d051a0e435c685481f80be08ec08f808b0eba42348b291e91a56496c6e8480d8cd2036433547a1810618a49448d608f3317fc3cc46838bfe4b5a30cc16302b627ba30bc219009a00aa041c0831ab908462459180821743d497e80e28107020c6b081ed0d3e042c01680350066185a085c69f021624fc108861900b201ec3d08d928c33084434f810b2912364c02f86190d051e86683811f2626207a341c93f1ac20e6c1c887eb28ae0afa2f8c11f0115084634f810b04221a0c040945b09d7047c6834211927e) (ReplayFast.packedGroup 6 0xf6c98741c983921e0aa9dc3cb2a7343143dd943f86c60f82183c3b7060d443e304910e999f50940cc943f199d54de3069528aa6b0d2c15f553385f20e82a98c675100554be13b90b52a5b0a7ca95c04d1a6d54a60238236aa4f4b949d75525a0ea41b497283952239548e1b38bd6aa4309dc866884f0f1a4472a8fd0a92a3b43249d8551b8c0618f42ef86ceaa33181c15055178d1e1c4aa8ad4c70af6452aa89c789109242a2a88d0c50f190c1e3c0907d03e60c1c92a550f8db2478aa86c3af02c607ca866c3b70f0241f4866511d87a24472a85c04502ed54268da90cf1b6d541e35c9268aa0b174c36755038f0207ca871c05525650c2e3c187ad06150c3e871830eaa03211c3ab8d8ea9ff004c00d80a0a9fb0a8c14f94fb809a4b42a7cc2d905d62e0aa66c57508f909a6134933d299953de026804b065953d61ee83e6a9e719dc2d186df20da1c9aa4cd4990f7153c61e590d0a9df003c0bc54ed86fa1ca2a75c3c123b21c92a74c33100a20cbaa73d447231d539616282c100f24682a71c5a707a207f2a70c3c10d92163c3924d6f87a235baa6fc64d29bb1044241c58d090615ec27c54db809211faa6cd4c1008e0cb2a6bd2e50f71535630186cd0bbe18f2a69c3b9209953463378f9ea99f181c3018332a99b0bb41728be2a99719d407382c2a993153c25f94c78822442aa62c6090cd5530e10e821b058141c684383d10b4e41c2a60c32d294608d2a5fc06f234152f68688b5ca2fb1c2c8be54bb897e153c2c6841109e152e62ee866aa96f06a40d1802a8eb71d6c3bf4ff38e123fcaa5ac04b009a0cca892c2eb05ca2dda712c58d2249094e7178e2704a63892a59c00f021d32662a38c98a9631e04a0654afa69a1442a56c4c70b0952ae3c781c98efa0722a54c5d50d99529e36c86fc935b26b44d7802aa5cb169c1e892e4a94b20f49b552e5a0ea41b497254a3865a184419854a187b60d4a6dec2f31b7936262d0853b1b114766197860d23b11cb642a872ca2c345841d0549f87a23792a4ec04502f1526e42a879319b152668368cf8839b0dc404381cca92f01bc0505095a12a4952a47c4611aed13860ad854709c152360ad93d0a9170dc40e554898eae2152934d269281950fea1f8354a90f15f42b784f2a9030f3c83a8e0e84bb09747148f3304be3d2aa3ec5a318e1429639c88049bf342941f04cdf8b42337a4c7c73921ed09a66fc82690e0e263c3268083231151ae176947c931f37e413b898f04d20f64a35547d85d62e729b9c5a326e548ae1d48d4d82b607ca4c7d33d04d21c1c08b8df92902263ca3e91891a9a329c136922b173951f613b947d277f01bc03982be931f52046fc933d04d21c1c1768993131e4efaa40c3d91bf14efe17993bf27b706749ed4319872a0c6414f5443a4562e741b88ade9bf34cf46fc9442a8d71c1c1df8dd9053e15c41928724a8c30efc1899460a8b7107c982804f0539203606081f084d309a41ec880ca36b0edc4ce480d85da2034a214cc78dbe3642406c3d304d309a440682ed28b6263c4c9946b04ee045c1ba824715be51f45ce8735198e4efa6c4c4bb19bd09a6a2d82ed101a263c4c9946b05e6091c12493bf29022e748da822d1b1209a2a41c67718e12036176945b28d65224a35827721b6521c176945b03d2520c4c9898f21b609dc15f86810c5a20348f282f503460d6aa43c2ed28b651aca439489a73e2d2aa43c2ed28b6264c4c7946b21b609dc15f810921a60bcc1a9862d2901475e1e885a723ae421aa41c70b2905399673282651c81520e3208dd8a8fb0efca26947ca9034efc384870b0bdd20362ee85d3077e20329cfc3d1273d51fe72582591cc951f6a3880a0a8f30bcc1a8475b8b461d6aa35c2ed28b6306c16882ed28b62e729bac3b726e94aee1db92baa5af02dc96b546185220e82a2fc24d1c49517610480770415516e1df94578e620fb2a2ac2ab1f45513602180a0a89732cc1378cbe9b130efc6c454498d9a0cbaa22c3950539510e60d82d1173936e62b0904e9b1308b4301832e84d336e46fd82691b1150fe31a807904954f461db81f30f124f42a1ec4c90b094fb63c9885519f1093e127826704b63c72127ce27049e389212ed3ed04ba096c71753ed9e7209cc7134cc7810e331a9e2cf871f121a347c2524180de49029dec3cd27794abe1db92aea77f045c8c4928d03da020c163802b0c9a03646cd480d84560a7c406829ca73f09dc15f90db01ce19d49cf8d6e999308b4664529380e64a4a9dec6791c1e4e7e8379086a71f167c6cb538187ba425a84fc53b213d4dee0c1835aa6f31194389537583e649548c0c14f23014cb60a7932ca6df0bd40a0832ca66f0eac3885331a36a35b2997c6d91b214cb605b81eea6470dd4688531d8966322298ad0a303014c2e8fc8de4a60f1b246f052fd8752267297bc5a326f14bb602784f2a5d7372442b52e599f24cdc0fe52dd8ad615ec24152d9843e466a88ed087223a35ba96bc7571af14aee38990cf1af14ae62b493bca55f41f43c083bf19ee35e4389839526f54a66385827b0741383e2d38e0e8ef7065c3bd528d83d60bd484b5285876e49a40f952758aae07928f2c10923c949a68679254a4b71044a185251841602a4706524b80fa092a91ec6cd066148e636683329bdf16346f7523587920dbc6768cd8a45f))) (q (ReplayFast.packedGroup 6 0x21b278ec4af0ca6351212fc25304d6097c78e4d3b808a34ea396c7930e5954d61ca9534ac770f2cb1d566b8a863392b34c6792271599e1da86551a8959961dd90ccacc703ac25595b2a27b1e0483e87df227a4952b30c5ab07ae082241fc5ff107d53ee19294faa46300bc12b92309ae700cc6b951978c46465a7f6cf231fda3b661848ed8acbf3c7c79982511c5108a60208228acbb213cb2dd07d2729596629b8ce0ab7f56fc9ea56578b0e13c2b2ac67715e1594e2cd85b9226a33e28cfc2f3233d59462bd856d09e1593e2c684f0907f20fc207564d80e6092aa77c01b29dd592e06b82a0ac93195c5bc5647a1e216d2b22c5490b7548861eb9220ac873aec7628ec704c6110c70d56418e5e1c8283fc5870a9a41fab1fc5b321de49528fcd1f903f958f66c791f919b158ee1d58ce519a2204440d907d0f7e4cdc37683e0a7270bcc1ba9392ac730eec9e956378b621ce2362c6610d8a1c92a1fc3a5287d58d62d891ad8e72328213ac275235a365ab19c5950a7a16da9eed0a90d7a4f72b18c3af03e558be03c8ce884030f44100562d8dbe145ab15c3cf19a14c1e0b99306a8c700cca3155fd875257f2ab3c5992acd4bde1e792f69a07161c68156298c065252b13c39b010619341c482a2a98700cc7914cd587a2335299cc5a72671037e02080de9997530c665484b8b3e212a152c077054920ee1fa883a907301b441c5625883249e4015561b8752586a664c6031991588e1e788d8a26f166489b85b6ac43588407155a78a92569ab10c02102f1587e1d981f4abfb0eccafe561d8032003c071561b9bf207d2b0cc60f083d56ae07495aaac2f433c8a1561587923362b09c7811af202dc1df82a3072a33dab08c019001e036aaecc6370bdd3a762cd877f0f0241d440881ff024616e2704c4791c113866aec8e1902563a72b07c57b0ada13d2b06c3c10e4956feadf8854ac1716649ea5609871a0e0c197560788ce39ba0a2c14502f1581612682631c85570610c95c0ac0711241fe84130bdd58069828448abff0f2c89c55fd876e2f92a25cde91b7949e626192789b7b07a46de4cff876633fa6d9d44b04da09c46d955fb99ee2042aeac3a903e9570610e829eab5f56bcae082e72ba95706ae089feabf3193404155f787a237f2afac1a128f157ce14582891d1109ce7bc82731c5557c63018607065d57beaf78adb0a7e31d2af7c5450a6e2b72af6c7530e050c661df8318abd723e41708908abd30f04363872499a3166466855e78b2211eaaf2c3a9289d578e0c1940eabc328046be8a08abbf35f458b55dd81aa00aa93cc2f524f1576e3069326abb3047c0918e2aabaf304c4ce8a3cabab280416d95aeaba70ccc19883bf046957467bb869f1f09573e3c081f4ab9b1e046be5371877e4dc2704c60b1c11399e02283349c27399c70995cd1cdd2bce2a48af2ab9b04647154e13823a04847094e679d3a399c0938e18a81f166ca0781fca0f30f2483c4af38a7a150c5794dd5863a3752ae5c60f0d995726ae48e6f024a38aaae4c1290256384aae3c395070e0cd2ae2c19b0aae14aaae1c07700f251e2ae0c2e115fd466e85d919b07413cf615682a91e7956fe3ef85b8ab7b177c2e986cca893086410f9448ab7715242a18a8aab73150c5b142d1ab720b4416a82e7160156e65018a07059e27fa168cb2705a22c12a24c5ed0bb65122adbccbb0756429aadac543153d56ce2cd83c92b6316e43c581feab5f2c1458b82dd140d56a62a495a8ab5b33b40ff55ab879a37f2ad4c54315b5569e29e8ab2a823166c1e49410a47b528c91e55a58fbe16eaad1c5490e054476836907504ee0f6488e55a18036003c0bf559f9e3e4ccc7a55575876e1e0483e8d790e2602dcaba430f8d760c3aacecd97219236daacdd0c90e2556663bf8d8eaa03540484d559787420ce415f4683a1d21a0aac5c6110d9d3276ac58c9d18c1562e35c958a8ec700d43b1559580ee06c270ace151d0e070c73454b3802252caac9c011001e0432ac8c0470141560e2d180ed2b054d8e9b18702aa430ddc1f752218b5a4882a7cc3bb07aa5482892d46b224a4e8ca7c558f8c4a458a707c3cf1c1d56363c89558a3c316b48f0552587b25492241d33b0905562e35b8c58ab1319dc5fa558784463cc238fd34b27ca1c7a387c6550e1d56161d58712a2d718cc8b551fd8aea47f2387c6b90e1d560e33f9558a9370f44a4d93b0a37f46fc6468657180546fe32991be99430f0c650558187860e82a9cc3af2a7155fe0b18eccaafb183c369557b8c1a19a2187c3af061e5432abcc0210036043aabbc5d50d9d327635d8c9caaeb1934150430b875e05641858d8eaa130edca845573aad21dfaab8c3c32adf199ca7e90acaadb0f649cf556b87b2436a859c3cb216532260608c88aab7556c3955569a0ea41b488e55678b3e168c64955658e624e8aab1c3a52a9955861d4953aaabf544ca86555b876e556aaaec3611bf2363aaadc84f10ae37261838dc8aab3114c253849c861f058c18755578cf219dc615555582f6056c75e40dd80860372aa9c2f906a90c0641e877f075e07cc1809254aaa30f5caa7c3bb07d955361e5943eaa971ee4aa4d06d2761551e2568498859341d48368d6f210e039c1644287850e1ec2aa2c38729c90b2633a82c8aa8718a42f75541870a0d52a9fc0e72a7b) (q (ReplayFast.packedGroup 6 0x339e5c6815b152d336e02e92da99af1b249c94cc3817e286201dc5f7007533066608ef30a0e3dca660c5050a063c0226ac4d51d7e134476644d589aa134c7b04cb98b0e170a652c3ef07ce0ef4398492184ca09847a5483984c23fa237ac58b2c810e7e02a81d91a3a51020ecc839073e375c0ec967321c632946d783251bce1bd43758920994b1bcc37d89219bd6189c6ed490b9022419241cc90b073e20e46ed490b887a076241cc839073e36bcb43968503b120e61cf81d9107210f46ed483990720e7c0ec8deb21c60c943748de690730764b39862d0c4e0e7cb3d8dda8d33035c09a451f876e429c9ca439f8d3e0e7c0ec84411abd0e7e1cf81d92ce61a7cb468dcf0c4a374a1cfc51f03b259cc1cf870b07fa1c24309918f0c561a646d9869f0d3a37c46fa88d525ce339a34cc1d921c60c941cf96730c56357c0ec9673073e18d438583fd0e12184c8c786932d21147e0ec839f2ce618ac34f8cbe873f0764b39839f2d1e1a5c65f862519890e7e34e81d92ce604ac34f86970a3e37d46ff8da1073e1a6228fc1d92ce618543128df11b322354673802f230e147a34cc8d50c4e1a64705802f10711a6686b8cee873f095c6d041d983b2550c1cf8d5e8c9f1524b1d439f8d3e0e7a2bec071198507660ec8d548a3f095c092805f25c10e7e0ec8dcb2a86376c28f81d91b96550c6ed83ff0e1616041cf85770ade0864308916b2b1659f228fcde70dd21bd46f5851f1bad07666ac870b0c9e4664b498cf303b21a746f841d9ad2633cc32781d9073a0e2c35e857d016e0a8c34c804721a608d234cc6992d351af6385839d07261a043438631057d15f60ec842109ce1af4485827104de32bc2be8d8c921709640ec457d80de04b42be95908d7b096466b464f8d2e5a4c679869d1bfd15f60ed844483b33544b4983f70e161c24383821903b200fc35e85f71242181c2be846117522434485840b0bde1f0c30a86250c4e1a3c3278e0b0db61cfa2bec9210c0e1af42fb81d9007e053cb49857d2d12132ca43840d2b161f346d78765194a110c65c4ca580c25a5a2bec14f0ade1c1c2be84f91981248635e81d9029e5a4c2b787070afa248430884f9194a1a64660cde709ae2ed43298ba2994b376c6fb846109ae2e8a490c6bd0bee076401f96930e161c244908ddb08c2243420587c30d1e42346fa918f2ced248634d86bdad261c2c38386bd2af6377a35ec6bd2d2a07640a786bd290e5a4c2108447088a33cc67546bd83b25a4c35e89210d3e336c66085fb09ae33cc6f88ceb194933ce38587072af5336e2318ba309ae380469190d91bed248638487072cf11af60ec814f2d2615bc2be84f90c22562c35e854f1242336c36f8559176e128c5d64cdb8dbe2e92666c6df17592486308870b0e0e19a46f8926f1f391af638587070d2619a47018db51bfe1cc4378925924ee3e720ecd6930ade15f435e930903b213c46ac892108c615645d384a9174124866ac86bd261215f42b781d909e25a4c3838921199a156434c87311bf533364908ccd25de183434f8df0999b4c24660892119b623546664cdb9b6a1bdc6f84cc19c022354679492189964c24490844319b6329446a85fb1c01329666d88d51982018401a91ff0256519a490c6070e161c24383821908c224342a785590bde2e9431386df0e6238420ecc1d91ab100ee01d968283b31af498496930e161c1c652846108c6076430389210cd233ae303870b0e1208647008ceb0bde18ac3128d9d21ae37fa675c911088613446f649218c0e4c2438587090e0e086466d88d51c0233042fd8061006a04ac045875f21ea10346518dff0c4a17bc35b892099b7181c38587070cd233aa0ecc46308c24c240ec8ccd261223546da96711be1333666d8cf30dee339a0ecc421064607642224ca58d7a5a4c5d18ccd194a0c8c0ec4ca5ad261c1c5d486b70d7a5a4c38393090e1632946fb86992af63802691ce0709122e82652c90d0e161c241c983990432181c6524ccdad262434210870b0e120e4c1cc8219088a181c9788ca58bde18acb4546bdad26348c6668ca50d7a2e8c3838ba92b1645d2652cd23199a5a4c2b7857d09f2521c3088d2d194a349a666c46108c634a446a8ccc9a5b153c5d2926f0dbe34c2652c70b0e0e1a643348d288d7b5a4c69186bd0e121c1c3668d2308421c2c384838b073208641988237002e011c02685ef194a112466692e70c4a34b235ec38b0ade1c1c1cc857d0c1a1844a518d291a5e13e42308ba317521af45c4569b84e23302b4cc48f0f655a5e0e0808c82fb53fc0be56958c225a52977c05125dd5a5638487072612521c36656938b0215bc23e88d508f5374e34b8dd2ad1b550cb4656919c161ba470355438432181caa155d98e161c241ff95d88f9f1f3c2124239865608e228fc7090a3d5a3e34f8cb88a3f18cc28f86e6ab171c2438383252b155a36b39862f1bea1a5c6ed53e78b4e4f9ab45c62706a5550e385870907fe550a914d22923fd5a2638487070d995a1e37b8de6ad0b184c38487072d01049e017812701155a0e233840aad0313a4366567f87160e4c38383e70e6559f66f586f11b5d59ee34a8de2acf318443665677a3e63662b3ac5d30dcd59ce385870904320ff430985eeace31bdc700423b8c460934032908f047559061de9640acdf0a2c112566d868a) (ReplayFast.packedGroup 6 0xffc00b85eb05fa15744e986d30d76059471a8f711dfe247411b8cdb1e5a3e9c12883471e7d272e6eb89cb122138461d2954b2a99373e36f90c719f122367da82571c7d0fce1f9888d224a1cc44ebc3bd27a50fce4888535029e275c4e9816312f60de49f7895f0aae027c1f989db03ba365c25d86df03064f3a4ebc55d1221272e0b1855d13a525fe20083fd0cce035c87346218c420912488c5e10bb20ffc1fe897f122126962d695c4922322340a785d90bd60ff46eb826902c6274c27b89110d9d266e04f81e692ff027c31e844a92230ff420186a38b1e13ca1c0ce1107021a8a45dc2f306e60cc21c0c5350b0e163c2c6856f0ae21004272803b119226d44f28381117616ec4078811103641d43c087bf1b1e25fc488918912c924461df803b1222266caa888f72292272a488c3a9078e0f841ae93c09177279425189ca91630bcc1b983d306a10e0601d89b50bce176400b83fd004a038c3388947019235f47428e970f0211841c048299afa1afe87885ba8d47275c014801702f23b4429a8e110b1626ec2c888b10e1a0ff44d285bb2022204440985fb09ae35043c0875311761f246c788290d7e1a8c6e789110c76568a4ddc9d302b6230a4d2c4a3137522c64d2815b116126ee45a815b1375275e1fe8f650052005c0bc803b13ae135c7684ebf879e44da708cd6d1ad6428a703d55921fe1dfa127c24f2cbd380e430887d229221c26fdc4b10b71376e1e9954e9b9741b48614db38e52368689a85b28ca319444f0c03b139623dc4f086df1f023e8c2468d909b3b12b47564d998b5214a26aad2f7219232ea49ac6530caa24d26a8ccc11ded353e132824d1fad34c62d4852a9a5f0f5c9874d278e0e1cca4e2c3d522f1270600f9224935b00ec4f245f98bf259ba11dc28b047526a61ee9422907f010441f49a18076272a4a0c63d088924361ee820a910319dc7be485b8b1250ba3dbc15b1d891bf66d08cf08d1b585c6be451786ea57d21c0c8110b75032e10a82170701029e3db93948077029c01d80cb13a61bf428b870d27a2274c2ec85eb09ae1b347bf4423899e1eca065c5170196062e6ab8d591be23e0a065c0a70052005c06583ff07fa111c04f8179088a1bf428b8f771a4e22ec2f083ff1d863d9c0e281b91e8e3bd494483451ef63cd42fb806d0c4615048f68d828197062c6ed80a7019626920c5c5eb0e1a029c2ec86cd0dfa349c35b8f8a8197542444040a7814e15646aa40a7807600a400f8017004a029c2b4856f0ae216344d686fd0316213c01d85e70bc217642f580cb12be108c34688c3107a211c848875711e235f488e894081974bdc4e240a78076029c69880cb109e15742a788c313b64d1c36f897b27aa4cf44c9473f87721cf6179837319ed108e2f385e10bb217ac34688470eae35f46c784228d1b179c2f085d90bd6450c8548423928246244bd40cb87fa100c6cc40a78196029a1f9c5a31389032e01d854f0ab2032a053c03b1aaa029c065cdcb13b5029e2c980a7234623c2053c1ad287500ee28b80a7019600ec1fe88110f0241f46bc9395016e193423f40cb8dfa032c408818b8f0241f46bc84672729032e28b80a78b7616e42c9859b0b2a165c1ff840311ce27042a48d2e8077145c39f885b0dfa145c1f983fd101e204440990ff0fee1e0483e8d9d0efa1d4c6788d7924aa4e544d2803f007617ec6d987c30f8e14d42ae854f0ed61ad445889a902a216540c589a10846032c05280a7121a126c24e87b306e21a342848702831733c40a88d7910b60fcc05c873d024a062ca45890c9a5f571445a473f8b72164c39f49af8d6e58fa37ec5170df91cfe1ff84030b7616e49c185490b3626a445895c511c51bf61fe8f568ca317842f586e68a2f194437e85171bf634ba28bc5170dfa1cfc4d746fd8a2e37b41fe873f0dfa274c6a88f651a9e37c62df85bd21451bf66f685170dfa15646e3884f138a276c2f083ff0bd60ff437386df100612248054dcb8b3a271239fc70d0bb217ac26586cd0e7d36be3c187f309b51cfe1fe86b71ec11bf62a985570a9e230ca4689d28a2f37b429a85170946371c4088dcb0aae153c4dd948d1169145e6f68517102220bc37e8e028dc30ee41f645178f0241f41fe85168ca337b41fe8daf1be234bc4d78e0310221e0483e85179af24e5405b864d08fe36d2211c0bb0ca21cf439f818b08461b8428b4e038a6a16dc6e585970a9e26ea697cded0ab2376c4d249af93a626bc2c68d2e9be336bc6ce8811105e1bf66fd8ded0a6a523437e8557118616dc2cb88b48dfb1adc6f6853507fe0ff46e58df113b6112431c86df0df9372e6e585b69bf737b42af8ddb291a22c26fbc3cb07c137c6aaf948d1bae027c4614ded87fa0ffc2228deb8bc2176431e4ddb8b1234ba6ebc88d04d225ea6e9c4651eb9373e1b889109b97165c2ca89c09b8f0edc3c0907d26f235e26dac4a9095e26826d9c78120fa371c6784d999b3213c26d7c46308c24aea6d0d0cf272936763c0907d19e2135c92a4d5587fa100c2c38d551b3313cc6c6c6b3029e4a126aac3fd0806595a698c3fd08061e0483e8cf124aa053c35984f89a5f10041fe942f08fa34b63268d29816e4aea693c4d109a64a12207c4d7081d348e021913e8d0700fc2ff82610d06103a679c33f248d33be3208645058933ae2e985dd0cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x41b49eb488787b606641ba92e290fb0414a1248798dbe21c62cf84bb0b66203c83687f70e4e5a642884861818239ba425c6b710951d8e2a4836f02c9179e25a85ba8bc30d7401d45d9820a0f748864403874a0d841f0418b87ba4d420b2cce510361efc01dc3a91bed005e0b284031bda110ca2380170076062c39987071be2358c3498d5c8807005c39c803ba88e17842ec863d00763e92200ce2b07ff3d1c0e08ec287fb099c3b1438184c633120b2c3ff07fa17842ec863d089100ee34a8f98802f179c1c081650806272c2dc880f20da100400b803b11ee365c66a8964802f179c1c081650806272c2dc880f21fe41b400b8401288e25fc43088e31b2e23648d880e72772239a430c5e70702059420189cb0b72203c43085e70702059466a840090c341b48b590108bcf005c20083810bce0592201c01708020e040b284030bcf36d44bf84a91341100e00b838102ca16642dc880f20da365ca2385e10bb218f42f38955120219dc31d8f92804b1cc4aa840178702059400b840310f2009420094470b3216e4407906d21fe365c43891b101ce4ee443e4403802e100c1c08165004a07a401d88930e0e164485185990b5a16e443e888729e6203a201c381002e21f40b293c710c100961c08e1102c9007e1be81f4802f1004a2383ff003e0094201810d002e46c467d8d532282358a201c1e9002f0e040b2801722ea38442018707114a0e040b28599080222d42a489bb2c5625b48c48954914b0e040b285991c2216e42dacdcb101d100e1c081650b32384400b9175119226842a485b5101e41b486040179382005c1c0816522ea272c20185491c0616da44cc3d31f59100e44c93bd1149005e8ba84031382005c36c83d700522522410c80f20da46ba014c3732255005e014801f002e009441049498702059425a9645101e20448368781129246be2cc8d9688071b6436f8402a34715247dc49c188020eec1c0944707aa09dc88d89c103d20fb41f3873123331c1c67949c1a88e10044e091b0a31f12d48c3c3cf2cd145d6b1c8400a2370f5486d4e03901e41d48368401288e007c012810d2362380c88d88e71c1e255288dd49f25ee23626fdc5991bf5433e1be90d0a0b32044b22503b8cee200a7e5c3b31a993eb61b992e29de73bcc7dd826d1c753bce13082631ca137fe1e88cd89bd752c440849479f5a0984132824d1f95250629e941e84eb0f3c13a4939aad2446a200c40112720e040b29447095222022f3c3d7288e0414162927105860e1c1a283e68803179c20080b70bc217641ff83fd128214d41c08165076607d43c0881119c9100620083fd08fa251c23f4d61aa824f4a4f0c5490b6d19461308f228bcf176400b86510bce08d479145e79bd61944a2385e713c240dc14586771271278634d85e79bd6179c2ec866d0ca240d4a2389358d2a40ea42dc2611c9919461c08db502c917ae3a88712872707641458f228703511c2f385d91bda0e0439785bf0b7a0e4c335885b126a35848518dff0d2e377a1c9c6510776511c6f683810b7a16fc39780251de6193404190a3072659fc2f596611c1a0d1486d45eb9bda511c2f085eb0aa62782779d0cf10b6366c33890a28ca30eec6f683810b7a16fc39785e70bb2433c06b86690ce237c40f486508ce30e7477946519bda154c1c094470e5e19421c0d1750b12162c2c385d90bd61b346f685691bb654842f385d90ce224d41c09058a2eb45d48bcc3d327e945d6a2385e10bd6171c2d485ab13c31b9c4f0517381ae11f28b5c6790cee25528a0c49711ce2554074887ca27f58147915135897605749ee50e78ff6427a867c01f0006428c1c5839d214f076414e50a187960dbcb0d42b987760ae283bc1052a79404684396230e55260e1bb9256917f260c24c453387720752201c3ff080622fc2d681ad0a653f7e2cc8cfc9faf46bcaa74fb98d7e363a7dac2651e453dc60739070921b04144864f61ab36421a79fc387068a0afa742c0b7026926d623184611ce5251e2f385d91d0a19b249ac935128e195c4da479b8f36020a796cf572c0e3dea77fd5cf10213bce0ec829e9daf0f4489b42b9938a0ae492b4ed387660a340fa4e9783b20e741c5829e9d0b16443354e3f875636da71ad61520ee513a464c03b1191384625484b510f9259601d89649baf45041f04cdfab9a204266dc4a30b71279604f813693b715244dd483984ca20e24a4cd8f1291274e86288109397165c2cd88e6937716d48788d8e935b3f241268fde9327163427c4835906a1c124bdc4a508a64d0a4afc6bb2141250e0f987810f7637da48ec6bb1d991fd6a8687f509b924461b38f1e88db1294236416582ca264c174891c91e31354762416582ca257c169891c82cb176400b933d046e24744bd83af02ca23c44f286b92152210c42387ad0eae0c440fb8943016e45ca478c97b123a0d9c2ec8017046e178438383bd0c7a18ec47892571f72088c4a148f18c760594014801706ee0b7c0bb89431da6349413b824d19e63b5a461c3cb1c2107561b9929e82cb059446181d502b225ea0eac165029e26ec0ea89ac91770ee445d43f387820cc20eac3fd08061b242c784f882cb272c1f98993122214d40a78165013e07740c185570aba276c4e984bb033223c41e486df19bd05960b2837512f5059648881db03aa272c08b81b30bb2) (q (ReplayFast.packedGroup 6 0x4d5a754d09507c139ee1d48de69bf30ea46fc4e499ade532c8434e018a8616da6f3c59b07c2586c3dc80b720ea07fc073813293c3166c4f04da399e2351e0a7907e9a1f150495349ad843608741ee8fbe929b166439549278a8a16da453c927114e22da493c15b02b225ba48bc3b51e392416482892505c62532482c2cd05ae24ba1c9c3d307251b4615682ab1d5119ae35c88da87272414383838b28ae245c99e85db120a1c1c2f4866b0da21a741c946d18bb617b438386cf0aee15bc70086d12175245e99e85db0bda241438386cf0bd224ac3358e010d3a379a482c905077a245c1b983e6922f241400a8023003a087410f83bd0742000c07185710106193439285830bb617b436984112bcd24162ed85ed120a392448b8927135a0ee41f28d0f0d9e3f246a394671dde0564a3a4d479f9251cc32a8eba9a1f392448b89ad07723f2449389050bb6086c2f6821903b61b3c6879469217613dc22091629a1f176c2f686cf002a08640118e7b013e036a4d6c927120a087410f83a104320a2c6a34927a67a245c72485db0436005410e801d0bda087c4d683a10006521c367812d057e249c4958da30552343a4d6c5db0bda0f94367892b135a23e27e4c015004e075c0bb49ad843608644d649178bc6176c7e4863d0436086448b4fc99f92086410d89470bc6176c31e4ebb84323aec4be4fc9920a195448f4e7b851a0a2c73d4e49920a3924a2083b9288e3f2275dc1591d753f262ed821b0bda0864367888d11f20a2c7e454478436086449594690516390412b8fb69d770a2c75d544187da3926482821d043e39241d08219043632a46a3828b11f139261f28e490432086c12750bba88e1ae4a204e49923e195447c488d9c9222327dfc105057d2416041890521753ebe7d782591f7d2416482948b8bc6176c10d82190c7a458a482c8f907720e8c482891f29161e2442486b922a9522e2f485db043207d43358f28a90f005400e802301b6000aa42c21d043e0eecae095f907414e6633383c32b813926131824d1c91229e0b188a684bf086c00e8027043e52840d842538b124e62128c25f04a63ce41288f26938f0f2c3dc906d21a2271a953c5a103124a9aa3ac65512f924ae49586b9128951ce45386b9118951a648286b9123d519e32a88c49e530a341448f28a88f25f435d89d4a8831adc4b74f339e3e093479952c7894a4e6a824c6c9258d400631492329fe341247f886eb2001412637686f3209126be2a189ae9dff0df477f543b896a12a44fa542f895212bc5715407858a3eb415f53d1acca204248bc94711f119c61798cc50e1207643388917065d4f3e0e48cf0a7870f5c9fa4ced99da07f29e0c2f306ea0cc29dcc0c12c354e4e7a98f490dde3d2a9a8c5ab22d5381e703899ca687062429f940ea61f0f7408282048f17527c3c58d5290f314dc43c41a5898e069429652e78a7e3382970c3cb06de1e1e9d887870075121e24384890e8e213c39352dbacc2476c6955225a80e489466c494984ee252296cc277221a252615f90b512920a724a1c3a912854ade27a947509e14ace83a905e9b970f2c6afc3a52ab935260ec86711a92372c1328d5e802f16ac899801704114a9e1e4929fa95607f271ac36f075638d284ec78120fa427293bd075229149ae1d4836f1bf337e46a65247879633423fac1630fe936260c48d88a44b1fcc3c7429785220a5c1d05221806604aca4251ef813a025c01551ed84ae47a28f2c03500be51a28edc0a90096005a320c62d21ee19040c045f180b617c28cec6410c5e17ba178cf811d46048471b413f827e0bc43bb818ea2eb213c42a87810f2645d28cdc83d108e41d43ab917583fe210667888411af145ae2c485c6a28f06540ce89a0a283013c704841f0c1e1c92840c643015a116a00bc017210144ae00b9220a24f005cb125111802e57a2860c01725b1428e00b919aa0c7005ca5b477b802e1dea816c01723c9404e00b9126a023005c8f74ccb802e332a30bc0170c2d3eb600b9472922f005c48b41ab802e06aa74ec01722211b1e00b86c69d23005c9e142a5802e0a92743c01724d53a0e00b919c9c23005c8a34181802e06022f7c0170bdd00ae00b802a9c0b1cc4892421182420842701c051256d17ae2cc85ea9be300cc02e808c9bdb048c07d4ddfa19233e26bacd750caa194c5e74d75989a195c5ec4cb383b235d46598261195535d60ec826304da35d26e5c70b0e0e36d630086688f8b180433541279b161f140934d7380be35ca6c2c1d904ca09c46554d638e121c1c307968087270e4c6ef4cb183b20e742c0838b0ade1c1c23e8cb0995f09341318cae870307641c08d849abb19dc33c8c289aa712ac8314cfb87920ea474e81f499cf12fc2a684f099cb056c0f84cc5802e0f6413b82f323124a340f6962729ee00acae18e049397015468c92cb25652706337860b08f9268600b80cf2bb925fe7788e29036a3af24b6cd3b02ed25964b28a9906c62a5a4b2c36906de2e1a4aac15919cd239eaf788e69293005c30694729203005c30b800291ef004c8ed446783ce0cec0ef446591ee119474384611d0511962328467201923de8168e9108c6404a473cc7718f614ec56f48e391c638bc12b8f3891c709c412c8e2691b30d8c0b248c986ea4b3a45ad0610076053c95348a58a1e3da2449cce5101e) (ReplayFast.packedGroup 6 0xd540d18b048eb72e7c5d881f507961d6a6a3c1951d0d33fe1ec8277057e4434384870b21a6539a41cc8391e450bee1ec838505f20bec74892d899cf0f6413b82bf048e1c1c1e18ce71d2207aca994ce787861c1c1ec82772c4e44bc96c4671877e19c266bc09f03c933261b185da8a0314043a349dd8792166c2a485b7281e20443c089dd19570ea42ed49dd836e41824eac3d9072a0beca0349b78b3e58b214bc1d9052d26c62a89048932f16649eb498983b2380a4afc16312bd25f60f49380881f00fc2074977871a54d24b8c05f246125be0ec92f892d3076496f496180be47b22bec0450af906962d681a492a70eec940402987a600a24a8c58719cd25161e08cd68d8b164436242298bfe08a249ec603237108062d38200914f0e3c453493b83b24b12497c473210124ae3039528924b086caec49158cbe3732487c1d91ae124160ec8caa91e707646bf48e98e0e4c5246dc3d92b2d1c3e1d6870e91af0764a304039807236a23ccc2670f312346b3992b4918b180466448ab83b23752453c39d20211ac617d86b0911f4c241504869aa4a1ee2368c4b50bdb4e0c2f1d3cd101d176e6eb85b6843f49dc407401d8786199c9c4401590d2087410f85e3002a0eecae0864d0106176c00e85e885531b4475a82a91fb9176e2ed8961114e0b6444745db843a086414dc3bb053a02dcae0864d257500562f18869043a086414d95c10542419c1e180b7002a176c46889968bb7005405b85db078e0d8cb0d45db91a2258214dc5e30bb60a6a2f4c7072b01176e16b82e911fd0a6e32688690bb602dc2f4829b0c9a020c10e821f0e0e23122f4d2bb132d176e434821d04320a74434864d0786265c1df89692abe26249ca88470eae33c40a78d8f115617b42f485db0cd117b62ed85ed0d9e3782468d5131af1229e1dd88a6918b00741d045e38bd2178c10d821d07b21a041604869872624bc47c825f059e21a44928393125e23e44d683a911a2086c1b68e49289d22de10d821d05820afc33a8f70914f17a42ed821d04320a7448795c0912b16ac2af85c2803b0f6c00e4023894a3df200ec38307b217a42f18681043600740118115112a178679e85e0912b1b5410e821912a6225446b9087120a213c9cc829d2b821f6c4a880b70c9a11b244fc55f0b91225633b895290b309341328fd88dab1c1c1e99485072519ae2cd8e0f096a1d622f0ce9b05563a82146c3af1339097eaf582e705ba24ba107c3c11b79009e2c591a6802b25a400a84cb04be25dc4be820f0436087c14683db0bc251cc0cc835b0db24914013864f8f7241b4b0545e184be25dc327897c851b0054265825f12ee25f410785e104be25dc00a84cb12fa083c33583c90519178637686f9248d083e42c820f250a4cdc41e8847109241d43ef87bf2c6625c401388db0792166c4f081ff20be018c09e919a804f086c10f83db035a17841a8401584be00544bb897d12de150cb1d4015804e00540bf90bb0bb617b436a957f06c60ea44ea83cb1d51097e00a802704be245444a854d02f2227c453854d2176176c2f686cd1d99227e45b891504be22542a6893b0bb617b43668027002a05e410f8219113e0cd245bc91504be22542a6893b06ba23141e588f2912b225445b88e912560f7c4ee838320dd24ee2ed8015004e17b410c8179247124ae45b891504be176c00a80270bda24aa474c8b7122a097c2ed8015004e17b4474892b8d9e05dc83f90bb230123a645b889526ad22de44a891504be23141b788e9116e51242c384bf079616a41d483e128a21ee245bc25f122a2254462836f11d20efc45b894491d323142ed8015004e17b4367817712fa41fc0ac90bb1db922de1c58389122a23141b7825f079616a467f8df9136227542c484bf2882161244ac35d122a097c2ed8015004e17b4495825f122a0d741d489b711d2231444a83c9289e56dc75487bb116e1acc6d148f39bf22752474c3cb04be24ec1d4835d07c21ee44db86d90b5223a425f8d0711e624f418f832120fd23a61d483e10f7241d46fc89150bb6086c00a80270bda087c10c81790d9a23a419a94e307064dea4dbd42d04bd24ee12f893b07960d741d483e11d521eec359878120fa33c40a7907f26d20ea41f087b920da26dc2d193d492770f2c49d49c78d66351a49dc35d0752271c1f0489f877e0c7c190907f05c6227ca46893a92571b3c0bb907f114e250a48ac25f122a0dd41ae892b21760ea48ea89d51d520f141e4942311d147561d491d512fa5434187878106fe4c028eac3a91d52557c1e283c92846236a495c55523a9245648a825f0aaa176c2f686cf0bc6176c31e8826851b0ea410c83e11d52147cb0d87bb051a55d44955451a34e341c4794da38f02368a48ac9150706086cafa825ea6af0efc4ee5181914e4a12837c21b043a2414a2882c093bb087c10c832f1b1a0cb249ec3cb0752087c10c8ea92302250a3c3c5ab0411097e1e585ed0bc61b9c10d821f0f0e0d741b1835706a6060c12f838307b6245446d8971276241bca714915843e08649ab4787879624543c389dc922b0f2c1d4821f0432519c75489430d661ae40a78971066a0efc48a82db1279519e1e58786a88f16248d35441802a009c20894c72ca20ca40bb4e498f7241d48368e48a6af0cb40b99448a12b43bcb194fc98aa6172275dccb90b0e))) (q (ReplayFast.packedGroup 6 0x10ec7b940a39e02018c0198f631ace24ec79785ff000a3b3c210803d011f110c7c6403d998220ea01ccd6712763cbc0028ecf068a3d4c0198f6308863e3413092be800b086c0198d671ad2001427e80391c6e110c039804508763e3467483d9198205040e7857d1a7a0d2c01582a5041609f42b98569074225b48ee914e80733e040198f631ace021401a80391e02017401e8f2f25e226249848f5300f23e9c0dd82f10bf602243af90f50816016e23084631f3a235473b403d84c600147c080391e0201740198f63006a13f401e8ea309ce3e8c0958ca30ee63dca01ec0331ec600d4315812101161d7c87a948f25123e7201cc00509fa18ac03e8039220e3dca01ccd6700fa262479783451ea609b40a080331ec63e0401a808504361084030812707fa39dc178804b0116111c3af81d110c900167c080331ec600149788f2f0bfe01041a28f01007238dc22181d71f1a10ec7b9806b007a3a8c24584250fa243d4206871b099648347d3403d89ce1a5c7d140399f0200cc7b1800525e23cbc2ff8041068a3c0402e803d1d46098c01c812b0116361c73b875f050602a4025810a807b00cc7b18f81068a3c0402e80850bfe01040738121026e098c2f88d870ebe0a0c14590f51f3a102c50f845d091a023c7d14005807a38dc7a9821b00663d8c6b380a31ee610dc0408f8d1f02262413681c71e5e016c669812b1cee4bec8ed804b0eba3c040f2877500ba00140c7405b80663d8c9748fa70bfe38dc0e38f811d460bc402d92fb1b0e04ec3af8283099643d4a478f9d23ce3eaa051c03d1c6e01847a98d6704da028c03c84e713123e8c797861b24423e02051cf53007a38dc1368ea31c6e01840198f63006a3e04178848b0f9e022a01ec21b00e6011467482a7007a05042be843b0056045c07f8f811ee6028c75180670916487c212403d80e633a415383d91ace24ec79780451ea6086c0198f631e020d5417c802b014610ec7c08f7300d600f475180a91cee0984669403d891610943e9876f1bd900ce6bf8f970066110471b40339afe3e5c3cb803d1afe3e5c0198f2f25e23d4c6b3805304223c044b48f4104b610f47c681c70432047c75191db1cee4c9498c411f80663cbc6bf8f971ace00f402982111e0225a47a0843d1f1a4bc47a9825b038e206408f931b0f49084601e8d7f1f2e10f47c680331e5e4bc47a981c7010a060c0f282110a5e33041368aa0842335fc2198f9681bf1be47d340339afe3e5c3cb82631afe3e5c21e8f8d00c2108401980df1e8208447808cc1037a02343af875d2242459491b84250c363e8c1128ea309163e02112c2bb11f617e47ce421181be3d0410d803d1afe3e5c21e8f8d00c2099c22e8033010a014c0a0834500fa3d4c015946301461d7c3ae876922421db47c0854b1d460bc4245821101f6173416682248a97086c8ed8e771c2e4bca133c5cf007a35fc7cb843d1f1a014c2198f73103e3e9c1338f530c0a3e0420f84cb068a3c042978cc104c606f40308df1174a1d743b091650ffe1094251854a84cf17f40199463060a099c988468b81be3cba2e7c0df1e81121630992ee807b368c3cb8f81007a3a8c0338ecf0246122c2108d67088210f471b8f8d0062173c0e18f4101121d7c3ae912122ca109c21285cd198201f41a2896f1ea63cbc13092d4807b3b3c01e807700de01ec03c8f011c6e3dcc7a0803104ae1a2c242403d890a10cc7b9803d1e5e110471b8d6712de3d0476781c30062095c02f9325011900f601e8f80890b10f47c6403d81be3d04767803d088210cc71b8f7304c604ac65184e71f45037e2428e3701be3dcc7c0869f08763e5a242c4851f2e35cc7b185ff00be09347c0812b19fe47946c38fa308ba1184141808f1f39121606f8f730d36121434a8f9d054e1fac7d14d739b46037c3cbc4331ee5121602f824d090a42343cb40df9ae6037c71b4d739f0200cc6d1862300da093486b812b1f4635cc312875f0eba448484685f904823a9c7ce4da39f2e35fe34f8f8081bf037c7c04797806617cc3ae879701160b9411240df81be1a7c7cb40df849a464c7518da31cee010c902812d0f2e1f0c06f8d7e9b4709346698d7f88823d8a67fc12b1ae646344b043fd824e0ff473b91db1d9d241e2ba857322964cb4a63471d8c06180438e475b864a4b4209dc0352451001601a813b000a21943af808c8ce30d1419c814c85f707ac7489626852b0f64a1a8277057e091c67f910d0ce20bec33a8ce7052a589c1d083bb0eb64d54a9e9425120e2a945cf92e11771241e4838a99152e240c5514907920e2e1c5c88b8f079614fc89b49079b96363c5ce8907173535c66c78907a1e24b9a481c3cb0b32556a3adc3d9286a09dc15f824705f633fc14a962707420e8c886867119ce1d6c4818b112a762c0a481c3d9286a09dc15f824705f633fc14a962707420e8c88686710cea339c1e48d711afe240c48385a70e56475c97288550efe1ee441e81f30f2600ec65d813d1ade06dc03191749aff0d8c434c869289d35c65c994d72ac51d6e1ec943504ee0afc12382fb19fe0a54b1383a1077644343388ce7160a2e7ca938b86852b09dc1ec943519ce443433a82bf048e33fc05b82fb1d2207ac1d083a307761d6c14a8d792aea1dfc4278d710b4654942cc8b0926aa2eba6b8c3d92a4a1c9c39586d90796) (q (ReplayFast.packedGroup 6 0x21ae2d183f707f219dcaa340a787ea0fe425980a68fdb21ac3f6898690df030423547ed87f60fdc1fc85a30cee12b43f6486ba786144c47284ad2786144c68b864d0e5e21ac4708ca105ca234a435c5a312dd17162ac85c490af0fec1fb83f910ae168c33b87ed8fda126242bc3f507f22724053899e8f2b066c4c645138f2a25b4397898910ae21d44d689810a26261c33b908520e6475c42780e703061e0443588ad013e367c09881df126202dc0a783b303dd21ae3ca896d0e5e215c2c5949b0146263242bc85713121e544d68513133e21ec6cf82e3126d14661fd83f70dbe146242bc3f90cee0fdc2d3908510a61d5425080f710ae1efc4c487950b161c1c28982e30b8615e4450886f10d6558c8c4887291431e542c580a30cee421417183f907ee169c42987550942039c4d6851313ca215c3df88550f260f444da8d9f134222824c4c3d107f226240758677095a4dca651c67726e526d64578cd9134d26b64d685a90f2a162c28985c2935b26b42d389bf27961f1c42749ad8b4e0fdc1fc84a5210a19dc9bf49a186de00ea4c4c7950a260bb44c389718e5e17224b7c3fb07f2030497a496d8a26172241dc3fb07f220ea4b0c84f2761247e1d5944e921341d43c987b910aa513c37993d4916f16242e04865917a14e445c47958f2a21942d383fb07f21ecc3a3883d109e22dc92a48ff93460edc47cc3fb07f223a63d994a49197027c0ef48b78dd633e2432c8b7139120ee93181fc8f2b20ec43289df0a261e5245bc5a507f60fe445b47958b5227242e18f770b1212944d9411d87f60fe42b387950f1207fc08e81f483c7027c0f14865907621942d383fb07f249644df88b78f5221548424865916e0fec1fc8865014616242d387a91346211c9cb48b7939e21962d38800814f194c053485987564cdc376944e8f3f1d1c3cf45138a6a154c2af8513117a20ee2d083fb07ee1b7c43185108a27154c2ac88590fe220ec29a85a10a26218e8758851279520ee41d89ce90b315642a988590b4a16844df48598ff214d41fd83f90a26273c969883b8a6a0fd41fd815b09b520061fa83fb07f21adc9ae88008a270fec1fb81890a251e7e3fc879e903316b49d04817877246523ffcd4f1f5d1fae14788aa8fa7152456c43f385e60fca3e7cdfb0f9b43c414647c787f20fec3a3479f8dbe14423cec3b71a891e5e2c6928524aa053c42392d724cd1dee32d828a844b162c392421b843608923bac5ab0edb133410442678082099a3b5c3cb075658ec1f086f30df24d9cb0547698b3216e23b2c3cf095619fc89c46bf99ea151435f47618a0e140c782475d84fa02d23a2cf6f0a063e2238dc0d725711b5608282c28d8f04b4a26468b84ca089a00ac01519cd0bee00a82fa8c8300548ed461b802a47ba2fcc015228d17de00a919c8be300543204017802a005a2f7c01525b5173e00a8cc48b9b00544d0459d802a44aa2a5c015224d14b600a911089d70054b0144cd802a418a244c0150ef5118600a902c87fb005447441ab802a06aa1c9c0151d390d6600a86c68697005474842a5802a0a92178c015102d0a6e00a8e10830300540c0428b802a17ba015c01500550a2614b823484cf1e742ff92bc84bf4804390424180aa1d6a00ad48b002908e61318e4a843b095c72042198b16225200ac21d0432005411c421d802a0e4a10cc219043a1b54484421d84be232a10cc91f1196087410c825f0482242212fc01511f20b2c47f83d9116d0056141801484830a6c1c9423991f2242412f82cb10c626b447f4225936a39b210dcf2d136a374a108c8591e61074625a9666838f1b7c002413b997620f483693d882574d9c9e541278e763e7a090c4bf0a9a14b208fc3dd0bd1042e71c82571e85037e2c887248147154c8e9408f8dbe4ec42a09362811b08ac860405d80fe441a02dc063014a1d12002c0051b4500f638a84ea80730be49fd40338bca19b2002c0051e821a2c01c8e37011e00cc76792f1007900ce7c094530c4a3e8c01c8e3708763dcc0028f4100663d8c24490070fa243d402d928a807b3d4c98480de807300147a0803d00723cbc303896122d23e8a01ec0051e821a2c3d283590f4643d40028f41007a3d4c0198f6325e23b3c6a08fa729f625c473b403d800a3d0402f80331ec600d412d80391e5e00f43d187a521ea0d643ea8da7011a3e340d981c103763b3c7808141086e1e7c7b98fa7232e401c2fd859d081647fc22984cd21cd00f60028f4104b600cc7b18035007a1f0c3e687651b4e3e3421b92a51ee500f601c8f2f000a3d0412d805f00663d8c01a805d1ee610dc7c691f71f023e9c05185cd0bee090401e8f9c814700cc7b1840b1b0611842318ecf1f3a08e473b405d800a3d0412d91f2807b0a9c0028f4111f6515201cc5cf000b00e402e803d1ea638dc0028ecf00663d8c3cc8f2f0113181ca4a405d9f0204ac71b403d807238dc1a28f0100ba00cc7b1803d000a3b3c01f80890ebe43d46a096291f4d00f601c8e37000a3b3c0e081b51ea60d14780403980663d8c0028ecf007e359c49d8f2f007200f47518e771f0200cc7b18463051251bc3b587c71b1500f62738fa30d2e3e0201cc0331ec6359c49d8f2f0bfe01cc67483d9000a3b3c021803909ce0ac40968ccb087602847b98443032a3e34780806b007900e675180390146) (ReplayFast.packedGroup 6 0x1ea442383f50f1223d41db87c71af249549bc814f0d6637844704519804e16641fd83f9286620442dc87a9108e1e34427929b210e35bc67c848d13921bac92a451389b20fdc013859907f60fe4a1988110b724a6c3c6884f1302342447590871ade123470089b889b3136401383fb07f2166494d853507ea1e24a198811117258cc45e84bf0a260df40f9814f298e22cc66d88ae8a27136401383fb07f2166494d9433102258cc45e88b90b7214d43c6884f0e56225c43d88b289b3009c2cc83fb07f2152494d43f7804e16641fd83f925360fdc26c854911590fde1fb84d9004e16641fd83f9286620442dc878d109e237c8438d6f091a261a26fc53503c10fde01383fb07f2166494d853507ea1e24a1987bb0332137c98788b507ed137e01383fb07f250cc40884d910ea354c4c344d9804e16641fd83f928664a6c3dd884f07520f2cb0586f307c10fde4a78513130d0fd601383fb07f216642b34027804e255c01383f51322246c1b683f70f7200ea1fbc3fb07f21eca1fac3f907f6009c3f788c107ee342447785a70f52215426f883d07ea27442a883771a2205cc4bc90a913c60ef48268d9712b90fde26c802713b21fbc46083f70a3214d40c1809f06ee07923f7c02709be1dfc6c789608fcb0dcca6947c787f60fe442b44d9804e222c01384d90f8e1f9443589c289b3009c4ab43f5804e1364460815b07ea0fec26f87ef0a8e136a26fc02707f60fe44ac44d987a6009c26c90bd12f1136601386bb02c6137c26c87ef11de231c68489d8933323e410546438c8643da4c6c6eb0e21137e1fa83fb02c6137a26cc3f507f6136498f498b8a0e402a106c5ad0356083249bc4112ca211f244bc8970b321ca436c893723c1262629e89de9173152445c48eb8a8623aa4c0c53d13011fe61fd83f926be1fe24c0c543139d1fe61e887f89173150c45c496f93a616da4b6c4a3137d258e3aa885325ed258699e897892b31ecc4abc5a3138524de0d681a1112d24c62cb849a91ff12a42d948f991a603f401548e587ba118410248d382025082466d09521511fee36f87fa918f0fec1fc859f0f651fee1b487008f3f053c45d451987f60fe42cf87fb0a310fde1fd83f707f2167c3cf44d987f61362448c72f194113661fc84d8910b421c43dc48d1add1f863f087891af9217622a828a90af4a0c678483ba0fa1e0467889c724a904862d4812090031b2485647f99076141c67c451387f60fe43fc44d98b4e1eca053c4a50931009e05383df094213642d586d70a26273c013858b112a469c45e853510f5009e05383df0942144c26c8027137d144e05383df0a261ccc2e4853510b9144e26c85ab0dae029c1ef84a10b16225442b885c89b3029c28982e9119912862a980a3236e1722013c0270b5624341fb83f90b4613644b192f70cfe214c3aa84a101ce451226cc0270b561b5c486942d0b46029c1e583fb07f21e544ac8d55139d009e28980271002217a013c88509b2144c013889091431064a184027910a009c053888509b22284a2389b2914303048509387118d21761e5885c9123217c0138890910b029c29a85530ab2157c1e5885d139e21ec45e487f8d761fd243dc3f507f6056c6d7922a90bb0fec1fb885c90cb1b7ca5793b090bb1b7c9d8859f295d136640084d890af1504432479788221e5c35991912ca21934694914a90030bb405347958e8e2582270c3cb07560dbcaa583e089b3144c42f85ab09b21b5c43f44d9814e0fec1fc8cbb107a1ecc2d1887a814f136427093c3014e1e5444885ab0dae21fc45085390a8e2214684885c8f2b13842d584d90dae1e5440085a30b3e26e44df85471a1222ca400c4d909c24f0c69580e70b5624343ca85352792215c1db880090af0fe4469479589c216ac26c86d7121a34ac073966103064f0c1fc87950aa64f2442b88d392c627244d9867f10e70f3c437c4a526e5215e26c84e1278659840c185ab121a1b5c3ca88570b4622844dc4857876e13842d585532792200636b83fb07f21ecc47f883d1b6d1e561fd83f90f2a22844ab89b90ff34bdc2d1935e8f2b0fec1fb83f910dd138628984e111ea1364053885f07ea0fec40088eb0d6e4da445088430a6a151c3f9889709be027c0a7816303ce0de446e44e18a2613641fa83fb07ee162c39786f50146171c2e486b311da164c36f85350ab2157c28888eb112e1fe43f884e089b3029c43a851311be4d544a783fb07f213644cc858b014626342cf935f271d136605388750a26237c2d586d713160fd41fd8857115a157c04f86b726d2210c3f984df029e13640ef85390f29215e28988df0b561b5c4c5815b07ea0fec2a3936922de136a3f6c6b30e2619348c844a78f0246d2053c5130fda129c05388f52cc2060c42b851311ea16ac1fd83f707f216249e480a30a6a21be4ef859f0ff626da42bc7ed094e029c4d984b310ad029e1db886f0b5621cc46993c911f2168c053899e91a714d4450c3f507f64da435b917090e721bc2d586d72cc2060c43980a7134521ce36b83f70b124f240518535139e26dc2cf87c70ff121be28983fb07f220044759369107a1ecc2d188e49003144c1fd83f90dae49642c988ed11ca1ea436f88552185129e3f68999130e168c1fa83fb07f21ecc3ec88011302129c43748018a26237c2d585890b861b5c29a88011315)))) (q (q (ReplayFast.packedGroup 6 0xabc32980c1272a21143ee8dd115d91da600b8ac305b20aba00bc0170ed119f692781b080a3527c5f940178252220c33e8017055e36b402888b9163d0146a7c87e5268e2cf200bc5ab055e4f2436b88dd0a6a59840c18d2b020e07a41ea8dad095a356447692851d864f3c359801702f601441ae919e91db05640ad8c5723122fe246fc3d5077609dc903925691bb523464748b9903a237a33ec883055e04a445c81110d0e35743f6867d291a2d8245cc1e90b560f5c69596611c1a004405786871aba359440b91c51d9605640ad86d718ad086e10d8f2c91070abc46e88ed117253e41e888832616237a476c1e92a1236b49a38beb18920eec8c48d4917492376157812911da4ef445c81e90b560f5c69592510d0e35747068d651cea02bc060881711b923b6a848c22917354245a947698ed204a243dc7330b8d1da6157876918ce523463a87ed8ab21e5a3b4d1b50182194c3c287dd1ba231ba33ecea101d203ac6144403888a18cc6f94129825222e216ac67d0e4e187c24c412988060abc09482ed15b904a620182d5055e04a40f4873710f635b447784b50fda23b43b488110f02363c8c4891b8f8e31423f6c87b17c216641db87ed1b1e23d68c48c3e91df0bb48c78c188fdb1e043c48811109237ec2db8c670a6a1fb4af748ed97c20b9c5ba42d585aa100e20188b99172327a463c9632b0522e61578af904d24d1c62e479f8b2e2bb2201c8c708060abc3cf8aed2836354c9e88ab28f3f231c20181290f3e0aba441d40d236a2faa3cfc3d703d21e7c25588ed0b3215241dd88828f3f1e7c47783bb117123be476941b268e2f523cfc3b90f3e09dca6988ab053e34b414e479f91da165ca0d8d532b4e2044b1f87810d661e7c67848ed97e623ae2cc88bc91c341f49d248df9b5a2fca463c2af11be2b0c46382ae91bf1cc425a8533115923769a38c48918f1d9457648b387623c72456c5990b7220443c091871b1e303243dc59903a1100e1578afb080621ec2cc87e513b6317a43dc4ab1929100e1578c350eca3252094c2af10f604a457c8c7b16ca09a462e83c908061ee483a8de5192504a6094887b055e22ccb318aed115a0abc43d88b30252166415787ef13c2203c83a81231add04a6157887b025222b44598599096a07442dc8be1223a203a3f6c7ed0e2122ce1768b48915b21ec16ac2af18fa0b9c5dc412982520abc16a8c191c1e41d44078d5318dd0b56b3182d5185104a61578b4905aa2cba08dccfb023604a4ad9487b855e21ec4568c9f16ca53e464f8bff04d2541c62e48ad916630ca441d0cd22cd21ee15788ad10f6220c57d859b29f22acc93491830d1a507c359864d15ca14d48c88af291070f5444182770b3655a4460c54919c5220e2cd8883117b1524a0f48b9a19a4162457d0cd102122b6157887b115e22b456148af855e21ec457887b186a1a2464a487b8b3221ec546411d86e6047243dd33d10f522d633a911a91672d943448c92915f2784407881120ea41b483e8e0f29c633e485481830db2226460648ada902203c6a98aec9107220c4f0889786e6222ea92880e910730045ea89d313c121ee5b38b3d0a9225ba43ac5470d6e4d249b4486b85e6333a3d7c385199d0c4631d831106ce1eba42fc3db0eea02a489948158cfe128c9be47918b4a19ec07b91490f224b1a2b3c5611f1d0abe15785a314d90fdead28846855f0fdc15789f887ef0fdc5078815270e29da157c3f7141e205453b82af2786297c1d4836f216619dc53642af855e29e440a8a7707ee283c2d59091267a159a42bd36b21de380240aca6d20ca19dc3e384a91022205489c8a5f0f0220941be83cf03ea291405b8a230c761a8432682df21ca28d23fcc4a30cfe57fa3f7c79d0d2257fa3e3c4a90f6b19dcaff47a98b721de640d87bf2ac51dbe1dc82f306e657ea3b3c4a92ccd1c7e03180ef0a271e0483e85128acf27e49a38a528a331ee4407883d07c216dc37c933687ef0fdc522868914d9144e00383b719e207d46db813d006e1d9a08ec3b905e633dc08e43f787ee0abe1578a5e87ef144c53c93850e5e0fdc53b4513910653e451a87e514a613640f1d07529c6078c6b744d98efe20f4769939487f71c7cac343f98e5e4e8a1fbd3c714d90fd666f8d04855f0ba451141e3800e1ae4031934721524a14423813d02be1d5c0c78d7924be1dda08ec78d109e33e407dd4e3004f1b640c1889880171054a1440098aba078a003c0270016002400383fb07f21664a1983f52536213c3c688110b720fdc26c81b30a2614642b390870ff20f446b794e319f212340c186d90f52063c1e98377128a0d543bc897305de1dbc1d787b5023a0abc07d47a987f60fe40139433109e159c3c690870b3220442dc8d6f091a144c28c858f09b20fdc94d853507ea1e244d8896b2c62053c1bb8d108acf144c28c858f09b20fdc01383fb07f2166494d853507ea1e24a1988110ace34244d888dd2c62053c92d8377133623846fd885e8acf146428984d9004e16641fd83f9286620442dc929b0a6a0fd43c4963311da25b44d39307212225cc1d789068a33144c26c83f7004e16641fd83f9286620442dc929b0a6a1ea442383f50f1214642b38d0913120edc3e38d7924aa1c4c9bc814f016e1acc326960f225a58cc4d345678a261364013859907f60fe4a1988110b72) (q (ReplayFast.packedGroup 6 0xc3c5118805055a193c5318cff076e206452c464fac6e0c3c51188050c9e278a511ca232c6e0c3c2d88ce7a6623772511c2ad144628f452d8cc58952461a511d637055a278c65084b5198a3e3c2ab8a22998b150c16c8c16946b2b6440e8a84939f0edc4e74a238b7620443c09187182e307467a8aba93cb12bc8c349e3ac6e0ab44db8f82939f213c89e88549363249c8788cf4843f087c83249a58b1e26c24b9c4a914b5216642c8ce71689216607580ed164d206678e859714b51f06222804908990ab6b1b830f055a35b46ee47a98ad636ea156c7a90a6a0bb43e096371942153c343865f1f4a50b42cc89e50b6e204440d907d0f7e278c42c82ad14911ea63d485b10f820bb418787391f1e1a1c7d28543103224c60b994c89033290c33f8a6a8f530c3c17687c12c6e117417e82831f1e276c2a194bb08221ea4a64480d946a277a3e0c2ed0b621ce43e047f598ae3dda3e0cc571f051ef60b694c68c9f117425f84cb061e0bf414185b10e76193a3d4c32b1eca20fc798464fa97610447b2883f0a9e531c1958f3088d316c44b943f78b2214b2187c3f7061e292c52d864f14ba419440887810fb641f4b18814f2992296422984a32152298c1e1858f28621014234864d2c6e43da327c5970ac71f04a86449b8b2e114c251849a861f1f1c18783f7149e0e9493685630b32282ca2787bb0f7a1e043ef90610b72053ca648c568ac70fdc527830f0a9e12fc2cc8cfd13ea474436c864f14450ff61e585da861f0fdc3e38a6b149e54343c087bb24da0c3ca1f43f78f520fdc2b183fd0fea354c4088781051a58c40a794c90f162d0a3facb450b361fd43c08811139d1fd6146963118c6190e0a794c887fb158c25f83f70f5207a42d683fd0956354c408878120fa0a34b188d8f029e532456b89a5084242a463587070b1e1614228953f22290ff625a81e90f520fdc2b1864318e61c1c25f85ad0b1e16141e1854f0b62468c56c89a523a218cc39c83fc8c8742a467f88470c86318a3e0c781102238022b1c3f70f5216c42b18d5310221e0483e950d198a42a48d68c788ac731b4a868781102227242db86bb0ac61fd21fbc7a9187612ac2cb85b9101e204483a90ff0f020fdc3e08c430e0e163c406854f097e30ec0f485ad0b0a1144a9e81ad01ce24c440c43f78f520fdc61e480da93e2cd21fbc7a9187612ac1fb8c430b2e16e440788110f021f6c211963518711f0667f91b51871108e2cb80c108a6203421187c09a531e043dd95628f5312d4a1687a902360b9c58147a98b321ea2321c75705190fde9b4854307ed0ff632183fc926310844984cffa9763634a644cfb968e543459a4ce781d2305266cc1631285334e2cc95be823f09dc08f4cc5851a58c40b18c64997705ec30c8ed0993354345254c93a30e290a644c1eb295924ce0f2893303c127464e880d10055186630c89f702b2294262bc4a9095e29925dbc44d088e181420f4b65879250fa5b0ca71094629a253cc59b2b6129de3238a6d8162116a52fc543182d06be0d781a70055294e8e18c430d6e30f2522c54913e528d62a18a6b0d12290a511d563149d284e33b92c6941f1a2453849f98ad64b324f2c5990b6e203c408907520fa35bc4f1ca0d140e32ec50949df8a8628324edc5430a9227da4ecc59911651996179835a8cbf491cb158a3c8897199432f828a85e30bc422549d193a200aa4e9cd3721c6112a26ec6b709b9046672f8eaf02323a324e8ce83247d273e25a85b89193068446449c98a8631b24e3c5490a862baa4e1c2f90bd126fe3e38b3893730e3ca2e8e82936f12ac2588c62936b150c5a349a78952282a4d1d4f11415067e2ab802b0c36067a456c4a314b508e611c8fb68f4326cc4b593a312d626cc00b83bd07d60abc4d98017194222b440285b10f42269c4d18dfb230e20445618c2f0f0233924d9c2af12d6005c39789b513660b945ff49b5855e26cc4bc82eb16e925e625a8978936725ac00b872f13660abc1758bb6936725ac4da8983055e25ac00b872f136a4cf413b95710f4226ca4dac96b002e1cbc15789b505b230ca4dad639267a22b625a88ac936726cc56887cf15c926ce8d182eb171d26b62a18dfc915b22b48c38ac2934f32243d080c11347461c61140338bae00ca0bec04502f926865798c9915f10dfe2088559088d0c3e1bf830e933f03ac2d2949f0cee56324c8caf30acd26262a18bf8930f0be41ad47e38fc64b1a4c0c18f066f0cdc00649798b3250624b9c7391f0525b6331865d051519ee33d92c6802f0abc4b180172c7225ae15782ed05d62e6a4b1c2eb05ca2dd24b0d52f25124364315911a92bb0ebc0fa49598bae49724abc55f2791253e0708841908239e2477d0c9210923b62ad8cb891bb0db45c74741882a11fa2e8c7410ba122e62dc90ef2285220e2ae8796908b0ed42cc8856894f37ec25388109083030405f8bea8eb3166c3ac8e0e8f4312d498e47698ca619545f54017855e005c1758bb880a3014458f4017802e0bb4157405b8e1244ba003c00700b51d360038840801b001c006474b800e1d322e8c0070ba11d06003874a8253001c3a0401782520abc00b8add0ed221143d082e515651e863d094f915191e8613b83bb050611741ea81e92cc2495c576833b095a0e840ec8e97053a11e47918dbf05d61e82422c01715ca) (ReplayFast.packedGroup 6 0x60c36c88991f734f1c5e84fb79b1e35f458a4fb58e1a34bc2d8873127464d6c1dc870d0cde3e7c9a38d749f5f55a49d74fab826a04dc02180e29f4f128c5444da18b3236843934fa39b1e2f3a7cbd0f11f9529160d688988edf29142cc93470b6e1dbc5264f8d8ece29945f38deb2c893e065a7876514113dce34387311f493dc62548b4e9a5f34bc7b88abd183e12a4b22880f20da4214a168b289ee30f3c7b8867f22723a1ca174f71879e3a345714f639b1e301a7acc5490a862ac279ec5b10e6214cc2cd85b9102241f49cb8f3c9ea72ce46c78a889e832ce47dc8a889e7b2b1c7dc8c109d9f3b3c22d4f2f8ca6195c55b4f2d8ca6195c5914f21953e058c54b4f05877a3c145408fb9164a0f4ca7086c906e60bcc197864d01060a5a117c34b12da0a8c150827b1d0608bc1454f058b32461c1fa8b129a5f12bc6974ea99afa2aba697cea91a5d3b9e6be8a309a5f1a1c0b885991dce16e42a48d2e9dcf05c42dd88110f02461c4408ee69a5f20443c091871a5d3c061e78a809dcf35f45e14ecf8c920e82450c58f11413aa6a168ecf0a923aa276cc59719b53b3ea1685bb101e41d43438f7d1d9e039c8c38d6f1d693b3e7bb86871efa04dc34a84431ef13ad633b8b2a9d53461c753ca811d3b4f1c55f4df18a862b021d3c9b7074d20561e78814926f163449b42898c1a0a223acc2ed0eb135562518df098af1a746aa4767896a315a345c5970ecd17ce2f9868a902f0f4c40b477587b61dd274dc53b22691e860b887a08d8f01bc363440f8bf6103a6e9d25704ee0f54b1383bb1ba5121e2d1848699db0f2467648718a6e21c26ecce971bb139b61e4940e92ab06cc4aa45cf877e173a493d0f1124d39561e083590e41392e25484af18c539262518ad89c831f1c6044dd5a78e30526e6c3a920c206dca274daf827a001a6d4c27904f6116a006d0fd0019369e2dc881120fa4e5a6cdc59b0b7220443c0880f20ea33946a680c706fa29e40fe8185000d35a631d8b969aaf03245164d2f9afa2a9a696c15b187932ee6db9117258d29de1e7867f1b421caa456c67914811d6616c82e5177d1966532865914610e9e4568a58855b0ebc1d34171855a05c49d182ad02e21f94156817107aa09dc3ac83bb0b6250b4398870724ae55c462b8d5711b633cc07395931e6a35a46d389ff20e6287a511d0d514ee44ec4a449158106366cb1348f1949242a451d488f8cfe293a406cdcd11c51fd668f904283ab19cc6ea4171855a0754684875902221fd4736837702e11fd63ac82ad03aa342440688f085e30bc47e782571ca90bc61368d2c83ab075417887590a9e3e3c2a487f483ab0bc43ac82ad0776075465d47f593da50ec8c3451b8092107a178c759055a0eec2d8888f0e620bc49208da91a5e010c02382a10cce39b2178c88f0b620ab439886870eb232d428d854f07a650b47368ca5215a24541a282f08a3716c4156888f0e621d6474d8cb513b61fd428d8c5714463924b178d2e8a371c1c3ac82ad0b2223c428d8d2e9447315cb008fb51ef11fd63ac87f51c5a09c485696291f0923c62cc85b710423902447c7591d3623c4511854f0b621cc43ac82ad0776238c74e86c52366532431e94e1111e012c8e28dae91e31d6474d89db11e2288e9208e4a91e31d6415685b111c63a8c21e8a2318ae46cc23f80d901a223c47254ea39e6e095c7164e9d98ae288a73bcf7904b23cd2358c6b11ced3a6e50b89e91d230f3c746c6791d0f152489b4e779b16028273ac6791d7d39b662b8e489c970ab43ac8d2f0d0e17847204dd58c3205ec6ea4de59bca1a12724d1871c83524c5014dd5a30a3b323acc2ad1baa4e8c3ac4e3784e2095c7ec4e1784e2098c7e34d7384ee09246b98cf29c2318ac2244e0f9cbe3c540da8ee69c07105422446358dc61b9431a4dfb9b5e18f26f8c597273537b6741829c9bcb09ec9044ddd87a6016a6ebc3bb1fad0c161828ed89bab0ab43ac82770b62375499e95710e6137561568759267a50b46ea85b10e621c1c6eb9593234a35a238cc7190cba4d126ebd1b1057238626eac083058e366e3268d9a833f1aec5b14171a99205c40b5819f003227423acc759285a04426e9c8ab05391d661568d2f05d61d626e6d59122c5193e33b8abe8c6b0cf432742f18a5e18d490d82f08d4712fc3514dbf8a9256d26ddc6012a3136be21586270a5d14762b4851c9b5301cc9e980a09b4f355c12682591e463de430387eb046d368e12e8cb508991d6625a8758911f199c44790ac9b1b1134223860522d1288e71582571e691e2e34a8f7c8eb31e2c3ac8a228f172dfc3c58b009b17012402284f28d6301c403a93a0898b13143584d85895612c462246698546278c3344039834e00e2358c6e30d61360ea9682a29aff3e1412c8f369ae71c242258e968b3b0124b0c451ba9660f5c2d681e904121674058851a9ad309dc1dd93ab21c9359e8e78e1b1c5207147164d658ba63c8212dcf471c56096c79a48f18b3a044226bc8f11f16135c7ac4d5987aa09dc1dd90e513c633bc33449359aaa24d481a4d558d221a6c81b4d4fa6820a82076c0e901da2a226a2cd85197d350676f8e59036a3c42696c2551c95288e8c38b0093c70a8c306829c93b3016c225481996662c944ec8b288c9f4a64145432b9a9a1514b23430fac9e0cac88542adac6e))) (q (ReplayFast.packedGroup 6 0x12c43c08dc71afa28e239fc8191116166429f873d0e7e20a62cc853f1ea616da39fc5b710221e044148d950e7e28e239ec4af11161cf44788c930b3214fc2d9880f21fe41b440887e5137622fc5274c938b3214fc2d9880f20da20443c089bb230e28ec1b9894f1a9a07cc64983f3829e1b241f9473d895e222c39e88f18b3214fc7a985b28e7b166429f85b310220eec39e87e51e811cf62cc853f0b66203c836881120fa3c1439e88f09ea7203c83688110f022cca7a0c9bb219a295a782d38f149123c69c788f09117030c44548f58b32030c445853f1a5e16dc408878111ea40b4af048f58186222c2cc853f0b6e20443c0880f21fe41b469788f5095e461c45f8f050fca3d4a782c5990b6e20443c08a031e0a03046728b2c966726744a7c37d276123d62d884af230e559450195091665222e15789b30f42253a40cc8f510323d042ca853f0b6e204483e880f21fe41b472591af117e3054445810507ea00545ee48bf88a619dc45f90c29e83165429f85b710221e04407906d03d20fd46c78f41121a4c3c99e857711be40ec5e84f418b2a16dc407906d235e4cf479ed03b18112cbe1a481c691eb20640f480c30b322cbc25783f50b72461c5f0881118321e044868d8f0aee23d2597c8190186166425791871a0a20443c081e907ea363c597890d261e4cf42bb88df17a92cbe99e8c0c9033030c2cc88191c9616e4407881120da43fc3c08d7d165e34bc58b8b45235e369c33b8b27169a24b49634b2f9692421463748199032166429f8d2f095e16cc40790ff20da4cf47a08453218619dc94e8498903320641de80c30a9216642db8b2f101e20448268781267a12bc79e91a316793cf688e8faa965f16642db880f20da357489b9087165d20662a480c30b3216dc4088781101e41b499e84af235e206479e8d8f16793cf6408907d101e4f1c88e8fd890333cf440c4fd997e6450c64a4fcf90aa128c9c54fab9b1e35f41b98bd49a5f0f449a14b2f879e2cba3b7c6df2c55030e69780c30ede2b5c4c6c7c715c51dae1d583cb0b3258ec3b585190f7641b483e898d2c1534be3b1876f1a5e05c40618a5917b6506c6314f8d81ce0a52754cd8f187135569e38c629a5f35543b780c3112e34bc40789e09a5f34bc3b785b126621ce47548f8d07b20f442cc907503fe039c7ec827d1f553e361ec82771fb13aa61e8876f0b621ce42cc8d2f018627844078811103641d4836907d0f7e44740fe8cf903061b647da92cf06ba00ec635909b17b5225e3b18b428edf1dbc0618599112e05c44f98aad188b12d4a0c48978ede34bc83b80c3150e4f1c571476f9a5e225c061876f20ee05c47c68599096a16e44088781101e41b483b817121861b64a0c8a451f451dbe0618d2f112e41dc2cc876f19fa29a452687071d5123064f090ef2135225e69780c311823dc480885490b3233f42db88971889230669780c30b32230482c85331f9d23062d8873120b240d45a796450cee204446091390f022c641be8fcb03e62d44831c14f0d9222ea82cc5490b76203c83a906d29c633e40c190590db2226282cd0852093468c62241e3a152078c41e501187a21524743848d1bf923062cc90111181410e6c78a4ca06f363c59b4deb9bd616ea53cc3d114f140d68d18b36a02316643f2911d1f9f33f459b4fa7a21a0d2c1e190d51291337e2cb8cdf19b53aa60f4953d035a205c15888b09b2b363c51540c3a85a030a6aac5ad121a34ba45cc8111db1069e1d58f1c81873aa40d380c310472a143e38a8881873aa40d388b902e2279c53f80c30cae208a45cc1a71d5234bc45c8d55034e3aa453f86570192208e54484af0b3219dc6ca87d90fb641b44088823218616cc37786a09aab09dc1de84af0b320f546aa85b30a6a56ec9c29257097e163c7d390e5053e53ec3924fa78b1e193438a808309ea13c42f484191011355600a87e501ce355433b8a88917334bc0d38ea9152216647d385b911722044b328a7e9d5340440d38fcf101e20443c0906d210a3aa2808c1a71f9e203c88e8d2e9f9f166ca1785b890c353c451841a79f9e069c0b888110f022184808902d9afa0bac57f501190c2069c0b88a0120170b7c4ff4861a01612c40d3817101c22182805c8110f02203c83681a702e24214773500787b246527eec0c914013f666b5923b1f693f1e25184b11dcd3ede3e38b1a9b3703fc081802a925b039c00a488ba72e31ca0d3cfc7034e222c7e788110f02577c1b78fb6911734bc1ec8fc7034e16c408b873913c23ed41798fd9100a206c3df88110f02203c83682a711160d746be803b125a2f7c25790851b353f664078fd906ba4b927ecc81b0f7e204483e87812bfa35f4a27939717c93f3e2cc8d049f8f34bc0d38fc69aab203c40890ff0f0235547a94fc78b621ce42d893311ad646247da4fb78a9216642db88110f020594aef4fb586f63d543f1c96506ca4722198d3c717e1069e7da8d2f1f8e16641ea87e31f9e0ef42a485b71022204c3c087531afa3edc1b982f30a922bfc1b8863b2b461c1436c86b325c653ac19894e9034e163c0bc4fcf87ea2c8a3f1c3d5077609dc3f28fcf002a039c08182fb0bd2016c17c822f0492446c33a854919fa16dc3f18b389faf43fc9634fcf99fa2d027e3cd2f07aa2784407881120ea41b4ab4878129c633e413b8d8f1afa) (q (ReplayFast.packedGroup 6 0x52e250858b1e0a16f42ac82770f363d4c38a87070786284c4f18439026e04e40818773016e034c46a814b11c658241e28a9912ca586a4f1c27713c61e6c7a98449013602541ec814b84ee0f0c38385e91446443407f8719029600aa511d0d5144616140a584c89ea71e6c13b83c30e0e1c9480394fc9e0b1e6c13b83c30b161c1c5098f0513c63d0438a88269e830f0c39294e129f93c162228df307b2447a703c6971f2535664a8834a86330c64a7e4a9b8786198c301872493c70f0ca2d914113c5284e803837a93870bb454c495184ee0f644e1425f84be2276343864f1f49097e14a858b113a097a451c4a5096627d244ecf830d2e1a7c7d286251f31097e13b8d6b078643dc383896d07b2097a439cadb02c62b22414c44f0c52111a3ecc96506ce47223d6c30d152a0ba455d450b95760bb44f6430d85ae0b4c54c4295852a0c343984405819235f43c287dd08da2bba14ac30d15ce2bf432994d1061a449414a9551151e2bf457394f90a150c3614a8405061a19bc3d68aad0fb20b944f947d98caa4e5441e87d9059a2af23ecd06d26aa20a454347ad852a1014186866f0fb2194c3d64829a10e1a5c7bd47d98ca64e5c34692bb018e20f4423907520da1d5c67887d9154e4bdc55747d9913a045c153935514fe538c6b790851b5d1eb60708e73018203244f5430d861a1eb44f982eb15351eb6202830d0fb21eb4414950913ce0edcb30959d0b3e06b41574829aa1227b23ecc7ad0fb21012327c6790c9d1f66a84850a8f5b101418687ad24ae245413b83d50ca60eeca8492bb13ce02dcb3090e510520a723d6d4f908090c36202830d0f5a2af41698a9a8f5b4d54a7c8a86861b101418687ad272e20f483690ff0fb24e3c97b8a8915da06b4b3047d9950234ac55f80e70b46284a3d6c405061a045c285c5a70ca60edc9cb92bb2b3a20f442380c7114641d4836875729c635bc84284cf9b5e33c2186c65301060eec1ea827726aa495c1ae94f9076e4e5c95d8843016e1eb48728dd3053a2a0c11082970d720c32202c405156e0b7c552440595d210144fe84cf152234ac07384b315e259542d1845326e60df470344cf95d23d4c4fe440595d2101454893551a562bc4b2a8ac701ce11ae2298872880b2ba47828ae91e82101215cc2b9236110161ea82772ad21f643bf83bb209a169c5748af12caa114c842907323ae213c42980e70e8e1d548d88d590932434c86a80b70a16501c0f8895d08d62bec14f8ad5080a133c192895115ed3d4e4cf8af09e8312945784f05958e1e44578474d827a1d3248fc35d123d324e40e8af099170b8c5564295852a2b841748aa4852b0a546498c8b15ad324e64983ab05da36dc41e906d29e227d214ac29515be2b5c9cb868d107a2aac8368f05150a4d54a168abb271e2b72782d06d223a422455d4295852a3aa61748a9a852b0eac1e586531b6e0b8c41e884710920b5c174906d0eae1efca7883e106ba0a5495d81f3018e3aa214acabf26aa041414a8ab49d5341d408b8ea92a4a2a22754ca811146538c6d78d6e9a5f060c0904c9385da27ca645d50913e107260c481c91b1d319e25a8a3e984705640ad8c46804f308c013832f25ce203c83686df132e430c6314c23804e0cbc0618c8b18cd009e6118c93004e0cbc69792e7101e41b48d78ea9065e1f9451f82eb16f93aa6973880f20da20443c090430dbe12d486190489a5f0ef4973880f102241b43c091af267a34ba6cac58f0d9253aa697cf63209a2cbc9874c2381860cbc2cc854919fa16dc624880f20da46bc3f28c2299270cbc6498d2f25ce203c408906d0f0246bc81b87e51651324e19785990186324a5f5c4a90cee225e36f8da0804f030c197802717d64b9c407906d102214fc6ca88970ec631aa44bd07d0f0207a48d7909b112e3aa46098bdb05e646241df81d911e1365619780c3004e2fac97388110f0236546c7933d18993656973881120fa1e04407906d0b621cc4aa891af21362f049f58fa299171f1c6414beb99162fac6ca8c6697d7320c25490650d16461c4088beb2cca308a44bc3cb2b0a1a4489b4027865e009c69792e7101e20448368781235e40dc59487e5112d009e2cc832f01862d4c4ee802718cd371e2cc877f0f021e2483688111092421ca8b85b89b2b1dac6454ce598264bdc6314c9396a6009e1e8854919fa3344a07802718912cce0259620839305640e443e9870e0fa23acc759292126ee1718b128acb12bc2b283f493230134665497d86e64a5a47ac5b11321159632b856491e341f43c0937491170da4525482986760a5a40cc27d200d1fc61df8277214e25f239fd07d07561c4c2ed864d06ba584a197c763065d1cf63e38bd08acf1f1c62a445f8e7220142b3432f88be030c40c832f12d614fc2cc85b7101e20448368781166635f4516465f917e30ea26dc8cd1839117e0618819065e25ac2cc853f0b6216dc407906d10221e04998845f166607a429f8d8f07b61b7c52590990cbd117e2cc896b0a7e16dc4088781101e41b46978b33140d0cbe40c873f0e7a222c29f85990b6e20443c08fc711161cf447a88290b3214fc2db88110f020ef4383853f0b3226ec6be8a2b06e60bcc6de845f14661b24a70832f0c8a422a22fc7f10f0214fc25d815b19ca50cc22f84da8e7f206439e888b0a7e16642db88110e7e) (ReplayFast.packedGroup 6 0x30ac36f85410c7636e2235cae7285a133cab38d97075e213c3c0815903ee02dc169940b08d52b9e86e8c0f167e0f3c57350dd899e363c3bf906d21ba2cc41e794bca1bb133c6c7877f20da555c8434fb5899e06cc7da4da99b52161285ed089109e1e046c74c4b83ca0c9c0ef419d833a06541a544cf899e42f462550d7864a329285ec1972177199c06b82a1215a4ac4855c3f10271312e0cb84cf07864f4c0114ae798962b9c6294f418b1e3d02267c197235a133a06ac0d5027142761e5926aa13353640ee509587a21b7c6c45049ac3a038c1c992ec82d70be40b593b4a06b526401d4d299a525432816cc890b993f5e0ac8ebc9e570f6c469909d04093c168e592ab025d37a694783450da911aeaab8b83174e11ac5d7402986e60bccaf8863d292a189c0144db9a6c6430a435c5a31fad065e824902d032e2f8c1eb8bf51b720ddc43e86770d0e21ac7a7952316ed36e60cb902d20922f8c1de8db9209a41dc9878b2f17fd36e60cb902d156a2f241e7942d17fe42645bb41979e0a4cf478283c1205a1c1c6dc81b3032e16444c7865b1b7a509443e8de89b7340b484a810520923c1456f953d18f631c433b87391e561b7c2a0880522a236e2795cc7b15be1ce42a088050ac2412a782cf0513ae40b4782887d20693c16782902d1e56429e082930f035242760d185cd02693cae84e8f050b2240b4343942d1e562b4c6078c5d17220f3c84cc37120df18ec0474f2b877a4f8caab8f2b044641ba782d02d213a0f5c1de81e9213241344868105261e15a44bb834522fa1b5478293e32b1e1a0284ed04918820dec8398b9ca06b4124840502da05a41245f183bd27a640d2816d0a7206a412484e93ef2059429e81a89d7209231045ce822320922e7431d87391e624ccc7cc50a18aba464284ed03513ae4252839c22306ce18ecacf5035a06a2c848399049267a2f8a839cab517ae562484383af02b2213c42a87810f2607bc6b780b7281540d681a82df161d40d681a933d20e60b7c5c85073a13a0b7c1d683d102b22ebc8689073109e039c3c08e8503dd3c167828ba6a13b0b7c551509985be41ba81ad0492069425682490949f6b1ce47da5095859a306a845c54113413c1678282df175d09fe13f90dc931f0f044c74131813e04c24c0c155130141be1668b829a1f0dbc68743f78cc20fda82ccb31200e2cfa5aed21706b52d2e04f927492b71b7c9b2938e8a43077429081e68f6300ac1c988a08db70f6c667413fa0da1ec467c86db027d065e0cb8c6905d22e9a267c19718d2008c2678b5510fa0b5c61244cf832e31a41718bed05ae416461241978046065c2678c7f076e256c5a5947d2b3a21f460d495b832e133c63f83b70ca6520c7b044cf832e008c267895b10fa2da471f8b5d1079256e0cb895b1c7e20f483694f105ae30aa4adc2d7186d133e0cb84cf12b641bc71f911d107941be1748bba899f065c267495b8e6e19bc8df8f9e899f0ea42d383cb022e0b5c61b895b0ca638fc95d8f61107a211c063867720ea1d5ca7184cf03fd065e011906f206a42040cb8b4b07a20054073886f18e142065ce82d3183541be01190490e0e40dc0cb906f06ba4164587835f0b9e2cfa837c197054e045c7d382e9161d419e38a91d896bb41b4a788b5ca06b40d45f14fa78b4e0ea41e5803b21661eec33b80cb1f4d416600a80e720e60ba45d7504985c60ba45bb4fa78b4e0ea41e5803b2c3633b44a187b9018e04f483a800703fd19eea1591308b4b024c0154197a61e0f740828193032e3e9a0b7c5a501ee19ea0b4c16902de00aa821c58f075e0f0cb1881f5029e02dc27a8715216940de17482d71705085e25d853910fd085610a82170f6140d6171902d85be2e72470c8e1109d03b60768abf01d62a0228ac59f0dbe1454876936a9e030f447804fc788a619fc7e347e7a1861f9c96350118cee3d827ecc59f0dbe500428a4fc78dbe4d827d5c58b0e5e171a7d1c59f0b462bb27cad09b15d1137625d84dc91d312ec474422b845600aa437c4530cee21ba7c9c0c908d93d8e33c8f609ea70b5c1668aaa95cf19e422984a501ee4dca51ac6df1585231e2c384f49147228c55d4795876e4272079d38f01e5101625d8794852b4bac9ea402380462b9c51a829513f610144638ac51ea62a3c1348ad3285a2be436f8aef2186213c3c0828c9ea70f5413b826915a655a43bf828c918f008c14a89fb15ce231c577440580460a544fd82e515690a5614a802315ce10145778f05156a3aa47a9440580460a5451a83bd15ce2a3c2028ab51ea60f5492b8277273e46642b8879b153652527a9cac505a62a8a782c657019235f49a7846c880b195c2024ea9820a005251ac02315be0ba4551489d85e60cd2011c29500462594397889c92cb1cbc9c240238046259456b8aab0cae35f406487850fba11b456c496585c60ba4549488185c60bb44f5414b85c629fa079d4e31ade04f407989808047052c0118abd05ae2b5a011c14b11022aec33c868700462b62451c68915b12206343888105ae2afa440c4a51101097e51a89f08297052c7548ad682970a5412f858b029612844d988a3153618f431381c6914709dc1e18707122a284c4518f791e8e09bc8c489649ab33de41378f46944700148558f8b0dde3e520a5c58b02962a6ca4a91692ad5278e09c82fb1ab1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce41e085910e461c8432d835906ea068437283570c6e14ba094c0fb0b3616dc4088781101e41d427e81b31baa504482f82e900c64184aea813d006e02940c7877711fa04a23a8c1710eb116ee41f8b2681f703ec22fc32b164a4f1c60441a7983a1d4484d8bbe81f70cac0d38ea7004e117c2cd854901f5117e2d8845f0e6214ca22fc5490b3216dc408878108be2cb440086c9162622ec1d9936c88bf35341be8eb51d0d03ee2db83d10b36203c83a906d01f61ca20d3c32b08be16ec3d680c32156009c5618ac7157a16540d347ad8b7643bc3d680d7077e16ec5938abb183a2784408907d05e620d492a8cf711e24e54359832329bd20d655d85bb183a523460b47ad8b761eb449389ba8f5b2c9c55d8bbf118230722ddc5bb018642ac0138ac315020f247da45bb8b76200485686b3106a1eb44ee883f85d22c0241ac83f15762dec2cc85b706e218ec41a45bb8b6242942dd88eb1126249e4ee888e91d72c9c55d8c1711d6166c49345bb907e16ec4078811103641d43c087bf11d626ec82f8dcd111d23ae55d8bbf1f96305a449c4a91655223e1718aa6907f15246f8445f8b620cac99887590f420efc0b8828308be1cec47a8d6b0a16132c013845d08223d9441f8f3105a20bcc35f83a1078a4d0a35fc291051e11fa22fc5b10f421afc0b8845e8d7f13f487e432b9126223c1958ccf180a342460686df0a7a30242f3c67709523682195c88f11260cac2f38ab9181212a4b22880f20da223c449832b0bce302433b8803285a30322f3c3f30bce0ee41eb85b128ae0f5c2d88e410d7e2a5416f8aa68d7f0f5c2d88e410d7e0ee4a70880505e60dcc83346bf8d0e0ee42d88549285a158447a82f306e600a483393c48bcf16c42f3873b0d0e1d0c60a45e7957615242d8898f214a16645df8c171f2e16da195c88f06562ae451d84b52c8a203c83685490b32507c5de8f3d0f410cae840888f06560fce0618027157a2b0c257853d0dbe193c6d0432b865627b42cc84b5283216e4553880f0f4241b4327880286570ee419590fd07e61e842f392e71f6a2044179837306fa1e0467b8d4d1492200452145e7a1fa179c40887a107721afc40082f306e633dc1758b848d7f20443c0880f20da1b7c9d8837d1a9a430c61343f387e60cac1dc8a29055e4b9c1d9881105e60dcc3c08cf71f9607cc524906314850fce19583b90bce203c408906d0f021afca068bc705e60dcc9d88cf706fa2f2c1f981f28d7f203c408906d0f0250345e28bc7129e3532195c3b90d7e1c1c0b885ad07ae07a42a4832b145216641d985b705e6204488687811c4a3534521432b83d21afc38385ad07ae0cac8fe8e24865715240b88599283e16dc5e2880f096a2914195906d0db253b235fc1710a921afc5248a290d16290235fc8eb096a16ec4088781281a1afc67f8bc491d723ac5e55081911e224c84050ab95760cbc6095081947a0bac5bd4cc58bbe5412447d135224e331444796391a1244dc33f82cd2101223e89a888f07ae16c489e95510776035c85583e6a27b331489a9127226e166468484a914ee0b3429e8bd4a24f33142cc913d0186009ca178ad1224e2b3289ed135198a223c89e83bb07ae0f9caa885b101ae42ae39891b3215a42acb25513d8b3244dc97b885509520b349c5913b8a922aa289bc2cd17a144d666288930b621a1c61d87390e851ebe3d793d2a24f14f453b488f998a223c89a8893149658e48935135a24e223c6628893226a0f5c1dd92a2a26b1d9461d5127998a449a897c0c1017e2f3a895c68b149d422ea0d8c3a911f223c3b787a0911f331444748bd9f6a2b42447c8bd13de0f3c4478e86917b422c2cc8765117a2f42893c2d9059a28aa845d08b13dd447ea0f8bf0998b333c6624871897614dc4389117890e144288acfb50f41444629b941e9b671b7c6d950d795c6450c5574e41a15a199c86b964a998b3314720510d8b024582720ce9105a62a72449c2d7112639027e7c53d1f9e265a86ec53d112d42065ea8bcf0a7a1b7c86e476f8a7a1dba49bc0b7126d224e16b9081199e030c01390fd11262b0a840cccf210143f62a4853d1585420687e90810ec62b0a87ec3df0b6243f44c790eea1fb0f7c2d8873921de1c1c1e087230cb6512ca9e50ef8ec61dac56350ed8f8e30b2873cd7d156543762518da0999f0f6c1798375199d1d0608088f90b9a1d023cfc5950f3d431613c923ea17712a4520508b8eca2b32840d0812c65224e2ca8892a0b325ac2ca905911254206407906d132d41661ef853d12d5263e2c88667131d40de02191ba9f6b58ccaa4880e9a7734ec8e247018d721c04862882e89b30f349d6428789b2147c143961a9d6f0654aa9485d87b24b923b6c3db0ed9106e23f912d083621726fccf871c62070c7644db980ee44a424a4d3f9d8a3adc0de8e1a985701fc0d844cf802234fa110c09b012a00aa0cbc197044242ec0cb91ad044308840cb846b267a0c2a235c707002a462408182fa861740dc840422f879637e2110c19708d63aa47da846b07aa065c13b82a707861c1c00a810305f6254402d822f049208849cf90588443133c0cb8fb508d60f5413b801502060bec2f482ef078625441a5829d04420da41854ae78366422a235cfb507a6065c26783c315ce50b41f3835d18560f3c2358c5d20de2e42615cc331706) (ReplayFast.packedGroup 6 0x8f430e89db1f49017e01f84090f86423402f943b0bd9017e0c48f0315723d541a492ad068a001471c8f4300be18820bac4cb05fa00b447b817508123c0c76887c9027a06243a442b58b62048c99e82b493b74a3c869823504220bbc3b1497385d20b7c5164123a67a04244ed95af0246039cafb41238b621ce47528f8322ee048c174897295732ae4136826f1c72110c7cc4ab9a2ee3e0a4edc9db2b520b847ac49e185d20b7c555498f88221112498c2e3156523d67ca8aac901b1b1ca6d47639c2e39923a7c0471ccd1a0e71b947e8c5f19dc636454b9da2070471c43259e22143c80f42ef80e6028215ad0a50e6908161328f78836f0ecc0f941258ee618bc1614109931e24c43b184fd05fa1e541ee81e9040a0414083810911ea132c09282091e06152c93c85730ad23d9423081751da213e411f8f55036e50ec7c1423f9ada0bf41908a13064a0ac47988f43049a099a092c9310ec613f44c782fd0f2a081408288f5099609d46b681070b2a07a48c489e108ba10447b2823f099a05d476881251eaa0c8418e83451f523cc47a1824d0e9d04963418f312206011c73c8e39024a09b48af423f9ada04242658107020a0a9c6de84cd056a0ac40168fa51e86102430e87c3211a091411f806d101a40047ba4205840a0bbc4c789310ec6165417e879503d235b4795918913c32ae41db89e09573009ca1785b9102241f44f090d71b6e1a2c55649e1804e2bc43e38ae0840b0bbc498876309fa0bf43ca83dd03d235b4752820b11ea08142b9856923122af41c3827d099a05d420c84f91eca278455c8f9f01c2364c73c4abd857e0b141a78345251e477a55cc41103d235b48c483dd041615a42b98205200e09f4266817509f2278428e4a658d363e62177c98f05de1d8a4f9c4af096a27ca498c5b10e720dcc2d889310e71297e2d88a0f0e71291680b850f1e11283e1b982fd29a61e524c7c37312630bf43ca83b929e91d8e99e88211262263c2d8873b0ec518be15f90d521a618bc45347639f0612a43b149ed820a0f740f48277077e176406b8ff31291278667794c4931f0bf483b8794926f09dc1df94709263208417e879520ee09d23b1cc6f0ec62bb2493c9db1eb2506c4e34821a85a25aa076c0ed265516ee2dd8b628f2b03bc3b780fa8b77426c58e432f8c76529a177c4fd04eb16c439c882081df03ec19585130b7609d498187950b360bbc077845d065e2bec456c4af1b4d03be1778795129e087c3d08117126e32544de80ee85df1e54177845d065e1e4457642ef929e263c6ae8ebe84eb03ec4f2832b01f6144c2dd8795115a249c1bc83b90766166c33c91af04ea475c42782ef03061e049b69098915b0cac07d85bb0f2a253c4568927126e087c49849378b6214d44d087970a922bea498c59b0b6e204483e909b192922b64568927843e2fca456c5b1235e39d4427853513421e0436489372c3d208640288f48f2b0b4c58645bb8b76279407d466b902259aa049c137026a024c2e645bb8a261e542dd80fb0cd60de473a85350cf2475c0c18cd68cd716ec07d88210cd6087c5324835834e07f2410c0fb0b761e5445689311042166c3358835141d22b62dd879501f626944568543104319ac10f8a6a8f2b16ec07d80c3124e208429a8689138e12fc2c691af0f2a213a4d3cdc703e520862cd88210b6d249e06189a71cea249c4c7c801131d269e4d380f71cea249c29a80c3235e263c42784bf0d921e04913814f03e60ecc7488aae934f0f342cd81ff0f2621548d749278a92249a4c7c689138d22b61e695ab1bfa03dc4568ed68b77144c07d832b0b76263a2d2c0990b4916ee2dd89a6939f1c3433c8f728b770de473a85350b75272633f84a9227116ee2dd809f0e9a04dc4ddc64103c9269e7c089311cea463c4ef498f81f60cac74882d314f9260640887810c8607ca4a7c02715c9249e3448af0924705cc2a8932291fb150c5fe48f18a862c72475c135271a04e2460c0271519224e2578f70906b273c84447598caa0ed47b1451381f620d43ac82d7043e31ba077c3cd0b36503c6fe85b700c603bc408907d0a2520fe0138adc8eb303ec41a875911260b5c2cd80fb107e087c63983b70a863c746368cff18c520fe07d83cd0b36045c41f940f1bfa16dc03180ef102241f463989850a27426c289489391260b5c07d489381f620d473a821f0fa626944e4483fa29212a4a0a4835865603ec16b82d316091eb61668b168eef12a45a2445f896a269a07dc0fb08bd1d46031818e8e9b027c09c45e3895e319a094c5e32c6503ee07d930302511cfe29e80168b77155c4cd41a780c61d340f94129865603ec09487770ea2166c0d3876b14be16ec1db8cff1e3a304a0d3c1170b3616dc408907d034e1eb41e4873e8f5b4e5c9b4939524aa304c60b864d0d6642820d3c59b0b6e204483e909b0f021c340d389230756504473681f500c6029428947778ea21ddc29e87598f421d623bbc59b0b6e1d644088375255d1d463b58b26825303ec9818128831f0eccb0f80bb03e600dc4c0412981f604a40c787510a7a30d23a8c53d0a86251461745bb8a7a30620c7c32b025216ec2cd818f07923ed45c0836d1955063e60c85e319c104a619585bb025230741748b84825303ec4d2812914be063c3a881170a8630842578fa70de6594a0c7c5350b62)) (q (ReplayFast.packedGroup 6 0x40823a8c4df284a234c0cc80fd02d60e4c01580990aba077a32bc207020203f41c9819b0aa2232a236c65708d91c4660c87c71851158e5388a49102a29a228bc599185e309c7e78c2089bf137c68485630a2e200417082e716e5145e26f8d090a2e158c51982e314b9137e2b1871109be1d44a0d8c8f0b32250226fc7110eca158c28b813f148629740cc8377284a29acabc94b30cfe05fc26f8ebe8e231d942b187c9100216643888c8f0a7a447a388c3dd027e506c6a98bd310220ebc3c081f3029e06641bb81e10e2214d436c85e690032f7ca0d8c6c8f930f743b285630a2e0abc52e8a6b03321c4436c87af8a7a179a3b2c51707be41623a8cbc50eca2fc22b1c5170ea216642b18599027e0cac1ee88010f92066438886d9100a204c3d780169027166409f85372cb2507c4078bd10fee21c2402c599055e293cb2c90f310e1200609f8d091496422c5e647c9827e25ac525911117991ebe4d983bd07d51d4628b8d29027e1d4417082e716d91d4609f82e314551c8e1b393908e230ddc6b0451790fa0f6c28b83770f5d145ea16887d0e22145c5fc8c2f059631d228bc51711860caa365c59928460f141c6819b040e250c655814f0a6a4fec36581de8e2321f4195866baa1a1e0433546cb813223e232dc87d065518862548a4e8a330ddc65245178b3250b428b83cf0cf21cac42a87df059a196c47f8bdc8a2f305c60a8c19095221e2187c3f7061d13e68649368827f0bf409f879488130f347da413f88120b8c09f44098ea204fc20484f90ed62c8a09fc409007204fc27c93ef162e145c3658b4c8a2f1c8c01c4409827e00e44008517128a0dd417183a90792166c17e803902e6132c0d984090b6e14d491786b30a321c4431087c910791466b198c0088130ea44078811103641d43c087bf20be146420495e48a330f242cd87690a311d4601c813f0e474fbc3914517900200e409f93ef0b36251428b85b90b6e1d4429a87971c95200601c8923027d1f263b492b28c4300e40b987810f121eec42495e5266e0d743104769a0ea07fc10a81a68ea358cc63e474997ca28b48da8bda8e4758dc402435183ce077429a95e2865f1da4600418f945a20745ee413f8b3213e40c78351163a04fc1e08707007223c4700880f102641b43a983750c064f04359832f163e265c9f78b16865f23241978afe8cb72f7c29b8be08a434f1c5ee4351831e14841a8853d131114862cd85b70a2f203c3a8803886a304fc01c83c10e0e0bcc1ba860311925364290418f85c613e40c780390e9213e40c7813f007216642db880f10221fdc3c08d7d06a24fbc5a34351807213e42cc83d906ea0bcc1e085b127de1ce45a187230b22196c72a824906a2145c0c194031691063e171818f00724fbc3e1d3c718d9063e2a1803903660f447da818e8ea30bcc1ba885c831f166c2db88110f020ecc6fe940f00c6032c0c7413f89f204fc3a88b1d09f21f0a3a8c751027e1dac1db859b00724fbc42b8bde8ea304fc01c93ef17ca0f24afe859b11fa176c204c36d16f104fe3a8876b00724fbc3a8813f09f210223a8c13f09f200e49f78b4d05b62c42365c68b168904fe365813f0766166c2db88110f0241f47698712827f1b2c01c93ef027e1d4463c413f8b3616dc40887812c3e0ecc407907505fa00e40d983c92822417c142806320da4ec409f475180724fbc2cd85b710221e04407906d20ea06cc4ca83d129c635bc9d887508d971b2c27c95b90d9613e401c854327de1dac5a346cb8d961f2436583b30b36215c3b5868b18d91f262a182e318f11f0e59183b7047e215a3ded3c714d51e669e394e3000e35ba3a4d3ef13691b2e9f780388c431acc917461d818202fc58c460385e64f6c2a781688b5f1bc47a3454f83da206227cc3dd00720bcc0cc888706ea4f6c747824928464244a128573020e05a40ee814d11ca011c8fa833289db0b8c16f8a1a807300e417e879509ca16c423587e50e6a1f9467344e585fa1e5401c85b109ca1f9499889152311139601c817105fa1e542d88a0f266246246b580390b621cec272880115e6356a272c73b10021582261c3d9048e1992204cb17108a2d1a13ac4a915e108fe2cb8b1a83e34f1c639416d876e269a0a5c14b1509049e3c68781036d04268328b58807300e40b68027021207c4b19881120fa19bc2d888f51e5e4cf409341f1804e030c4608ae515662bec2cd891682db00e4061933d04e9017e06190e7129d00e652f805f05fa1e541fb93eb061e00e429a816d09861ef20b6cf592b520b6c6df403994be3e0c7c7803908861a7c7cc403985fa1e5402f81370272297c71c8f8f07ee0c3c00993eb1ad6045c2d880390ac2132c2c68411098605b47b28ed109f21b2c11f82351eaa1e647984039816e00e40a7859903e1101e414844f0c7a180c300919083e350740f843f784fa03fc22b80cf01690c3e11081370272040c2e642b59e6e35fc751824d26523c92133c0e7265d08f62e985d507ed048e82e868080bf048c26582fd056a201402f85350a7a005c25f94bb082253247b2830f064e3cc47aa826104cd017e15a805f1f1d05d68bd959480bf042422e8123056a153c402801708223d9417e879527d656bc0ba8d6b1ada132c15385b10b5e017c768816d09da13947d484570bf600ac2038059048e1f0c7a1908d048a) (q (ReplayFast.packedGroup 6 0x2c2a24fc49f16822cf459d8595135e12a459c44ab93ae002224fc117055911a636f85e716710ff630486ce847f2c8c58c823f1e390eb613282631cb50e9ea92883c860316641fe42ff8b2a14f466442db9682088c58842cb87065512143d21906b507c63358c78824f30f41e889ac81772cd45a3955f1699002605d800901ce07c40938e4b14f10a16a86955f0f02242c639412783e202ec00480e7027e055414284a917ba35bc3c681270f02053c0b1961f074e31b2142c1f10012039c53c41f1817603942cc813f162e1ddc1fa85b9168620443c08cfb2c3e07c40db411b87a2328a05dc285050e166c00480e7079207fc83a87b9023602ec09f943f14550a1614380bb0b36002407383c903fe41d43dc95e50f1a1e0483095d5075204fc16d828505fe330a143c2870177002405d859b01ce081e1e481ff28220ea42cd8908821312a45e840bb8012039408480bb040e2c6407284ab1625081e0728109001202ec26f82cb0a4102ee07280ff020602ec58c8b1b1db2206c3df82068177039405d813f093e032433588c30ed62d445a98b57072605ac450802a817704fc05d90f108d1081e072813f2ac62c520b5c19502d504260728fb701ca04fc103859907960424a1f87bb0f024184aea950d029e02dc254830116b1063e2cd84b10f9900260728009075a16642b1818f278e311452d4563962e2d14a0d8a06875b0024143811b05c6204a143c0e5027e117c10385990b72204440d87810f7e4184aea83ad050d148e9e38a308a432c4c66f8b2a801b0ea41e5800c89bf2ca41658b1889571fe458d449fabaa1e043dd88112ac611a659b8ed9167104262dc881110361efc084421f962a2cdc3468b4082131e04aea83ad20c102ee58a8d7d166d002608480bb001211a45df821f17b911a608480bb00120b346ea42ad8b3616dc73a813c821302ec00481090a42166c1fa8d5483e302dc0a7830082130ab405d8009021214d4234879703e111a62c685350b621ce404f8411089e20a438e863c827b203c83a94e310221e041d981b72c3e031409e42ad80120ab405d413d827a0642156c59b0b6e20443c0880f054e045c09f8155075e2574b18803702a6064683a83d1042a1e620aad3c7187502ee004810901ca2c5c05d819116861f840aa4191968a41944088781036e053c29e94c9169102ee0728009021202ec59380e50f5902ee0728b17022e16642db88110f02587c05d8b45054e06cc2d885e70e721b7c5a4855103423ac40c88f188013002415682e305ae4f1c5e1400d86c6379a004c2ad0212003417183a90b3610b44078811103641d43c087bf20be4184a278183001110b6682906517cd0036156800d02120fdc29a82e30a7a4f1c5f98167813e1044a648447085a0e4a006c109055a166c2db88110f020f24a0781832822132c0d982e3001a0e942ed906100130d740a78008801b018c09f892920c2575401b813d02ce029400643a7816e0c062ae9514855b0b8c143c0e51f6d04c63bf878120ea41b440888850b710426098810901ca0a1c1808b46850f150c09f8287055a0c0660b821f18d90ab62cd85b710221e0409f950d01f6087c61d4155962e2d0c0648564826304240aa813f187a31b483288110f0204c20aac5430212039409f82870b3616dc408878102aa30f4098c95d016e04c20aac109027e0394143859b0b6e20443c0880f20ea0a9c08b950d179a259c0db961f02aa05843cc410982120ab418082e30cd60ba45b94301860204fc171854317a50c061d483c90b3632aca0785b706ba060c40887810ee207ca084c30101ca11a41d3866b021111a609f854316750c06072830101ca0e9c234449b8cd62d1a143cb35050e1e0440885990eee16ca234c5b70b2e19ac5ac43a790221e04a8682e316390ab629a80e508d20ab42cc85b7101e204483a906d0f020e9c14390871ade1234a868c6c874f41b483a813f166a421c6b7848d18750ab629a88d90a6a0394180859b0b6e20443c082ac860304fc10342ad9d0a5752143d50d168d081e1718b148323018c0c84057883213dc9a5805683374b7488540e58ea22014072819b1a12038415789b31081066e26f88050ea225ac2d6819b23c603942918207050e12ac25889b705c22f9a143c6d90b3216e466988110f0250643a4420781ca137c402875112d6148c09f82ad0b5a066c8f186d9040e2d841d383cb2c16213c836907d0e2619642518a2f149a0c1c1808286840f039426f88050ea225ac291813f055a16b40cd91e30db2154425f852b0842166410380e7284626a41e285630e52213c429907d0eaa1c4c32c849f0cfe126c51f452389be20143a8852312d50396072875107ae201468489b32202005a072c4df0ea2201409f896b040e03943d88551097e16b40cd852b00f6043ca5d84570152443c89640e58aa212fc2d6819b0a560f74072807b020e1f223d8c551097e16b40cd852b23c618cc0f487071c4a115414d94ba8a4716b40cd91e30aa212fc29581e90e0e163c291953d02d601ec05887b08f9b1f342dc4845918628b20c6c33703190eb61d683cb23e237da40cc8cd14c5205633b90dc90271f1c5184805900a0f5c2d88518900b13f426f85b10332509439c8f030aba3e3c28285071eea00143199232900314f45f54621896a18823e4c393298d1d9678990330a0a) (ReplayFast.packedGroup 6 0x16c402b82ff00ae4c3c08282fd001a009c26080c30f3e0f5c2d88ea915e6158465285b3101e0d148368f051bd21b543ff867510062a8202bc00d004e13040618af300ae0fca093c5b105fe081c082800d0186009c00a813f024e2b42103c5b1040e0bfe987810507aa0a163988ca51e7e4d6a103c2fd001a009c08280c3002a049c0f8cab305be2a82093d30f001a009c26083d50b6232940f48105077a34ec48685770ad215cc46d834504fa1b542668675083213cc29a88968177003401384c101860fcc05d82d3154103d655f8a350f5d03c60388136817714f402bc3cf0186009c3cf85b3101e41b453b92950e51007663c82851885003600496390b6202ec39a801d0012015c13b809f07b20bfc00680f10aba101c72580f481e3049c61e854301e1049e7d781f0801b0f240068e7b06da1dac5c940bb866e02ec00e859b0012015c235801501ce081c09340bb803a027c335800d066e1f0a00ec0092c72002402b887d0176007459a809f10fa0dd45828cb30b9d02ee05d801d0012015c43e85b10e6a124c17fc3751ada173a05dc01d0012015c43e846b05d22c0a00ec05710fa00741e282fd0176007402b887d078a2d3485488470eae0bf404f82ff1af10f1600e805710fa126c19bc00900ae0f0c04f85b10aba163c39c90f70c9a020c077c27707b200542f480ff02060e4c233401d803a19ac02b887d013e0cdc2ae84070b32224c07785b90796031c5ab42ff85fe501219bc76b16c50bfe08180ff013e15741c9816b1b361064a1484f7089e0684a18893d13f10076004805704ee007443e80ef0f8e2d3a077c5990ef23412063c3af1022372440d4057801258e402b80c701f604a407782d702a9031e02b83d105fe031c2d8873900120f4425e8ca11c9644e433c8dd4818f0ebc2cd81b3022e2d941b183370f721eec6768781018d0bfe094805780ae03ec17f876f0a250bfe32d82d71669015e1e2805705fe0f2c28b83cf0a190bfe02b83c505fe14f41e786df0bce305217fc3c7119a43b202bc3c500ae0bfc28b85b10e721a1c7d2866b0c5e195c6ae4517964e2d342c690a88a1b50b460c42ff878a149402bc2ff2a3a42a402b42ff875e0bfa1e2c50d078a145c1e583cf0e22508c59345178a1a00242d88739194258cc407906d0a7a13f433585b10e72145c2908ce48a2f0f1c3a485168a1b16c439c80091942143433585250b32392c2dc880f20da1cac31786791aba195c593452586c650fc3dc906d0b321cac6ae86cb0bb514361d782ff0a19148629e859509fa392c2d9880f102241b487f88bf0f31143629e85951c9636ca25ec4bd0d1226140f18c72897b252c0f18c1c89271dac5a043378b360f243ca40f58b3224e2078c5990a41031e8368cf9210e41d42cc83af0cd62574b188215014a00dc0a980f3000f03c400340639f6a0ea42cc83632ac6586c4a18ced2b5a0c043dc80bd018e054c0318525042a0cda078c49301ea03c43d9874b0a1a1a9425e4799982a4e3c637479586c656b23bbc3750b9d180e1ba86028ee3030c41f474387b2494a014c3b900510c661ca83188e3327cc01146358186253a291c59f28051306a1780228963034c49b44ab83d6254208fc1e9023d10b607d8c0e86a30bf43ca40ef85fa03ba068c0d12189009e0d9802686231c1c38c42d5868618d211fc5a305a9063e1c58d4880af2d34639887d0b621cdc3438742801304fc02b80e5095600241a8818f047e166c1888a2b2152211c3ab87df19b63b9a188c4b1282e46d211fc13f162a2804146878111722c6a0c7c13f164628e40c78bd8801308fc2cd8351115a0d4411f859b0622157400484ab00ae04fc5ec8d0510221e04b18814f06ee266a1a8c23f0b3612ac02b84c1027e2fbc5e790a9108e1f7c216423f8956015c26080e5027e2c5459183b1047d066e2ae84112c6225740a780b706a23784304819a8983130418880e500ae04fc3b887771f7201463bb859b0a4612d42dc880f102241d43c080510c87190cb184777827e2c545008b1b163e0ebc4c08d528ee3015c0729633101e41b49e5903b163513063a8831086a315746f094c709821b3a02bc057278e015c2cd8c4506a20b7c50f435180120c442ae809f00ae0f441bb835082cf027c2ae841102ce111c800844e8ea3027c2ae84078822101a3a4c55d1f1d165eaf98f2280af039402b8599188a402a16dcc451405087e1e98ca480af0c44072813f0b62027c2ae85970e62087c02b8f3104460b6c3cb874880af08c48e5933b00ad165e004831101ca0ef42cb82df0e9316641fa8b06843f087c3cb8b408e3b3fc47ce44839a16350c9f291cb0905165e04f855d093f1b142088331905218f422743118622039424f83311639127e24f866b0b3600242a18e01101e39d42cb80fa8b1b43248d7449f81ca0c4409f866b162907460e88c5a8623039424f83110e3a1634072849f06221ef438eca0d28362d6232cd48919f1176e33c8eb486230c4425a85431bd50c46188854305590c4624f80e5027e277c50286bb02c60c444ff459786ee54922c6c59b188915964dd81e689bf027c4dd899a86a3166c1a881e5029e060c8fc81b6893f127c26f8008893f127c29e854305be2eca2b1c1370c8204e2290d56919c5127e004849f09bf0ddc0d08b4a893f04fc255811701ca127c156866b05be)))) (q (q (ReplayFast.packedGroup 6 0x17c2a4800d0a7a039456e9077150a4f1c3e9413181f6017c09883cb1abe14f43d08880826314f44b5942d0a7a25ac3d095a90ee20ebc2cc87d3299201440a7941b03e604c450340fb80be14f407a405f80be015c07282a7022e16641d785b7101e20443c0895d2a1a58c40af8153000e053c6c7906d214e015c0068a8b01f6532454640fb8dbe430c5444007a0da41d41e88d6f29c6421c67c8215000d031e06b90e480d31584762405f80d2017c06380fa831b03943d083bb115e338207dc0fb01ca0f642cc85b7101e204483687811b1e25744fe80b7017e030455b8ae90f42128c4018249116903ee2cc896e818f05c402fc0690b32017c2db88110f02363c07d83cb02ca031c1af8aa481f716642db88110f02363c83e806921522b8202fc0f5118603d4466805f00d203ec3e780f519c220443c0819b18d503ee07a88c3103101a62cc805f00d20ebc2db88110f02363c4ae9631006e053c0a980fb0f9e1664a0f85b7101e41b40c68aad0322532455941918dbe430c557418d81ca1e84292871921ba19dc57140fb8b3216dc40790ff0b1e1c1c07282a70322279c0f480fb055e12fc2d6953d0b0a50ec4fa80b981ce11449db406981ca017c004898301ea3384408878112ba58c40a98037101e16c416d87cf01721ce4004963501ca09dc1e181b307b2163c39090f70d8225b412482c9060206643b38f151faa01a4109818c86030bb45a142db81ea3384407906d118603d436f84f680b71b6433a805a80bf017c07285990b6e204440d87810f7e0ebc6c7895d2c62543405b82db081218642f58307281a193401d8ab121ca21ca16dc05f0b3216dc40887812a1a0ebc0b882db07960c04063835f17690b6e02f85990b6e20443c0950d20fa42a463c405f8b32017c3d080f50b6e20443c08d8f2c62543430c941f1561017e2cc805f05b635c419b89f7283e2ac42a1c0e50a4b09dcab842db80be03942d88009235a0ef400482772add017e2cc85b710221e0402f88c305b5016e3a1824907b2002475b83c304ee245402d896d0546264414f42db8b3216dc408878105b6017e01380f50f42017a16dc2db02e2009c06185b10ac21c647bb42db8b3216dc408878109ca0cdc16d45178f8e293a285c81d18a913de8618a5a89b7324c548445f8f8e2b321f9c8bf15990d469e389f481f71b7c4fa943b0b6a4e0a072c59907e60d4407280f501f60caea168ac281eb002400687a081cb0d4407a80e502e358e400440e581f602ec1a8850b01f602ec0b8859506a20cac004963501ca0f2c22f84b509ee43b222fc3512176117a072c0fb01760d440728a3c82e30d443b38171147a117e3da8a4085c319dc60a40e582e203ec1a880e52c6a136c19540e581ca2a9c1708aba82e3045c2cc835101f60cac2f185b910221e04176817086a30d442cc83f381f633f41954351a31e0d441f9845f0b3246bc42788550f021f7c07d8057065616dc29a895d2c6202dc0a7951488bf0f3c4fa867f287644e21f9c0fb06560d4434383f28813543457b43f385fa05ec33c8f7d1d9612a41f94351879e0024006911485b71f3c63240fb85b600341a8840901f63f7c54044099d220d4416d83cf001a2724544435186a203ec2cd8cfd06a20b6c0068e9c86a30b6c22f8351079a3a321a8c4090d1200341a8805715da46bc566884f0f02190a22fc00d06a21a2428b90bd08be313a28bd1af159a2baca44950c88bf151473a42db8b3214943d0845f0a2e463c16d8b128a4b117c28b84b50bb6437222fc5990a2e280c6cb88550fbe14943d0800913ce117cb2245258a2e1dbc501452190aa4ec228bc5250f42145c25a85210b3616e44088781001203ec6c78c45154d149636885168a434ef428bd49308121e8434482cd146108ae1df83750a9e180c179929727b608aa289ca5725fa3132286d06518d913de06385b882e30ebcaeb40c3818605c400444e599322972266c13f17aa1a2c62844c18952315225eca2b2256295a257c009156e506c57844a384ee0eec872962713b1126e8328c8e892719ac57b446b89ca27ba233c0c117b5101e16c82e505d62daa1fac07103610fce0ac816315d50f160ac8163153d0cde25d853d10fd0bfe43981f182b234b2094c667259102ee00680bb065604a44008acc8253015c4f6813e81eb13f407a412781ae199c1e190b4817714f436f859500ae0034853864f0bce1c9c54e88510c760d9caf6406391462a1202bc0630176015c00680c3004e049c31a84af19aa07c2093c12900ad018e0938027001a018c4c64207a78e2b32031c05707a2003401c80c3004e22f402b83d100c5049e02b800d004e2b5c3b88e490bd9015e006802700ae2a1c0618a8d0b2a3414408880f21fe41b425782fe80af0cdc00680390186009c3cf80bb020a049c26085b900ae20441038acb20fa4e5c56a4337801a009c411800d0072009c1f9833715922b2c25782e31552176433a95fe866f04140068027066e2b5c3b8859511660fd4570801515550cde00680c3004e0cdc498800d066e009c645800d0186009cb1988110f0235f41e24337801a176433a8ea9066d0fce013800d07e62b5c4f28aba87e7003401384c10c9e57fa1e2c8c315650cde01395ff066e128c4818ae8866f240c57842ff917e2a22103c00d0186009c00a813f159e2b4443c8acc80af) (q (ReplayFast.packedGroup 6 0x347c7fd86f320a904c635988071a3e411437c8ffc8213002452a836314c103d607a8bb50d722e3207ac6b70d762e4a072c4210a55031e00491248187315462693ff18b502ee960922681731684474405f8a724fa202dc6df07a24fa2019c0330991015e004946a80a312ec29c93dc8073002463840278cf20b8200fc7fb105a20bc83687ab27be1ca200ec277077e1fc4046829c8013002409f803901ca4fbc2d893310eed003638384ab045500260728009001a007402b9077004e014400f84cc80af4c3c486857703d2237a00fc027076e0144004800d01ca007483b8057017617ac3268655018e017a00ec00d0012039400e907700a2016a00ec027076e0074006800901ca02ec97385eb101e1954836801f2a621762013c009001a039483b8051004e317c260881518a9009e0728009001a009c9879077020a015c0288127077a413402f83b30172419440887811d0a07d205cc051165e314202fcbd1021220545ea402780a2009c2b38c42804f003400480e520ee009a02dc91b187d009e072800900ae049c00f805105c630ec4008c3e803f014439e8bcc801b002402b805101ca007c2cc800d004e016c5a083b713622cec02f85eb0a6a1e5a02fc64d0caa031c58a405b80a2009c00680e50012015c0938b150766016c59c906510221e040db8d4d029e532459d405b80a22cf429f8468804f003400f80e5004e53e42cc89b1076e002402b811700a20394153816d1b8e053c0ab81511af2001c05b880f107a16dc84d85352a2a2f4a013c00d0a92009c004811700a20ab47dc4027a78e002402b805101ca049c62a400d801200340288a83001200340288206803f014400e801f137e2cd200fc05113ba055200ec0510012003422f8ac88013007c00480b9094e166400e8051096a36b42dc879d004e2f3a00fc0090172129c02d801f00a21e840c6805f02a62b2a05cc05b003e0024386805108d612f402fc7a10a7e063202dc171003f002400e8051003e16641db815f02ca25e40c887a102a616dc2f58027902219343c0907d19e235e492a814f016e1acca6e401f8012007c25380f50b2a007402884b505da16e461c88110f0241f46789255029e1acc6f0401f80120edc07a8595003a014478e888314990026028800914ae0bac5c940098b32016c028805f0012007c622913a803f017c004859900a2507c1758b6c8013017c00483bd0b32016c07287a1003e199c29e86df216a16dc66880b71dfd007e02880272c662b2c40880c1003d017e00e858f0e0e166402d805101ca11ac01385490b6e1494407805f21fe28140f48131018612fca9e85ad0b0a188405c8a4e8263014436f85e7149d007e3c0801f1f69016e0b8800980a2016c004815f02ca25e40c887a12c6a14fc56a400980a2057c09e80f50b2a002402896351b0a16e440781311021016e028805b0b32057ca0f8165032258d409e419185da2f320b2c02705da2b220afc0510a2e292a02dc05101ea3384407881100b604c409ec2ed188504c687f906d01ea165400480512c6a3614176865f1871016e028800901ea3384407906d01ca292c52b81650796491cb1a835d00b6253200ec05101ca166400e870d0322057c528813d03a212d40988bd2832300742cc80510b6e20443c08cf1032206340048619283e2f4c4d88aa8832300742cc85b7102241f492a80510c42064438682ed14a5064600e859900a21fbc525401d8b32014400e815f14a231145e9853d0f41057e02885450a6e03d43d0846b188a2aa209eca5105da30f200ec59900a203942db880f102241b43c0801d004e057c29285990b6e20443c0880f20da01440c8941f17a604f45e8419194563f2c528415f98b6315409ed0cf1a99030e157941f17a9017e02880e5054e04f4515401d803a16642db880f21fe41b4408805115aa11ac25a8c4515521e842a183f3159500760b8800900a2188402f801d0a860bb452b401d801216c48d6801c80bf16642db88110f02203c836805101ca017c28981652c1657fc1ae805a80bf20443ed8781101e01442728c3d1872108c61d40518322030c02b805f0a6a1e5c0c8815f00be030caaf8d8f0f0220440cd8dcb0f1221249ca864d02b2015c02880e50a1a41dc063816d0b75066e6c78781102214fcaaf849a82bf0644061805700be14d43cb81912abe030c0068aeb001a166402b80e509521a2c3e3879d1562057c56d41918186014402f8549001a16c439882751f05057e32680c682a714d43cb84fd0b3203942d882ed096a239c098d3d10b7103ee93f84448187014402f80fb01861524335853d0f42005c0988cff095e27f2098c49313ee541c55840c381861cfa028c05f0a92014407280570262057c02f8153077a0f5429a86c507ee1c1ca6494bb093e1b0411081eb0282050c8098dfb0856263a0afc05100ae003402f80e50a7a429c54693c715d9054e00680e515e641dcadd93c7138d014607d813101ca0f5402f853d0f42249c2a485990f42057c25f81530b221c1c29a80e500a207a42d685852876115422b85b910221e04b18814f0d4613d420e829b041a11840d581a50c664e82028c59903221e840a9943b283201420c8c35113cd057e1578c452b4d054e01380c30e320abca0c8ab2817714fc05d413182a604c402b80e5024e00341e58d5f0f8e0b8c55741538262) (ReplayFast.packedGroup 6 0x1a9635286a3270e4d549708abe8d4b16ac1ed868b04111a8e2d583db041250b49aa8c19182a1a2e0c1867f8dbe148c9a690c28cd73f64616465fa5c2145a10ac6530429196e24981970935195e36f85410e0117162c385c48c934d342914645a05e454481946438d721adc5e946219bde15d436b44efa31605542c243998ba652e21c4c1d7241d048e88c8122858f3cb458c865516ad05de31081eb071207a41ea81771b36040c277800307ce012c02785cd004608b40d882c706e60d141cc89550ae250c2163d46d010508b66898ca7036a34ca0bbc38907aa0f9c041864d0c420e6c0f5838907aa0b1c48a9627053e036436394fb1202332c03c8177045a45a43cd4177ac4e0364041864d07360e2414f81eb0afe54bc87181770732264c32189551e41190e041869b1a490b1e041864d06e64384007807900de58441188ca9058e360450a439999520e6400789008c6b000c480862f87360e24041864d053e35ea310c38907aa4a8a1cccca91a6e226c65e825919590cb61cc81d9065917b629c853683833d3471881c11d9103de2a580f70b1904262f68057021117b62f3812706da0c022f5c6890591179e02b85428bc7065c39d45bb86a20b8c1d245b7891612da046c3bf0742428c04680d30b6d08561db93970dfa4aec41e803720ea08540fe8daf03fd16e662b89350d2e1a7c82845b7870a51122dac0050dd63e822d9cf850a0a3daa125c707078236f41ed85ab03d2162c2f285dd0c8a1924373960d29c2161441984c90cca006c12545b1836655522d6c3a92469002600495568617002418541978012065a011c0090045166e0048e048b33002464e4595801246fa2c8c009288516360048a8e8acf002455a4561801222222aec009148d156e0048bc88a9f0024598454b80122b122a4c009186d12de00484b68a8b002464645438012298229fc009135514f60048a728a6f002457a4521801231da28bc00917fd144e0048c7a8a1b002464f450180122d5227bc009167d13c60048a1089cb002456f44cd801231fa260c00918d112f60048bd6896b002452a44b180122b4a257c00918b112a60048c40894f002463044a380122be224fc00915f9126e0048a3689270024601446b80122c82234c00917e911860048bec88bf00245f1442b80122fea211c009123110760048aa2881300245c843f380122e0a1d2c00916ed0e4e0048b0e86a300245ce433780122eea183c009174d0c060048a2485c3002464b42db80122eba164c00914dd0ab600489fa8537002453d427580123092134c009186508ae0048c1a8433002457742138012314a106c00916d1081e1e885a71076213c3c68cf903fa1b6469741f59d6e05fa05dc5870ab60e4c05d41f380fe01c422441d18abe07920d5c26504c632fa0c6c44d031a11220d2cf990d3e3e0a0cfc54b1ea9066e7cc869b1f3d06468c286191ddd06362ac930481bb02a409680dc82e3004400784b1022905968259151209d055e2a985a92791017e0048c7f0942017c0048c7f0b5621ec0048c7f26aa307463e81650ab231e42c48c6b0b3e055a0b2cc7d18e605c40b28b4c82e300242cf8c7f0b564d54a2386d7183a31ac63c8157879e055a02fc05f169905b645382c482d716840c4853b1b124894376929e80bf31f41e8805f0a41059633b908700be21520afc6012499017e3fe815f18f2017c57081890a45017e004815f18f231fc3fe809f0abe148c63c83d10b3e060c0f2837506ba294c36f805e82bf002463f85592381055e7e38c7282ab1c24385828a824f002413440ef80123d247148ef103ca06f4011401585c60052061c07b24fd026666088a50009024e2c49172802b005404c80091186558464f8c01270e0d8c5b3803b05ae024c3dc4099801200541e581b3018631744ba8c610dbe167c9d8813b109e21543c0879301322cfc43e82d70859030e00a80c305d22e3a061c7330796167c0938bd901de4d4468180c2824f0ea41e593b1109e032c42a879320fa1e042cf86df036604ec9cb93950132193409393511a06311a093cb37162a1c6c8b54099876e0f2c04c40ef87964ec442a87930dbe31545a09149206a30446c8835d06da3e3204cc8351b21024e88e8c34802b024c0048099032e162c077855b1b3e22540938b3d18a231243c880151819049e004819701de156c6cf80150d0e049c16b8c08824f0f2c9d8884f0b3e19dc16b8b25180e475c22985011f1103be00481970b1622540938b3d05ae303446e80ee824f00240cb858b112a055409386df0796057c0ab8b3882bf24b46c841578b3e2cec9ff8b3682ab0f2c9d8885121d6167c36f82d71816302459284bb0a7210146c884910a2104fe29a895a802b00240cb855b02d6005204cc13f074a0d8c46180990b4e0554077c03b223a1ee204cc363074a42e45ad4015802a366c081809905f603ba0aacd5d216504fe0048219032d024e09f8bd50012065c1e586df0b3e4ec442890eb01262f4c25d853917a2445c2af8f76812700241e593b110aa1e4c4298755109e167c0cb858b0ab62f4433b8155179e469c58a8d6f01ce05ac049415597a212942298747093213fc7bb413f82aa34a409f41558012065c2ad8cb90b260e941b188c3216e2fca0a9c4111bde1c54278413f91862fe209ec13d16761adc5a0413d8d72067a098c1310fea))) (q (ReplayFast.packedGroup 6 0x1f26854909b167653e45e947b5a6aa2a2c56790a911de2baa382d3550d6e4da441e884320da1d4c3da80230b121f2431d87050a6a14e42e185a9151a421457647c994fa421454e47b58d6e21d40ad868b8d3e3b8a118c3d120dd080611891cb008e04e20c5c24702061762097c68b025e41341c3935901ce0f641c283550306062c1de9257267a1f243da951104011ed63da87cd96120b7c58d47b58f6a0e4c16f846a8f6b19dc3da8aff0c761ae41b38ff92a3640123dac67721361ed441e906d05be2c1c2c4880301462c323e4c7c30f562c443e3c2df16451f0e5fb907317611a2e097904d070e4d6407383d9070a0d540c1818b077a4cf43458b410f563152345d33d025e41341c3818b24ae1a2c58182df16291a2e99e812f209a0e1c9ac80e707b20e141aa818324ae1a2c5e887aba7ce4212345c12f209a0e1c9ac80e707b20e1484d883d20ea41b499c43a7874e4e522d2d1d708d5165632a84a6825f0f6499e904d070a0ef41dd835306aa092415d859507ee1a2c0978d3b0b4a1a343d587bf85be12f23d5c3651fad1a3616f85668bf3248474c45a5866e10249a3841c825f17e475b85a5025d1a2e2c4813721aa434c94781230d9e10fc0984595a67a0f64826838506a60aec1dd8f05077a0e8c33a866f0b2a1a343d5928f0d151eae8268385077a0eec1ec859526aa0d5416386750306475a346c68d0ef71c74b248ba88e3b19543298b708d1b4d543468b791ec22bfa346d3550d1a2c4458387b516111a36843884f0fb641f49ca865f97523e4c5d84595a09a0eec1de85950cbd1a2e346826104de3f022cad33d07b241341c2835305760eec78283bd0b2a19bc779868b2446110c38e468b9e0a1654779868d013e1a2a346cff704ca3eea345c371004519861ec93b28cbf0cdc1d2868d060d179e19b83a5083a540420445d987b22d72266c2e90999119e05f84668a430b641768c168a2707147a241918ce605ec0c8450d87960f3c115447d82b612ba22fc6610ef5106e060830687bb179c142c025032e0a14004847c850b0a1428683dd20ee21f432f856687bb0a1401283dd03d2176443e827721a643547df8fad1d2e462420d87aa86bf12c41af841c8837372c1748408850b0094286845f06a241dc28985d907ba09dc7df8631050a21f427281970e6e07a401c90d321aa44640aa918909520d9474d81590a42106c26086530e6a400c77680b725de0a8220dc0d7083514361718285213620f4836802520ee144c81d8038850b00940cb84cd0d16065c01290770a1a21f40cb84cd25c2127a012c197050a009424987bd85be0cda142c6c5050a0b7c16683f28f6b032439a42858f6a065c1eb80250ab60414142930e8f6b065ca1680250a2e0f3c39885332a3e12f2012c19700491d261db874904291ec616b8fa68e3f19e484491d720e21c7c42740078b4e001a10ac5a70ca60edc80882148f5f19dc33c8b7e8f5b191c24046f9953a2e5c5848bab0df22eb22dbc48b252216da23ec68708f91eae27282e908391e865ca82d716f91e7e66092a68f3b3e2471981bd1df91e6677e8f89037e3d3a112c4f5250e08923cac56b25811de65828b7b0d122e5a3b8c3bf113902e61db80b88ec31d847f2476f8a06141478d47679df61d9c718476b89d258623b3c1b51d911d2e77e81b51d951d262d3959c8e7f2e64a46805e8e7b34fc39e81b503863bda39ece2d0372388239dc43300fe50a239ac65312f64e5a395ccb52c5e1132393c6790cee307a38dc8f924c11c6638c8b9487370e6c6d44719972e2c143c88b7a8adb15b493947118ada4992334c9f927f911662c494cd279102d613c80cd016a1164334470ba13a008a384c36d05291c066e781e28df3056c68746498c924ec2376c5390976219214ac3cb05291b8697082ae8dab50b415746d18a8220c232bc3690cad1b2e2dd82e905be117a362d30f020a0f5c0cb82848d170b5c2a445ef8e621b82244c4890ab60b5c22f4489859a0b8c115447d8e6e3e921c0c2d3059a0e92195d3b118dd07062e491b70b85064e34e903e82bb190c55b410183ee4d5434386791f4a07dc9e1832b0912064cb3081a31a5603f43ba81010046039c35293550d0e0884362868b0cf20f5c0f4847d050204e499e85ef02ba0f9419d83490742382c1c08ccc82bb19bc0e08d7506d2057476d447d8baa177431e92330d821122080cd2b01fa088408093c30b121d042e68415073211f491984550f8a1122244c32b26aa1a1c3528d2b01ce4f0c0fb8d090146154c2c480230cde1224362c3cf10de4bdc427907d059a2fa49b48bee89131a2c2a38679208e1a7481741939a5603f40809661032612242d2855f28521b0602781388d170b345f8432b9a5603f4b30832b03460882335d2891be50cae69581012cc204e40d1834a83ef1a940fb93550cd650b461741f783ee1a8c345966103064e1c9aa815b1fb20caa0fbc68b076e1a8c9b488470eae07dc05b8d2b01fa59840d1822102711a2e35193c326aa19aca168c348cd71b0435193c32cc2060c9aa866b0d821a8c34596608d831a8c9e1859f1a56039cb309355184e30c41db867703461b0465d8c208d834d549e18c311a561d0447088028d474e1c9aa86a3285a1a945608c1725c230ba352c5ab0dad1a8e35186a5285a4d549c38ac324561dfc83694f11851) (q (ReplayFast.packedGroup 6 0xbac0c7925704fd063e39781970c9a24fc1de83e304fa13c4169855d031e4e7a15cc72f032e0ef40d987250b1e05ec0ac8ecd0d760bac29e42b58e5e065c1de871505d60c04a7e827704ff0b4c2ae427d832e0f0c18083d307ce12d41b4942d13661b7c8378005079e0cf408f855c84cf104404942398d2e1a447bd41fb9dea1a7c77c41939f3a04be3488192820b110409840f18bae59d205dccc523e9009601283d527ea4d5407886d9020a02ec2c4812f068e0cf410980e702ee08e488d81fb1b22099a0fdcd91164504be09780bb87aa00940fd9257020a4fd49aa80f10db202ec588877b16f233e442787db0cbd02ee99e83d5004a4fd405d810503f6495c07886d926aa0f9c1c3863b06ce0b7c5918bef0b4e0f4467c884f10a2214c3a98755104a1c0c29a87c30cee114c252886f0e8e126435080e70972108427f832f057e16a48d5426785be2c420fdc10501760f5401293f526aa03c436c83770046099c58883af02b207ea133c10506ee008c07880bb0db20ebc0ac81fb0c760f5401293f526aa1f1c1bb80f1068e00941ea93f526aa4cf486d9151251e496413e41fb99f2540c4274105804a0f549fa80f1020a16240978347067a084c0bb82392236099c0fd8627073216e2133c025020a04bc92c870484730f54316915121a6435441b815507ca404a109c2bf04fe0b0a097c3d5004a0f9c1c3925727ea03c40979151058209240fdc6e70bae256431e85b8825f055c012410581e20f5409783bb04ee495c330834705f60b0408290d305a904be05d86b9004a4d5407886d9025e0d9c38e9155107a41b40fd412f804a03c436c9355017604bc0fdccf921861f32097c6b90762213c428907d0ea636dc387939116e104161ea82c11bba490a05dd33d020a00949aa80bb07aa03c4581833d068e04bc1f282df162a436c4e290d321aa18b40bb81dd82aa404a097d33d07aa4e8c1f683870b320b02082c0f101760ddc01283d527ea1b6499e810519f2213c83e812f21362b52097c0f10db24cf401283d527ea02ec0828cf9109e41f483683b306ba426c10983c51725041605d8377004a0f549fa933d020a09dc55481fb03b9041607880bb068e0f5413382be817700941ea93f526aa03c436c933d24ae0f9c1d183870cc20414097823917b233e4427907d1b6e49545e786b30c860fdc05d42398db233e48a682df1725088e2af874d013e137c09b4105a67a00941ea925727ea4d5407886d9020a04be5a08b15213620f483690c31671041699e802524ae0f549fa80f10db2041456a812f1551041699e802507aa0f9c1c383a324ae4fd408281fb2ad2084e3bf883d1a9a426c92c8c5a83f72f64103948d17a5041699e9257020a0776a4d8bd4820b4cf401283d507ce0e1c9fa80f10db24fb408281fb01ce4544162410598be19541d34025804a120c0824025820a03c436c81dd074a0edc01286550e26377c1c9420192423c7a0eec6c5020a0edc99e81970e625484346934709ee12f41098595202104be6ef909a820b065c08283368257243c12b8904820b4cf40cb84a701e21b641ea812b070e0eec2498223025e0b842d18911068e041415f82c1041a039c33a83d10e5a35ba097c12b0776065c99e84a701e24ccc99d92ab11c60d3c1a381dd093e0d944bf412b832e4cf425380f107aa4f4c1f3849f068e0d2419e8159261e083409581d9025e238c4679157255504be30392188257129c1d786d922c6189c944952f09263ca432c81ee81e303c40cb8239025e0cdc99e83d50f7a124c1dd82770cc20ae2078c12b07aa4fd49aa812f06ee4cf40788aa516222e4ca4d8bb90aa616a43ca8d072b3103c6097935507aa4fd40958377267a03c410082b4878b08c462f42b5878a154c05185a924b21e544fc86730a520d140028a23056a1bac21d888c878b0f143e3949b05be30021e2c2df156d03c609783d501e24cf41dd82b985f6063c86d928f21a6458ca9488e2831f09dc6b9818f19e509f6339817b027a3baa0c5c15902b6316a095d33d025e0ddc1e2812b268e00141ea93f501e21b5c2ac87970ae609f4511933f03160ae487286ef1aea3e1a15ccf790d3a3e4213ec5590b0e546c75d92b709ea106420b8809292a0d6a0c5c5590b920f9436b85a90af215dc2b986210b0e4cf40c59429026e438c02780a91b56038a0c5cd8b025a0ae413e80e281e3040c078818a8257008c92c83b726aa04ac5418ad12796213c3b1d07d0e26179e3268620825749641db93550bce04ac57683d121524f8441e412b8d7204aa2f3d259038e2a32257c58b032d08e60978239078911ee7a1824d1e6108e699e83770e1a1cc424185e7095e11ea10ec239049a08722ccd28f21a608cc10844afa68e1efa241c70d2ac911ee01184b10ace120cac343c58e1a04bc1bb933d02f619cc3e483c50f6a16643b1847b095d1d8e99e870d0b3219cc1bb817b02b63bba082c3d9020a49c41a28fbe88f7056477743c58f924cf4386812f06ee05ec1ec80230f9e4e8c2c4916b07da1724100856d106e15cc1c3830f0ce20b0494790d321be11ec21f8763152e0f1454f805115411f3e386867302f6166425893770a6d1f2638687b50e6109f613e88da8f6b04bc382d355267a1c34339837702f60d7438287b5267a1f2441e884720da1d5c3e78d8f16751f3e6c79085189d) (ReplayFast.packedGroup 6 0x131437186a92826115c0d7434b8b96028a17dc637010216a4883423186de222a0efcb95160a267c5cb41cb80e245140d8414583ce359c011412980ee3a0a07dc1df055903be3a58e32802b005404f8197002a0f0c38380ef0252072c13b8f410c9a020c50980fb0e2a051475d8441104d05160a280ee81f703bc07d81968397065c0778559032e1a1c09480ef24b2005425791a70f2a0c442208a9b0c7a525431384f31d7634f41c48356830b1a1c1884129832e03bc39780fb8ab21722077c19722f2065c25783c30e0e0bec2e1857901f603bc13b8a13095e0c4454d863d292a189c3a140ef81f6065c17d84af0b8616a48d3812900460054042811706222a6c21d863d0c4e00140778745030a0b4c1748c1881df03bc0e540fb832e005409490d30a360bec25785c30b524a3c11894ef01f508c60cb8129004612bc8d385c30b5208c217dc129032e00541e187070aa6025422182fb06950e367fc86971fd10d2e011831122a21a1c002827714260d2c7a591890fc50d2e34f85ae862310641f242f18d3e3dfa152c34b1bd904a600a81971b3e10fc0944299816204d2118c197095e17243ca872f09e608c414c82e91766526c585423185322e6463a8231168d0a662a387b684630dc411841cb804e35742ed96150f1e1df42a0836f03950a4e34e86971ffd01666a084830372070c711401580b212bc00a844f15360a4c314863c85270054223805980b204da112c6371c21016602c810313c505162ac819680b3065c2ac805881df176c0c48d5c80b300540948197095e0f0c38380ef02e201640a282250e4a1c84326865d0b7a020c22d81390b0a0a4c2f486af01461322112c4af002a03bc02c8145022a01ec2248a9b1a7212540cb82250da61a9c355835a844b11242a9926f0cc9016602c8145819a04e202cc0ef02e2133c24a81151a72016403d83d3028a005422481970532157c3618197095e2a6c1c880150252045c14187070c7a486c2a985dd06ae132422d875b0b0a16f417882250df212943d04299895e00542248a9b285618f2112cf571c56361c7914145895e00542248a9b07220e34094819707861bd439287210b7a04e41888299054a157c0a2833504490a9690c8356844b157c1bd41718042006c08a40ef832e03f409c80d30ee9005600a84a709d205c200ac015033a03bc09b419d832e1cbc1f740ef81de05c609c84af0786035c8a040ef832e12bc8d380ef02e203bca7080150d920f0c38381390c9a020c06688d505265824ae190a281df065c00a8225095e469c1e190e3033a04e406b802324b2359c3f182a501dd0676069819c844b159409c4015802a04e20ced123099d00560698137002a12ac6cd4015826e06741e184a7215a034c25781970f2a0894320872501460a4c14c9141019a469c32680830dea063c08a807b095205cc00a8719227e137c25284b489bf0b4c60944b585a63052254c687029e0d7401188090bd20d0c3ce80271aba1e7c2ed44a7895e0f0c392864d01061c8485681970b7a04e4066914109c60c420cec4af0786067427493bb228204e20cec4af078604e406b9141103e1b24253819d03bd129e1bd849b92e2065a241cedf1d7206f470e41f183e20ba44aa447d8d3e1a547f542f1843a1d6c1784185961a2e940c28b9a88331a7c3c544179ef61a7c7c843fb8d3a3de21f5cf4b0d3e3d1a1f2ce071ef10f160cb8268876712bc2c58268874f196c166854887470b9417583a4845708ac2a44367824e0bac204436582b2056c5e943618dbe0aba1afc67312aa03d476e42a193960a8219ec29b06be139202dc5a100b5007e1b485410dbe167c00f432f8182374210fc377043d061e36f896a830b0dbc3d841218b4e0f4483a906d29c61ca49e581830db204844b5403787560f2c1f087b920da421c2d390751b8233b43dd907d0f0256dc678939524aa54e46bc85f50d6a00dc81a8769030e061405286dd0c7e1742180d12f1b490b5630e8fdd14110b2606080bf17d10ab639e802285370a6c1b5836509510a6e1a883610811058e14d84b102c614da14dc15908f909fe9aa828484d3049c084422ba152211c3ab822b1b1e152a115c22b215220f483683d306ee4f4c1c2827f0a9e373c67c82d504d109fe9e9838506ee1b6a115c22b0a1a54e20f1c3bb12c1063e09c8137019a34e2084c2ad09fa04240c7827f09e2158416484b503c60a6c197849b077a12d41fd8300865f04240c78dda855b04240c7827f09e20abc29984b51b9e0a6c1de84f129360fac15642c98212063c29941098212150c01d87b920da53c4164418f8e7209fc197855d267a12d419e82af09e21cc41808367055a063c1d14367896a1cc41bb95250efe543429e84bf0aa2410c1d18300867b13c41e982170a7a1cc49e586df29360ef42c7830110a221546c882ad06ce18ec3a9879301ce0ddc38186ff29c614143598183067a1c921d1c2df09350cf627e82c9024a19dc3b0947b1fc50cbe13f85eb09e10b560d0933484ff0ae42a183a9021209fc14a86df10410afe1dc897c85730f5c15c851905590ae699e84b506d20ae416490c310a21d4ca1682af0a821c0c31d830085731b7c36a42b58eb21c7a01cc03905d20b6a046c2fb011909fe2d182c8816702cc1d0427d87be00520c7c72f032e0ad40c782b905d612d20c7c72f032e))))) (q (q (q (ReplayFast.packedGroup 6 0x104420483dc82330f54092802512b233bc1cc87c5223213ac17782c281b3009406c817512ee46c44e286bd048e18d424140d984ee0eec07b83d5004607a492b832f06760a5c14e80d910bd03de01180f7055204641e2852502120b942b342a981ee04240aec2d90a95046639880c681ef008c14280251b72152c16686990acd031e0c18023057204642c680c7021200940cb8db90a9603dc24f84d91d5e1e3434e965a8233008c15c83d3023200942e483ef0a664fd41f68db90d0e193c2ac83450ce60eec82d82a9152a0b7c0ae411980460ae40c181750632144408c44098cfe207426a4119804617242b6855921f210fc1ee84ad02310f7633f89f6857304049a880c705710f1e2828f7687133d4c1c48aba86a30f5413b83bb236253940bb9593216a0a7445593a886330d449d183188787136c4fe4351822203b4752432fa4ae3a5c19d8482863316544f882e913d10b9e1c1921485b70c1c16d8409078e0a3213ac275098102ae2f280ab1fe50a6e1b78036823f0bac173829b06a210b41ee84b7023e2e7c67a878910920cbc1e183bf06310f0e13b83db03d20e849d28e96865f0bcc18cd55f170d047e0f487070b16047c1e19189170e54343c287dd065e0c64392432f84ee07a438391892ae22e54326832f172d0f76173909d06a10b9e1ee859485370f7414d841d05ce139214dc11704d20d4426583dd05360dec2d8435185d60d42150c2a108fd0f1e9a7832e86a310b40f4835105da2e645cf8707096e09dc08f91891e8255c427c8663172a0ebc4ea899d01ce1dfc2a683c710d50d461ee8595022e0d44410435f82f60d7a1a8c4e106a22e64a8487ed0ac90c963b283250a0e140c786459585d6270a181c3031dc515961758b9486870bb41a1454d85d62e5a2a2d0b11ea21bcc7c5453f800a4e4c37986f11f09140617580f489f30bb45c341c78d5a071a271ce811d261bec74a442d822e0bb429b422b845610b21eed38705da0f74b1c83a2896f0bac17282ed16dd0f1e33b8b96859f019c245827d0849043e088810f00ee598213ec7e9096d09d613e83c7059e09d21e3c3c7021214fc13f8501060e0db401b42cf859e0c1a1e3c2e7060d09f613e83df0a8a005427e427d84fa0bb4517437582421ee213ec27d078e008a13ec27d05ae2f0213ec27f09c62c6413e8375075221a213ec27f1632138c5e7846104fa336481a85a90342543c5f444e386da2dc21e3c36f07be00ec3dc906d078e138c58c908517cd0f1e1b7803b0f761e049158be9075211841e386a516310f1e1e3836f1a022f9a0ffc4f92761018e03183d10aca54e42a6406380c607fc1748a9683ff008c1e885a701ae1654a0581fe8b2b1e3483a92af0f72247a031c3b70aca07e401180d700c62b2456c92cb0c9a40422b2c02301ae009409a80e70c9e41c22a6c01515c242a4aaf883d15b641b42b2854d15ba4f2c9c78a8504fe2aea2b2c023002a2b8445494470e022a122a8ce291e9206f47784539953e2a8453e90cb1549144647b96110cf9135e68c927b11aa43e226acb0b090e0bac5064487890e2d1c0128b2d05a62c2a243c2e916151016901842682cb04242d482af0dbe16ac50383d114b6164c33b93b110a243ac0b28a5d09ae12ec29c8511090e13fa0b2c1090ab2042452d86770b520abc36f84050aea15a42b984d502ca054c39944d5821216ac50383d10b520abc9d8884f20fa10142ba85690ae615044f884d509be054c2e444ff8b521912202c10914b6296422985ab140e0f442d482af0b261b7c33b84a527621014427885314ba1d1c3aa849909fe1564322452da9360aba26bca5d0212135c2af89f089af04242d482af0dbe16ac50385930312218c84f44d5821215cc92a90a90d66292c0b988c683a70ddc0e941db89aa135a0e9c1d30a5a076c2e485510e651576503834385d62c120e9c09f03a60c260c3800483a714b49c381d285a307b40f5861a83a70d0c1a3809f061214b40e981db03ae1e547d8861b22a20b4408880af05810b468ae82d086130c2404f855d0aca25aa184c1d703b6027404f855d061225ac0e9881d0dbe00142ca80f1243235a42864595886a10ec201430992d615941e88a1b12d60d741ba8a4b0dbe18ec9d8800510a203c43a9823724324e4479383091d8d15961ae94668abb14b40ed835d0aba055c0fc856505d6077a2b2c5a900761ee43ca8d068ac340d450d455d8a5a027c0ab835d0aba28743d88a1a8abb027c296815705d229641e8874909be15462c593fc8a87366c3ae453d948a402229bc53714360b4c51e453785d60b645bd452d86ee027c27e450d8b663be227ec057021113de2cf86df0529129e04f810888fb58e485484bc8833129c20c437d8a720df21c6c47d07190e6e1ce839a89eb1554334424b84960f12279c3cb0dd913c61e58648870b06cc3f14319870a0c62274c12d206d138e351828487670ecc29644df80be298a196c38b06590406080828483ef07dc14244dd92ca065a266c3b32c19069e1db81a6880b167c202400b801e002a262c4cd066d12d6267817102f112be17482e305ae2daa255c9b312d64fdc00b44a9818e0422253c76f1e2e143c822409981323542241c27707760f541d044199e1e408c283902687cb3b3c2c243918cee0b6a1bec84b09ba1adc1be87f3274d0e267a9888e86af) (q (ReplayFast.packedGroup 6 0xa146948a66850b04241b48a0903ea0b6c52c41f583ea008c1e99347050a29a20fac369141204240fa82af1b9e4fe453441f5821207d492c8a6683eb04249fc8a6907620ddc9b588430fe620f483683d309960bf41b48a0912be0abc2aa81a11a22079467c80450db207d21b4d42d055e0f7452683c5004604241b48a592786195c53443dd86d20f0e99e8a5886d304241b4938700450da697086d4827704ec157811d145a0f0c4f583a906d228cc6948a2b07ba0b5c51443dd878a28042d388c9142a1b6438443c5a70e04221b4c13b055e047451683c313d60da44d28a2b2ac61ee4836886086d30474399836887870474516836f1462168c33b8375875242ca1b4c13b055e04241b4935314650da608e8a2d06d228e41e595b706da28521b4c11d145a04ec157836914660dd484e89ea86eb04242c5939c86d34d4c08442db86ea558a08ec11d14720f4c142c3bd27e6042208ec13b055e0b6ca168a01023a0424a168a0107a2169c142883d20da1ca436c83d314564d1c4f5855503420ddc75b8932850b42a414242db82760abc16d942d14010b6e1038108827704ec51682db050b4cf4515413b82760a14500413ba7b221543c9884f0f020f0c51c813b07961b7c2cf836910ce38d40fe81a71b210f0e1b48a2b0b3e4f6442788550f260a14500961513d6251451984bb09e6331c3a3849114610a16084938705090da642282db82120b6c4f583691472373c9c38a0086d30b6c4f593f902110b6e1b4854105b604241e18a392786016c50043c385b60da436842db82121acc35c86f514710a1697089ea84d3030405f8be6819329a40648a38842b01b4202416387a20852034c3c307b61464134828507860424034859b077a163c39286b302c60d9c06c83af285a007c255416382c60f0a134c28504d20e8c08442698c9a0a141348109095246cc17582da80d301a41e1c28509f901a61ed851900d1058ea16801880d30a14134817b02c650b41e1806885c30b8447543c395ce17b44d040b381660f92197c2e90a6d0b862c49248857311dc81642a9a3d6205a14bc6911ef907fe2af9001088d06a676085131ed1065e26a8b05161a04ec58840b3816616120aecf232986010472b41598b560f6c899820903461d02095c5690ad604aa09fc68905c104ae8d48528823341e401d40f7832e042206cc15906cd031e0bd8ee8803303dc0118589018e598400c8a8901b22abc4488af1076e04ac4fa802501ae193c47581191ec104ae9de80eda9f22afa06cc01901b203b4578909b108e1d5ca06802513e903b600c80d909ba0b944fa40d9859a2afa00cc0f700320364063966101da19541db867705ca3d844f340ed81ee006406c812b018e598433b86df100621443a983c30dea1acc17280ed113227bc39189e881db0ef407b872f0dea008c2c485f124de410434f905281b3006433b80d9210e213c83e82cd01da009484d8ac681db03dc37a872f09ba067435985c915860d7429a805a81b303dc00c80c72cc22a340768a910dea1cbc26e819d0d66172406c8a8081db426c41e802520da4bdc540401981ee031cb3080230b1203b400c8a7f1122009406b8a911e0223ac86888e12491006607b802301da19dc06396610b12421c427907d00322acc448802501ae2bec475939502331934924401981ee008c07680190dea1cbc44884dd033a1acc2e48aa701b30d7409f401981ee008c07683d1018e59842c4811901b20eec01280d7026a23ac267817100324924152933d2751046607b802301da19dc843884f20fa031cb30802502322adc2f393948233035c09a88eb0162452a076c0f7018e598401186770232224400b80ed13ce27f484390cb076e213c3b189f681db03dc06396610046224400b83bb0cee3e8c256881d1522200c427885320fa1d549b4939509aa19340ae90cd01d9057624e84511bdd04664f5881d14fd03de99e84b101ee046424f85670432431c97b854b004a042416e841c823303dc2b3819705ca042207bc0f70046127c0cb8109078a14940ae40f7894603dc012854b079e4cf4a8f84b081ef0424386859a81b32adc0ff8ab0818f031c25180f70431031e01180c715da036444880170202009408c40d982560f4c01293f501b104ae00b82af2786207454640d9802e2acc57d8ac302021d6454640c7818e060c1e9933d27ea2b3457880d91b9e1b5c2d58a88824b36e409b4107995e04aa06ccaf11fb22baa063c02301ee036434380c7020e040408cc0d71b7204d2083c3bb07a619dc01185890306041c0f485ab1a56469c0d181a923fa1b5ca598e8307ba3774256918b1bc61612083c677030636e407687ab1d5a12b44f340c781b2008c07b80c70e5e0f4c0838db90d0e060c09285750b7a0a5c288914b02310a5e09b8135052e49ec22085b8852f0e6423c866a824b036401180f7018e1cbc1e981071b721a1c33b85890306170c36b8119026e04d499e8f050a720fd422181eb029216e41cc8473249616148ad869f1be9046633b80ed1b3a0f72083c58903d204042d591a70dae47f49288481138225641cc84ee81b3031c07b86770306036408c81010b561b5c1ee84ad1a56041c01185ab0dae1cbc3ba933d024a434c061928f21be203470141258ce6140481e411981b2031c07b818311ee00940ba8511004a008c397811908fe) (ReplayFast.packedGroup 6 0x1428781fb000e008c000831102ae056410c947b000a187c04083171fea01b40d786e905e106be003802300020c440fb815702b2086422e81171ef209f424581af1b723a7a0acc4390187030c09b40ff800e008c0008157003205640d281af01fe0b820d7c0070002008c1888157061e0be41ec80190f3602048a883531a4e0dec8c4820c8103001c00080230b1202042a98773035e16f4188879b0c6245440028219043e056411c850f03f601f40d88149286e1a0211cc01904572b741748aa0843f00046e1831084333dac34f8f66835f00040d2414b8fb20dec1c6408180020c4400380230b1218c40918081012a026c011884d07ee00ac0f580250c62104c46890d51f5a592c106410b800e18c42c48fad0f5a0a2a084c007035e08fa040c0070002008c2c4844f089a105420982fb0c6e1dcc0408d1d124a04241ab80070b1217dc145864705721202084c0070ee60bec00080230b1216e423c846f026632246cd810a8003001c01185890002189408480d70d0244643d64109800e086407380010cea042c13f802320e204240a542198002008c09b844102a1018e919877305850006003810b0046055c187801b284e001c01181570032042c13f8001027e035c0a5845d022e018c7be8f891ede475c8388505059d018e003867715122b641718aaf002a018c5784001800e0864011845d022e110c2ac843d0aa6006409f80d713c208ac7be8f831c563d5c11c91e7000200d47bf821f0ebd08ae34b869d1ebe38cc7cd8fa5006a00048f3875f1f42087e87a85fb08150866011843d02a108364f08a9305c62a620fbc27f0d0d077e0038139026e11349e4844f00f616a423c927f0b71063e00385890c4a23ec82e868482df346c1614151800e16243128122827f001c09c844308821162085c64f021603fc09a830d01ce07dc8388a808217001c01181098b12028c00c40ff8046035c1c440f79b32001a074c3730c310316003804b0c8205040e59259229d02de7a48ef10a0a3d1205ac07524fd01a634f832480af077c50d400986fe001e0048057060e015c07b80070456273c034805701ee04fc1064007800e4cf41854007800e0efc02b810901ee02dc1fb80ff016902de05b800700ae042413b83d90cc24cc404640b780ae02da003c00700ae042401280098012015c08485e3034902de1ea80e880731dcc2244007807202dc034854f00ae03dc003854880730b3405b4007876a195401c805721364aec37e883d018a05440ad8006816f156c234806908d6015c07b849300721e448a484610f1a1e0483e83b71af24e5492a8cf11a9a02dc32686b3029e5374215403980d2015c07b8039093e16340b7810b096242a441e906d210a08620b7c0690072163402b80f7093e002408484e50b22178c1e48a650a3d042e1e9805701d303dc2f74039843e1b2c02b828301d2042c13a80bd0071042e02b8109013e4eea004c05701ee1cc4004862b251202240858dd702160e04014805701ee0424012822a8217042c02b8109031e05bc19e85e31ea905be0c780090c5605bc31e418f8616063c004862b01124a246d886ca831f0dec085c0090c56015c08480890216009431e92890d960a0c6dd964b016e09d401c873501d105be46286ca8217015c085930301ee074402b80f704560424b1c8069066e0b342358517097a11f441e884321fe1fcc4af842b0ea211840b78468821700241c9848900ae0424034818e8013042c152892b267a0a94303800922d20e9a152c2a506d10e9eab5830a86d3015c07b873708f60da2152c10b00ae0424004809b077602541528025267a03dc115806902e217841d2c6251bc90e8e1dc8334801300243658057021203dc01288b1070208aa004c05701ee1cc40c180090d950e4e02b84a68013015c08480f7004a14cc115806900120b342d2439187a641ac9e9436981d201a42dd83692ada0e4a1b4c06900ae0e4c21182b507e50cde02b80f7074d0c1e0128108821701a4085839300ae03dc19b83a30722421c427907d272a015c07b83370212194c1b481ef060d0e8e034805701ee193419b839307225974843436980ae03dc19b81090ca61954183964b07490d9e6b292888217015c07b8731021507be09c80d72209049e4a3953704b9044e71d82571f6503a602b80f70989036602486c080af036402b821900d220742c64057843e015a06cc0d900d20bac1c940d981d203641b383af0746045c2548731024e0bac0f7852507e503a60fc8117054e03a43438009022507be08b84a90e720f4c17582e505b2106c1f983a503de09dcab9435996062c441d886b9003d0b6e2a089b284fb09f42134295816202a487c42858c16146a11fc4c71a61074611f8285052a1ccc0d081d109ea4a4c909429586ee1cca142c731047f155c2e49521061507d625b84ed027506662b089fe82c351e4458838f0e66192c1ac40f9814a02f407c80f3141503e60849661285a0abc99e8199149e195c01140bd876e36dc41e90ff20da114c84284a50cee168c39a90c3047e4bdc96387b3093202f4284806701f2487421440f387a21d22052c1f5149a0f0c052836d143902961b48a0903ea29342d383a907920f7c43b8109052a13dca2781190db20abc3dc87bb20ea41b4090878114ce35344a1961b0046058405288c901e628fa0fac1f514b2))) (q (ReplayFast.packedGroup 6 0x372c52783cb06de4b8493582af14d6250c364814f07610a76181823b060a2d3c234829d03ad0c1618182a30476008c0fb83050432526c6414305804609d4a4d83c313650c0e25284ad01490a8e11d828304f6075c0fb830d053e0a7416b84b305c61ec45208a31001a49b214fca0b09662d3a13dc275047108ee14f84a504f608ea14fc29d03ae02942568c85053e09f41d383d70616060c64083b726d6523441e80230fee508c2918016853f02942568c85169e36b45f393bd29f2307a14ec2ed014908ee0eb82e9047509ee25980f914e108ee18284a50966287a104c3c71ecd076e13e886c82e70c0c7f6416387b612a410440b1aa3644c41bc8462815f4a246b2942b0725016e057813500b64cf4a95405b815e04dc09a80d7088203340218025002a045c1dd83a502e6074c0588443012a088414f8ce9072a016c99e951b076a05ea02dc443083a110423e805b29aa0e8a02dc4430882107423e81d300460d7421d951b02123a640b181db1aba176c2a0805a83b73acc814901d1fb608ec82b4163827a076c2f08c2102c630c20b9c3bb07ce3374058c60109d502be0b9928902e602c408880af01521254096811500f6035c0b88e97251e18f415185d70baa181422d822d088d05ce0588111015e133c05484951a7204b408a807b04f6035c0b885df0ba61774313862508b60a7474b82a3045a03ec1988dfb083e05cc00084c10f3908b616782e10422136c15c828329de08b4a1e42a3847212f424884db29de1d9c707868f01dd0a7606b80fe84f7035c1dd827b053a03fc6c1429d84f6189c1ca838f06b509ee06b827b254218f414b920a84f709ec00a83bb1b6a360a13dc3bb04f64a246c140b1815e0eec01283d502ee09dca7280b121b254ba058c27707aa534c86c8dd8815f0eec057802504ee564c14e8dd31a6d02be1dd811111d636ec09c80b1015e0a8c27284eb81fe18f2272c441012508a66bb90e90451086617882b9043101e603c810c89c7056c53a44e184fa08aa26ecb7516de4b8454944d9a11e17ca17fcb9b03122c1214bc2ff0d3a0bfc14b928f0d363de217fc4dd09b6136417f87331f3d136626c82b9050604043b3802502490bfe26d84dd06d20a0c167801505fe3b2226ec283059e05ea26dc28300010bfe17f82e306c91366221841689af441468c847e89970a0c0f044c787b2084a262cc1905d22e02260c0991ab906060fb8180897b0b3c11c44bb839623e41fa44b19a7a0114254c3db0346266214cc92f05325022253c53d094e140c2828f0a894f262c78344a385ae285a24fcf850a063daa156c8cb05591276a4684de88c7424cade432985da0b5c50142a985e20f12098c05308420b34178841d0261074616681d303c2180c9494053859a0bc424f841d00a610ec098c1a10a55014e0e882cd088a0274178821f03ee15c42b7805304720c940e982a903c2149c19481310c224b4488993272106425a194c6870b710aa616681d12612074c41341d1859a0274178821f03ee15c42b78053064a074c04f83371a2207440e08983093a0aa433984631fcd0aa615483290c05118e20d847702fe19cc8bd9153230a118c0524305814a12b45d04303860a0c0a250c3290e2d127e192849f086a074c7a2449f888210d47b586fb05e20b3421a844120460efc2ce86f72049127606d80e1015a11da23ac2cd0931044e0898263049a3912230c4ad16890a160d781ed215d075e0eb80a5095a318a0ebc4b3094a296a029c37f03ee06bc1b3837f064a0a1402982cd0472113c0eb81cf08c247ec23a446389c6118c80c90150df63f8223ac2cd104d0a161bf81af03ee0d9c14282cd04720c9423a81d323f614fa142c47503a60b340f0837f035e0c9414281f706ce1114293813088eb11d41bf82cd035e07dc337860b064a382498284990776353a24cc2f1038111d6166837f035e07dc1b3844e80a7014c23a43c18e9a02a409b4295802a0f04a604007852a001a11fc23f000d07fe0ff8006892713fc0034491913e001a245c4d7000d1226698800688fb49f4003410f821e001a23dc891000d0bee17d800682af055c00341cb8396001a090c121000d11de93d800688df231c003446b916e001a111c223000d11a69e1800684cf099c003446189ea001a22cc71b000d10ae22c800686970d2c00344239f92001a20ec795000d106e38880068817171400344098d4a001a0e0c1c1000d10169ce800687f31e1c00343f391da001a103c207000d06360c680068127024c00343e59f56001a1eec3f9000d0f164ab80068787128400343bfa792001a051c0a3000d094e1298006876b3aec00343b1a0fe001a1d3d661000d0e4e37a800687134fd400343819a56001a1bfd3fd000d0da668b800686af4d4c003433da382001a19bd387000d0c9692c8006862f172c003430da34e001a185c6d7000d0c1e87c800685e316a400342e18b7a001a167c559000d0b362aa80068573154c00342a58b0e001a141c55f000d09f62d5800684eb1cbc00342398b92001a115c5c7000d087e2e180068433170400342118b7e001a0fbc58b000d06be2c4800681ff33ac00a8d648103193404182110d06011c9d482f305110006003802302ae00641158001062203fc040947728f6086400285032ba1020600081a5000e008c000831102ae056410c80ff28f6) (q (ReplayFast.packedGroup 6 0x4ea03ac6290c7a10dc21980538c0214741df4047808e024c21a839f11c5011e049805300ea174c21792ef021a193446a893f060e15ec22b811d089e074c02380a1264e0884a9b82f5029a0d0446b411d8c6e10e4471410da5de11fc23b87a9009a185c22b8237046a00ac18987eb0682053203ac0750126014c0ec81af0516183423f851d08ee34d42c1821f050610e415c9107246604343b9811d0d7e2714509411d8c1a11fc09b9610821b024c03a828b0c1a01d434285b880eb06bc03a4093835e18a42198607051601d622a905d11aa0c1a029c13100a6024c06b80751b4610d421540938836122a03ac053009604c406b82a1089618dc12e841b0125014e098811d084206bc0a18075086a5644029830d0ee602d419782c3000e04320a1c131089e0e7c12e411d823a04c621c82b90ee6097208ec00b077e106c17d825d0127122c03a843501265642001c1eb0006173431a41058356351413888f281bf037c19280df00162b5462f949b08122d0206fc00b15aa05ec0c586731d9a002c0bd8ad50316041452b82d901bd04163398ecd01be002c56a8c5b0a8e040409e83cd02f6062c7628ed102d608440518c5e81bf304406f80252309037e608800b15aa05ec0c5850b027a07a41d38d1511be0b945ec40d98726223406c82eb23090366005817b227e238c05782970d3a37e2057c0af25124eec1cc40c182f602de07a89551d9902c6058800b0046021c5d49347171102c605b800b022e030413e80b11c710306005802305d62ea45c48b072abe0f44b1e8ba3040e2e9205bc0b705d62e2205bc2750016008c1759347175102c601194ff0816542c6118ed0813f073c04b404b8506002c19e8283013e1d340258d23078200540ef80e280970a0c04f83c1083a04dc3a6800b00960a940b3833d002a4122025c283013e0f0409b82230e9a002c05888cb009602dc6258169063e01ec2238bb71c12037c19e40b78e9a0cdc060809f026e02dc06c40fb84fa070206cc2830162232c04f874d009605fc0a195a1026e0f0420d80d9047611dc08a860507b2525414340d981820a0c04f80b111961d34025813701ae40045db40c180160f0a058c00b08ea02c205bce0903fd02c604f813700ee0f040ca802b01b207fa04bc00b0922027c141809703a602c4154896b067a02dc060853f08760262060d10922a203c490c88270a1a1c5437d93c4816f02dc7a440b181f6002c04f8283016203040e981e1104e14fc353881f0dce18cc22240fb8016027c141809d016203040e981e1104e14fc248829300a60c9421084a1007a122411f857b02fe0c6c0e886e51d1e1a1c0b040c18876107477a8489041225aa058c09f03ad002e14181310016027c0e983ef04ea26cc058833727a64cf41dd811d05be27fc5138dcf143102c605883c52c72101c09883d50162002c0e983e724ae534c1f7827d035e027c13a80c109d20b2c17391510c62434c86a81230d9e0412060c1310162002c0e9925729a60fbc2ba8275060e094c887895907321b9c08240b18262002c04f81d307de26cc13a80c1016209f40eb915301ce044492b8cc70cde0b541638e888183002c04f963901c102c6005809d07e602c4060800b03a60fbc13a933d0ce639f490c949507210306098800b013e074c1f789b304ea58e406082c9076e0df428a814f0306132a058c1310016074c1f780f104ea027c1e993d3267a3adc1dd867302fe4aac33781d721a63c8c0b983011d15002e005813106ee079422684310ee60e4202ec5e52aed002e098805d01620f4c1bb89d71d6e088c0f393d3267a0e441dd80890016038433781d72b92165c08e400b8012002c0bf40b18c4e04c4078863c80bb18a409880b100ba0792058c1310e7610cc13d80b1076a106c314928908ee0de409880fb2b42441a098c13103410a6e33991851f8a098c73141a186ee0b340d081e4852715bc1bf40fb81f6074c0f04267a31207d20a9c15315da26f46378c9505362d6a0a9c26702a62a240658af084cf2b64a4d8b4482a70dbca4d84f707562d7a08cc551083a0464178852b08760faa08cc2670472054c0028f4702324e4c2a29223007a0a4a133c3251e8e054c34b8f4f21a645a49c941539e8e1a5c8a88f4e816f3bc405b8507087610d420180048233055c11c83bf0aea04640d7857302a637bca1c82db1bde099c7a3869721be3d3a08cc3bf04fa164c11c815705b6471c7788f47023214ec0c48486823306cc0bd933d0a8e121c6478c75023212341ba40c9871e0fa2060c0c9017e03240608bee851f110c1df418d86d2027c89884cd06f5013e14182b9011a10f4027408d859e3822027c08d009e06343078413051e190409b428f8ee2066e071961d2251023602781e904fa04dc05480770c8223e4860808d029211c4071876b26e1063617988f7059e107c8a7808d03360b84092830f03d60524238408d87160a7a03fc2cf027206cc47b807f0546063203fc1b303b20bcc47b807f185639fc01082a301c60054147808d0682574cade91068547035c11a429f9ac60cd214ec0f512aa1a2c77541a7862a05ea065c3b70b421b7c1e88dcf21964f2c6c8884f10aa1e040658793034e07f211dc0e100960f0407141d78606075c14f829d09660a8c011823b0a5a0c160fb80a283af0a7425983030546008c11d846903ae) (ReplayFast.packedGroup 6 0x144167800700ea10f415c8089001e0dec04c809d00be041c03980810c02486404f866507b6006c0d78139026e08ac0678473022a05c4116409fa316027c13e8124813f06bc2c2892f0271017e03a8089001e0dec04e82b9292a0d1419f823d07f2000416782e900bd027621e80890132003c003809d251e02e41a382252512064a04ec2b9030e022601482cf000e19ec1c98089015e0a5a044c09303c60b3c33d80750572006402886390a6a001c0bd80d92c5e386430c964280a3027c04e860722d2022421e809f000e235405082910cce04e41838457057224fc0ec800700ea014405cc073065d014600b82cf2236043c709881705a6186451d8a4900a2290a050c8d50126001c09c409f8c9a181c21e863d22d211fc15c8627220a04bc0d7847f01ae1b7c255409d8c0e0ae421e847f243244147ce80d705d60d82040c047000e112404c8073065e4b2426b80808133160c686847680e701d40078007008e0dec039847f07b2041c179909708924414040d13f00f31a740894073800e011c22382b90892180490c807302720c22039c007008e00242238075001e0dec17983d90892180490c835b2316041c84b81af220a11cc2c2801b85c20872007c099000e011c007808100360924123800300e6022494480788103001c02380810c62091c00180730102436404480799de6098ca324073889223448e6401b87b2097412787430582181c31388a6801f001c0078687013209b403c8072801f001c023800900ea0274a4a860119d2006c007809f0c0a0cbc14b8446813f05e4a67409d8d0e001c0238449013a04e4197409d88f216e204cc007013202743438075000e02643ec809d0102139c35e85cf026e07d204ec09d0d2e096c13980890ca10276130826f04aa38f473080891c8d02660038e4d01321a5c72940999c9a1a7c72790d90d3a3942040c25d261a093a03cc69704b501ce729827104c6095c7fc8fbd01123f32037d08321b5001e0d78075003a01bca7f80072482028c0e5882a80df007413e8075035e0c3415c809b00de00843b6406f89761162029c117045e127201bc48718ea326c4e6836b006d01267c28f890d263dda00ec007030a1104221842b003a110c00380750882055c02381af0d8e087c11c85770af2147490c88d525423a64024809501ae17346748053028e01bc94483410a620e62037c2611e65014e03a8047000e055c220818f088608e400e921900920004029806989821e62029c04700ea001c0ab8441031e110c3638239035e087c00e92190092035c28e88d51d321174944839904ea1c541bd82fd00a635742da8f8880a704342534049a9fe26cc1fa8098803b110c2208052800f01d404e831100ea007404a800307ee08840038413087e00040248047013a06bc08483d905f201bc034862d051644640ee845509021b1c1738e99069e0d1c132826102323fba034c007003a0fdc11083d900de011c024843f082601d404a80030212104404e91630c62139c0aa8e9900d20d14490406f83b2438c9468d1880d30acc17c8355083a069c338401d803a001c024804700ea027417780a1292e10fc038815712d6131c0348418803b001c024804700ea02741ea802505de0284a4b843f082627140388235042614bc74c82650832258c157400780ea02740d7809f000e00743638177026211fc65883a708d2237c1cc812306210076003809f00ea024c1ea827723620eec9df944d1291001e04f804700ea027422282b9000e11fc02186c7289a0bbc16181f324861762003c075013a01cc04f808100de1b1c0038079026200740fa408180ea011c04e844500e601e404f82cf05ce0f6417980b901421d3c30486cd0e2a020205cc075008e027422282b900e60b0c03c81f32486130a03cc37b024d01ce3e58075013e01cca2683070b0201e41338075008e0274222809f00e60dec15c95910bf101e603a809f00e65134183857505de004427d95910f96011c04e8445059e01e415882b7017259b42c083330c124c8205cc07506f61f64100409f80ea025400183f7044209fc04d8047013a111415c82cf07b2009417c809f051211dc964829708a24c9c11e80b880bf017ca468487293631d205cc2e905be2c5c5ef8be10172017a04fc075013a458c0238075013a111406882b90d8e3a6412481af0246027a086c2df0451027e01283d9008e01d404e844508ba0b14453809f047a117c14b409f8e66027a068c249004a06bc23f830708be15d4399822a813f052c17e82df04ca08a480d409d888202740a8809f058618ac1ec816c813f1b1c1838575051d0276300851d051d01d602381af0506012c03a830d013a1114223860705a204c449d809f22d20b0a04fc04b00160cba04ec04b00160cbc03a8d1921c607643bb40758096047403a8143066e01cc2208131013a18ac04f810d089603444e887a91a8d050e08e807500960a0c00581af065e1104186813102a20b0a098c00720f5047602380750506111c3029219035e012c00580a306110436025800b096e25ca03ac283008e113403a804b050606bc15481d3061a52fc2fc4075808e01d40e98947008e0a0c222841300ea074c0858839071a09847e1407585061132023c075008e043421c83bf05f6458a086c047021a0ae43b98250821b01d402383bf05f60942049c2eb05be)))) (q (q (ReplayFast.packedGroup 6 0x140c02a813500ce2eb41f18e77049a022c79140559ece015400e802d1c560d24002850300f20d1479a814f083a00dc018812d175a39dc1268441027e3c8c1a0847d1eae018449588d709a6086c64340798256028a02ac02d00aa04dc09c86411c39015600e841b0096026c02a8141018a088425d81350a8603f419284b480ab0d1476a8055049a09647918ee10c0e0fc490c8ee30dd63b9202ac0371ece0d149088ed4809f3bd47a3801d1eee007411c8089005a071471580811d8500de0278ef5003a022401b80791e8d013e016803700aa022400e804f010201f47a340818136012c8e2914f267a0bcc39980151b2901f67bb81c51d8501e60df8f7680c34ca468c844680ab01d472f4037803a00dc8ac801d006e11343e084450112018403a834900e60d1c39980151a32456c1e1805480c3007401b87c1088a3d9c20e806101e20d24244406180c20c5c18680251efa125c247811b0bb50186869834b22a1016e00e8f76806f00747b3804f00ea00dc03c805b2432189c300806080f3110424d928f205e125c755812d027e0d9c01284650e4d016e0278441003a00dc8068f67010201b4311807d00ea012c1bd82fd0e664a3c00a902f26520aac7918079049a17fc02092a8806f013c03a809b006e3c8c3038235002a1ccc080805a806f024c7b38037010102660498f67006f01b412680368127150404440819e6a01f60278075012a18ac6749289004a01860c68732806f188c121402f806e2eca00ec02d1c5601d417084db0886026c01782b902c600741ae806107ca4cf41e98025242642fc14b83992c99018677a8f7904de0dbc17f401d857200bc03a84db01360b840b1801d00fa0184399407d9e8e110c1028f791cee3c8c1a383f122d9018600a80558096137477a82e305fd007603a809b05c2058c167804b07ca4cf401282972a6e00740bd8054803b110c8ad964d0bbe00746b2405580ea4cf417083e509b60b3c025806106bd00be0178f47009600bc040809b057201d425d814705c212c426d807d059e024c0ce933d00a9024e1678385052a0dbc39f408189b6158c200407d805e00b403e8f231072110c42d407d805e00b40188d590572012c221825b00fa25a4674827f11ed00be01680311ece00bc221834506820204049913e81030d0422180310102024e09c808b811654aa040c443068a390c036843d1cae3c8c0ae813909b604dc3208e1d00fe1e8c8f4928f1cb901fe2ff90f522420e5c206402f9ece00bc26d8f23059e0ae4025804f00ea026c21f84bb05c205041a2915b00c20dec7ab8f351ef20bf402084d923e501861f2837300ab255407a86731dc5013e0168e2a805f076415c802d0062012c1a0802f027201d404d843f09760b84108833b051211fc0a48297063a02ca018c1ed03d6088465b402fa9f60d248b68f78805b3d9c0428081011200bc09b8139005a00c4224807f011a07a41018297009e1fac68c4031810a04dc03b8139068a00c402692c32a5624041a087ea8063021479a94c3012500b60168ef4805f00b477a8081010a113422380891ece0d1404283410692015403094c3005e00c49788e151a42022c871405586920d041a28605227e438c02a92f10482346404c857f0292022c45581290265026623782f70006107a030c11700c23f448bf8fd2812744fc030c061022e0162045c7eb220901fe1678e09052e0ae4027861300fd02060258001005a3bd40428137027219041ff402d805a02240dd8f4680b34c4c8f9402d80b20b3c01682631e46136c0da808a80b300b41318f2303060214025844d25e201640f78022805b060c042804b010200b4a61802f0062024c22692f1258639a402c80d70045024e167808b80964c5c7614081810202260258000810306f47bb81b51ece3b0c1678061022e022c3af9121009605ec17e832706463c8c2f982270bfe17f481c843d201d00f609a813700ea110c170803d019a02041f2866f0b7102061678137007a008409a80cd015a07b403a82e1042202042c284c90bae177c2f2866d052e0ecc3994081826e349c03a403d826a04dc02180e3002a0b3c221804b004601d40448d6511aa00f404080252c9a4cf40bd91630539022609b84430b71020600a81370e6601d203cc7a30fa209142148fd10a063f4a03ac23908860692033cbad05d231ba02fc96b00a3002c00c404780ce16da014c2f1057211aa00dc69b07f500264b58393002d001e15d8d38800700240018007008e11340f78009000e000c023844d088e1814a4a913f00f211e409c4009800e000c0238447089a18140048d8d292a0cbcab581f4801f475c503400980ea055c0038003008e111c20a800f001208e422382752b96111c3029495003200a44e980d8801f001c00180470899000e00380470036112403a8003059e003c99e817a801f001c00d805f0006003c08284130102473419c805102161a1c31784830125014600182cf01020afcabe8393000e006c8e6805100be01d415c8019011202642dc800708f2572204cc39301d2461470f4089810e3f0c135829a8103000c16784131a32438c23d86cd1175003e003801b11c5000e00d800711c6001c00d810500ea003c1bd805f0006099c19740038006091c197407384fa058a02fc01b000e4eec09b8d19027211e412884e70b7101461d68f228037) (q (ReplayFast.packedGroup 6 0x21543c9803103f900d600082f1279a25aa019c2ed103a0f440198c6d00020bc44b585790aee0cac10b884f18761e048c4940d17b900ce00082f1005e20744b581b30066032c6394033800200bc40e8283128a30ec1d781210efe0a344838c628063060c04b81e4805f000401782f112d6526c0008031005e09f412f82e913d203ac54e4031805e00ac9f68001005e0f441788dc512d500be000802f05e225ac36f827d000a45441768a85168a11842a0867709260b847d2402f80020bc44b58165000209f497089e6805700041788186804b0624735401d8002297497089f680370004a7f83f48033000415284bf0d610056000852114860b5c52e4013885a000419784a30a6d001e22980a680030004188801300020054003860102de04b409f84ea802700c4000c04b0002006c017801d00320054153802b000e19340418013022e436486990d5223238bc7b58fad0c2a18b407f802501363ce4002845d061e352c03680470f461e9474f87d5057a202c21481fb093e34f40a3843f1d8e0a247ad803f00fe3c9a00cc0190d3e007200cc01b005600bc34f8e2b086a0062017c0b50185006600a801b0ee60b0c0318007087204b421580fe802b001c01981850c024864002804b0002110c20e809519d210ec2208687002a006c00980191a7a36e40d881a908fa04d42f082f911aa0d4c1c183d326de13140f885031d890066025800700660614000843b0c0248642218687002a006c0344015800e19340418015005e0f8c019809b00320094944964d22c6576c46b93a880330054343804b003600641ae80130f5e3df401a8b0d16020f3c34f808e806b0054016804b0036006408b803503122e045dc8913056900d63d791d680671a1c018c02b1c561a5c719402f805601d471c402d87a60e2200ac02f005a005400984af0ef100be19e802d0036004c26d82cf032e00bc3bc402d806200b403a80330e6500b60158007002604dc09c80a911aa34e40164033802a001c22195db22c60094b264031800e00c404d833d002a4fc401292892c9a458a018c02b000e04dc09c872b11aa00b6a2f8e26804b177c00180fe80370ae41928157000e004c0258025005a04dc00d84b5055900b6003815701fe00948de82b9083a0c4415c86010876486407b40258572009424c402b800e004c0258085026e04e401680310056180401982b902ae028c2118325055a07dc59984b5249a01ba019c02b010a04dc80080370056021409b80070066040c47d8035059e012c000802d002612d407740378d2e007201ac04b0002001c0158085026e00cc08188fb005a400400e86970f3900ce0158085000e00c40168137002604e40548115251e0f6430082c1072a0a1a015c031005a021409c81370152001c0098035089a113c691807b0c160d2c0158115221200ca01ac0850272001c04682b908920564188403387b2261a018c0850272001c01880330572023401c4033827211342278d230ee6182c1a540319a36001a016c0850272001c00d82b9011a00b4112877325121122016c085000e006c016803106220214003801b086e007401681af027224bc025813700ee004c15c81b10292193404180a9092a0f6401882c1073a161417086971f4900c609c808d057205640a88448805b04e400d808d057204dc0548013092a00b40ac928f089100b6009804b07b223dc86d819a803704dc09c80a90026125432082390036055c0518325028a07dc7048345089e057c037866e8037107411c8137027202a4009849500ee1904a148e09004a024423740078036001c016869d1f0d006e0198089003606f4016869d1df5006e00d8031005900ce00d8089000e04e409b86411bf21a74016c01b027204dc0038f771c5602240de81c31dea1904761401b803610ec00e928f0059001e003801b8036105a003c437003a00b42218437003a001c018c69d1c61001e2218137027202a40098007086e007434e843d086e045c7ae8f3b1eda00d412b806d00b100be1b7949b00a600ba016c6970d3a3e6a009c01300e6026c06a40138202004c0fb80fb042201d409c807301a619bc00980fb042201d409c807301a601340ed81f7052e00b4a5a83451f3e08743bd402d81f60a5c009856f03d2102413f81f7042201d409c813701fa076c101864100e60134069802d1b7a012c0118321033d00b61c382812b8e02aca544013861a00c414b8013020200b2018c0310027004c0394031a67a138439980a3267a00b4018830d04fe1a1c01e824b14d900c6051933d09c2102413e81e90e661c1c26685850d861322016c4e1005a0054399402d8532028c204827d03d219bc38380330b09007601b8089003a3d9c20e803103061224016844500b606fc282811903723b0c2428f23040a2eb2016c01d1eee3d9c018806b030600dc044801d005a06fc2828119037238ac761842508824bc43e88f571e4643d404c85ff0082103479a84d12c523dfa018c04f1dea00dc00e8f67068a01547e88623006240ac12c82148063015400e804b005a396404d80790976050476f80371ece0d147e8806d0c46109c3eb87a70fa243d4044803108820d04806803f00ca04b40308f23049a01fa030d00d07e2018449588d7206211942074065826a3aac045945900c9015600e8345047200dc01680311ece3cd403c8349000a) (ReplayFast.packedGroup 6 0x9d40048cc50d4e24f402e868107fa16e2008c009002e02ec00882cf04f6007200bc01d00121a9c00181b3245a006c4584011803a00243538007002248b44584011803a002400383b907a61a9c00181b307ea23dc038834d1a7a0d2401081eb065a428c91e82750191001ea1580068013000c0d98009003600e400e8899005a19ca004c039003a0f4c18290690ce5001e33992ff077a09d40c04003803a000c2348039000d000e00e83a703060e0423481e90366002401c807d0d8e055c20a880d060e005c03d8581267a237c4ac8003171619fc5c64009803a0e0406e8469036601f4004866f002235d40418e72802300740d983a700da0f5c02c8063057d0026008801d070200246e9808a8013007423480df00b60022013c6df00dd003e399800e804b1c1c1ed8037231209e4027401d801a0234047400d8102003400e802517ee01245d84025801a0094025805b007a2f9a00ec025003a09d425e4025804a0074005800d004e00a402680330f1221249b48af1212a151c00b8157057200c47384029955e52345fb402797e2012c6484025803a09d400683050472014429a8027212a056c01281b717e5009e00e80512936323a012c01d00a21e0c3be909502b601ac5d6401d8026007401d8054803b00740068025012602547374025803a055c029806f003a00340fc8087002600ac0128ad8803b003401881af001e349c0fc815700de00e4033804700c2010c00e8021038e025a006c02900ae008c00683df07920ea41b7806924d60f8464080850f71003601781f900be1a1c00682751f4a19e400a8b7e801b009c006405f805e0f7400a8b96805f00a402b802300be00bc1ea827729f255a43bf87e51b1e315202fcc6300b631ca02bc0290026015600581f9002a015a014c04100aa0a0c014801315b100a601482b900e60b3c02a90950b5a31b202ac47b03f20154017809124ad01560058af100aa03b2014cca1013200a40098c728053328404c81af03f200a4065805f080a0222014c1f9036600a40a94099994207e404c89530123024486a800329f22ec204cc1f900160224650802f80aa30b4a4d948d1852081c613402b80662f72003c02f000d00660158018801302c400340018002002202fc00100bd025e0158284812b00040eb409384d2001a02bc00100ad02460008350811f0d0c003408d823e001a045c001021d02260008318810f00040ba408580020482041c0010601020640e800680ff0004177407d8002525a03dc001248101e601589b880ef0004a594075800205f2039c001136501be000896a802f000400b406d800215f2035c1cd000d01a69dc800680cf0004b084065800253fa031c0012b21018670c800680b7542400340598056517202ad3bd000d014e8a98006809f00040158e0c809b5034003404b9b5a001a024c2dd000d011e00091a0806702fc00340318002038200fc087000d007600080da802b0bac003401385da001a007c02b04550036000800702221a1c42c8ea0800f0004003801d01f2000400e80070016008c0078547001a09d401c8a74801f00ac1858001000e007407c8007001a09d4009800f267a19ca009c001000e003413a801d0016008c00a82b9055e4cf48c280df075e007a007c007001a09d400e800b0046005499e8001000e003413a800b230a031a006c00707a60e24003933d005600042058013000f0004006803112d6296c33b82b9285a281c843800f000d00c60158001003a00fc011800d014a167c36f803309be07dc0238a5b08a6430c42788550fb61d1c3c98031097237fc1cd8037140d011e000802b003a003401f80230a821b7c2cf8a4b0462072450383db0416039c52d8001003a029433b87e680670004006801d00660292018c001003a02940068a2d006211b2003c0010056168c33b801d014a114c003403f80560a0c0e04033817a296a003c84f10a61d1c3aa84b901ca001a00ac00109c5004e0058190801b0004023801d001a008c1ef82e30276245401f8707002600548c483cb006500fe000801d001a008c0528047007e38fc423875705d248ac0008a20808f000400e800d00461b841ab83df060a1cca01fc001002629d2019cd5f14a1004e023800d866e0004006801307be00cc1d4804907c1004e000800d06da27fa006c0010026007405287b101e60b8c1b68363027600fc0068a2680270f7c00940498f7241b44d14047803a1c2a01fc0011431007601583bf003a50b4023401d80020abc1678047007e0f7c0ed818309e20a0c00e4047800200fc14182b9055e0f7c36f82e922be066201fc001007e055c157804105060b3c4f88a5d212a281c0ed81830cfe296a020c02b077d003e0008183035a003a01fc02b077e00ac1f28001059e002c99e81d4807b0b3c3cb403b80560f1201cc02b061500de383820e806b0a0c186403387a200041e58a06806300042338d57014900be01782fd268e062c339800b02f62472017d34705d62ed2015c00100560bc40178017077a0f4c4d983ec805f00bc17082f10dbe00147c1915101e248647d286931f3100be01582f100a21b7c002915101e2150490c804880570004018802b05e200bc4b5827d0aee00cc17188c3140228143bb832880670bb4018c00104fa1574015c013000200d43dc803302ca00bc1e882830b2600ec1ae802b19f2))) (q (ReplayFast.packedGroup 3 0xe9c0d1838103d20eec1f383450676005c0ec83a111be01dc03c40178ce6007400081b3002b0364060401186e20042003c0071d7a0d94025818a802319cc00380b68013007499e800d09aa00340ad8547000e00047628e1b003e0ae458182171619001e0d98003007205ea001d33d0039000601c8015001a0074001800707260024008800112aa0d62004c00d003a002400184d50a8e001c1c982b9002204f40ad8ee8802300740048007117500260d9801d00ea01b4022807f1161001e0d980110572019400c949d0366004415c80190012001c00e801721f6184415f4017860a0042003c0110012007400382a50432) (q (ReplayFast.packedGroup 2 0x832002c0090009002e0f480068013000c1e18026800f00040068003002600fc54240038002014415c80010016010401140018072007400484690006005c0008011000d000600b801d001211a40018673285a0f4c02c83a7000206cc1a280150002438c11993330ba6441c224401780060074004846907a6) (ReplayFast.packedGroup 1 0x20cdc0034001800600040114003800606bc00780070016002402082b9059e001485680f10d4e00943694009800e06bc01a80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38259 : (runProg 6 (evenMask 217) (s38259,get4 s38259 0) p38259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h46 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7724,(R u1 Z3 1)⟩,⟨(R Z750 u13 13),Z4769,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1091,Z4923,Z1091,Z1091⟩,⟨(R Z1974 u104 104),(R Z5789 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6989,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z331,(R Z4260 u84 84),Z331,Z331⟩,⟨Z1317,(R Z5194 u84 84),Z1317,Z1317⟩,⟨Z2193,Z6126,Z2193,Z2193⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4519,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5334 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7774 u104 104),(R u65 Z28 65)⟩,⟨Z883,(R Z4792 u84 84),Z883,Z883⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4063,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1144 u88 88),(R Z4946 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,Z5954,Z2003,Z2003⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z360,(R Z4308 u84 84),Z360,Z360⟩,⟨Z1346,Z5217,Z1346,Z1346⟩,⟨Z2225,(R Z6202 u104 104),Z2225,Z2225⟩,⟨Z3207,(R (R Z7402 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z548 91),(R Z4592 u103 103),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1499 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R (R Z7483 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R (R Z7814 u64 64) u104 104),(R u1 Z45 1)⟩,⟨Z959,(R Z4818 u103 103),Z959,Z959⟩,⟨(R u100 Z1860 100),Z5603,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2708 113),(R Z6805 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4103,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1196 u88 88),Z4972,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2978,(R (R Z7193 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1392 91),Z5245,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2252 60),Z6270,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R (R Z7421 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z579,(R Z4628 u103 103),Z579,Z579⟩,⟨(R u93 Z1533 93),Z5422,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z6546,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3620,Z7552,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1000 24),Z4854,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1936,Z5645,Z1936,Z1936⟩,⟨Z2777,Z6870,Z2777,Z2777⟩⟩,⟨⟨(R Z297 u78 78),Z4219,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1215 24),Z5010,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2162 u46 46),(R Z6070 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 Z3007 60),(R Z7266 u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4414,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1425,Z5292,Z1425,Z1425⟩,⟨(R Z2291 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3355,(R (R Z7450 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z614 u80 80),Z4688,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5458,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6614 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3679,Z7694,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7734,(R u1 Z14 1)⟩,⟨(R Z773 u80 80),Z4775,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u36 36),(R Z5513 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2553 113),Z6694,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z163 u36 36),Z4029,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1107 24),(R Z4929 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1983,Z5802,Z1983,Z1983⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7011 u104 104),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z343,(R Z4270 u84 84),Z343,Z343⟩,⟨Z1327,(R (R Z5200 u84 84) u103 103),Z1327,Z1327⟩,⟨Z2203,Z6146,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7355,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z519,Z4526,Z519,Z519⟩,⟨(R u93 Z1487 93),(R Z5343 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z6400 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R Z7470 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,Z7791,(R u65 Z32 65)⟩,⟨Z908,Z4799,Z908,Z908⟩,⟨(R Z1789 u36 36),(R Z5560 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2604 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4077,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),Z4953,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2038 56),Z5974,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2927 113),(R Z7106 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4317,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1352,Z5226,Z1352,Z1352⟩,⟨Z2236,Z6216,Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),Z4600,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5388 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2409 109),Z6494,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3555,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7824,(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z4824,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5619,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2726 113),Z6815,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4116,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1200,Z4980,Z1200,Z1200⟩,⟨Z2133,Z6030,Z2133,Z2133⟩,⟨Z2991,(R (R Z7197 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4372,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1396 91),Z5262,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u60 Z2261 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3324,(R (R Z7437 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z588 u16 16),(R Z4643 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3637,(R Z7565 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1004,Z4874,Z1004,Z1004⟩,⟨(R Z1945 u46 46),Z5720,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2781 u120 120),(R Z6909 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z308,Z4226,Z308,Z308⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5027,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2176,Z6082,Z2176,Z2176⟩,⟨(R u60 Z3054 60),Z7275,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨(R u60 Z1429 60),Z5305,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R (R Z7454 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4735 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u88 88),Z5474,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),(R Z6622 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3689,(R Z7706 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z7747 u64 64) u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1749 100),Z5519,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2557 113),(R Z6712 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u36 36),Z4043,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1128,Z4935,Z1128,Z1128⟩,⟨Z1990,(R Z5821 u103 103),Z1990,Z1990⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7017,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4288 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1333,(R Z5206 u84 84),Z1333,Z1333⟩,⟨Z2210,Z6170,Z2210,Z2210⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7370 u104 104),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z537 u27 27),Z4535,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u93 Z1491 93),(R Z5347 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6414,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,(R (R Z7474 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7800 u104 104),(R u1 Z37 1)⟩,⟨(R Z930 u84 84),(R Z4805 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),Z5570,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z4959,Z1186,Z1186⟩,⟨Z2045,Z5986,Z2045,Z2045⟩,⟨Z2942,(R Z7157 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4327,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨Z2240,Z6228,Z2240,Z2240⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z560,Z4614,Z560,Z560⟩,⟨(R u29 Z1507 29),(R (R Z5395 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6510,Z2435,Z2435⟩,⟨Z3589,Z7495,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7833,(R u65 Z69 65)⟩,⟨Z992,Z4831,Z992,Z992⟩,⟨Z1871,(R Z5626 u103 103),Z1871,Z1871⟩,⟨Z2743,Z6834,Z2743,Z2743⟩⟩,⟨⟨Z283,Z4194,Z283,Z283⟩,⟨(R u24 Z1207 24),Z4985,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2150,(R (R Z6042 u16 16) u80 80),Z2150,Z2150⟩,⟨(R Z2995 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z460 14),Z4386,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 Z1407 91),Z5278,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2272,(R (R Z6312 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3331,(R (R Z7441 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z595,Z4655,Z595,Z595⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5435 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7605 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1008 24),(R Z4881 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1957,(R Z5727 u103 103),Z1957,Z1957⟩,⟨Z2785,(R (R Z6939 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z315,Z4236,Z315,Z315⟩,⟨(R Z1278 u27 27),(R Z5034 u103 103),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2183,Z6090,Z2183,Z2183⟩,⟨(R u60 Z3061 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z500,Z4446,Z500,Z500⟩,⟨(R u60 Z1433 60),(R Z5318 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3386,(R (R Z7458 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4740,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5481 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6656,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,Z7713,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7756,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4786 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1753 100),Z5536,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2579 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z4056,Z178,Z178⟩,⟨Z1140,(R Z4941 u84 84),Z1140,Z1140⟩,⟨Z1998,Z5838,Z1998,Z1998⟩,⟨(R u56 Z2852 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z354,(R Z4293 u84 84),Z354,Z354⟩,⟨Z1342,Z5213,Z1342,Z1342⟩,⟨Z2215,Z6182,Z2215,Z2215⟩,⟨Z3198,(R Z7382 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z544 91),Z4547,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1495 93),(R Z5366 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6428,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3489,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7805 u104 104),(R u1 Z41 1)⟩,⟨Z934,Z4811,Z934,Z934⟩,⟨(R u100 Z1853 100),Z5599,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2628,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z249 14),Z4095,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1192,Z4966,Z1192,Z1192⟩,⟨Z2083,(R Z6000 u104 104),Z2083,Z2083⟩,⟨(R u60 Z2959 60),(R Z7180 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4340 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1388 91),(R Z5239 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2245 60),Z6250,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7417 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z569,(R Z4623 u103 103),Z569,Z569⟩,⟨(R u93 Z1527 93),(R Z5406 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6532 u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3614,Z7516,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3923,(R Z7847 u64 64),Z88⟩,⟨(R u24 Z996 24),Z4850,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1917 109),Z5633,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z6856 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z292,Z4200,Z292,Z292⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5004 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z2157 u46 46),Z6058,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2999,(R Z7240 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z471 14),Z4399,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u91 Z1411 91),(R Z5285 u103 103),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u100 Z2279 100),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3339,(R (R Z7446 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z607,Z4675,Z607,Z607⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5441,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2509 113),(R Z6606 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7622 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4892,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z321,(R Z4254 u84 84),Z321,Z321⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5042,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2187,Z6106,Z2187,Z2187⟩,⟨(R u60 Z3068 60),(R (R Z7301 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4451,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1451,(R Z5325 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3425,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z724,Z4745,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5488,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6666,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3718,Z7719,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨Z767,Z4770,Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6688 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z139,Z4025,Z139,Z139⟩,⟨Z1095,Z4924,Z1095,Z1095⟩,⟨Z1975,(R Z5790 u103 103),Z1975,Z1975⟩,⟨(R (R Z2835 u120 120) u127 127),Z6994,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z332,(R Z4261 u84 84),Z332,Z332⟩,⟨Z1321,(R Z5195 u84 84),Z1321,Z1321⟩,⟨Z2197,Z6130,Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z5335 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6386,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,Z7776,(R u65 Z29 65)⟩,⟨Z894,(R Z4793 u84 84),Z894,Z894⟩,⟨Z1783,Z5553,Z1783,Z1783⟩,⟨(R u49 Z2591 49),(R Z6771 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z4065,Z194,Z194⟩,⟨(R Z1145 u88 88),(R Z4947 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R u49 Z2895 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4313,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1347,Z5220,Z1347,Z1347⟩,⟨Z2229,(R Z6204 u104 104),Z2229,Z2229⟩,⟨Z3208,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z550 91),Z4595,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R Z5383 u84 84),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6438,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3500,(R (R Z7484 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z7820,(R u65 Z62 65)⟩,⟨(R Z960 u27 27),Z4819,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u100 Z1864 100),Z5606,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2713 113),(R Z6810 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,Z4104,Z263,Z263⟩,⟨(R Z1197 u88 88),Z4973,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1393 91),Z5259,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 Z2254 60),Z6278,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z580,(R Z4631 u103 103),Z580,Z580⟩,⟨(R u93 Z1535 93),(R Z5423 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6550,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3632,Z7553,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3986 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1001 24),Z4857,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1937,(R Z5717 u103 103),Z1937,Z1937⟩,⟨Z2778,Z6871,Z2778,Z2778⟩⟩,⟨⟨(R Z298 u78 78),Z4220,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5021 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2164,Z6074,Z2164,Z2164⟩,⟨(R u91 Z3041 91),(R Z7269 u104 104),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u14 Z478 14),Z4415,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 Z1426 60),Z5296,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,(R (R Z7451 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R Z6616 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3680,Z7701,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7739,(R u1 Z16 1)⟩,⟨(R Z774 u80 80),(R Z4776 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u36 36),Z5514,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2554 113),Z6696,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u36 36),Z4031,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1108 24),Z4930,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1984,Z5805,Z1984,Z1984⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7012 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z347,(R Z4277 u84 84),Z347,Z347⟩,⟨Z1328,(R Z5201 u84 84),Z1328,Z1328⟩,⟨Z2204,Z6154,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7360,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z521,Z4527,Z521,Z521⟩,⟨(R u93 Z1488 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6406,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,(R (R Z7471 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7797 u104 104),(R u65 Z34 65)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨(R u100 Z1799 100),(R Z5561 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2605 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),Z4955,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2039,Z5976,Z2039,Z2039⟩,⟨(R u113 Z2928 113),(R Z7145 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4318,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1353,(R Z5227 u103 103),Z1353,Z1353⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,Z4601,Z556,Z556⟩,⟨(R u29 Z1504 29),(R (R Z5390 u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7829 u64 64),(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4827,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1868 100),Z5620,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2731,(R Z6817 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z270,(R Z4190 u84 84),Z270,Z270⟩,⟨(R u24 Z1203 24),Z4982,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z2992,(R (R Z7198 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4377,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u91 Z1400 91),Z5263,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R Z2264 u36 36),(R (R Z6298 u16 16) u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3325,(R (R Z7438 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u16 16),(R Z4644 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5429,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3639,Z7582,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1005,(R Z4876 u103 103),Z1005,Z1005⟩,⟨(R Z1946 u46 46),Z5723,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2782 u120 120),(R (R Z6917 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z309,Z4227,Z309,Z309⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5029 u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2177,Z6084,Z2177,Z2177⟩,⟨(R u60 Z3055 60),Z7280,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z489,(R Z4439 u103 103),Z489,Z489⟩,⟨Z1430,(R Z5313 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z7455 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4736,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1655 u80 80),Z5475,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R Z6624 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3691,(R Z7708 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7749,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4782,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1750 100),Z5533,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2558 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z4044,Z172,Z172⟩,⟨Z1131,(R Z4937 u84 84),Z1131,Z1131⟩,⟨Z1993,(R Z5823 u103 103),Z1993,Z1993⟩,⟨(R u56 Z2846 56),Z7019,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4289 u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1335,Z5208,Z1335,Z1335⟩,⟨Z2211,(R (R Z6174 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7375 u104 104),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z539,Z4536,Z539,Z539⟩,⟨(R u93 Z1492 93),(R Z5350 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z6418 u104 104),Z2382,Z2382⟩,⟨Z3465,(R (R Z7475 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7801 u104 104),(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z4806,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1847 100),Z5572,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2615 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4091 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z4960,Z1187,Z1187⟩,⟨(R u56 Z2046 56),Z5988,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2946,Z7167,Z2946,Z2946⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4334,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1357,Z5233,Z1357,Z1357⟩,⟨Z2241,(R (R Z6234 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4615,Z565,Z565⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5397 u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6512,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3591,Z7496,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R Z7839 u64 64),(R u65 Z70 65)⟩,⟨Z993,Z4832,Z993,Z993⟩,⟨(R u45 Z1873 45),(R Z5627 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2748 56),Z6835,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z285,Z4195,Z285,Z285⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4986,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R Z2996 u124 124),Z7209,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4390 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u91 Z1408 91),Z5279,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u100 Z2273 100),(R (R Z6314 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3333,(R (R Z7442 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4656,Z599,Z599⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5436,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R Z7610 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,Z4884,Z1009,Z1009⟩,⟨Z1960,(R Z5730 u103 103),Z1960,Z1960⟩,⟨(R Z2786 u120 120),(R (R Z6941 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z317,Z4246,Z317,Z317⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5036,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2184,Z6092,Z2184,Z2184⟩,⟨(R u60 Z3062 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z501,Z4447,Z501,Z501⟩,⟨(R u91 Z1440 91),(R Z5320 u84 84),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2318 109),Z6358,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R Z7459 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4742,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1659,(R Z5482 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2526 49),Z6658,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3710,Z7715,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4788 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4060 u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1141,(R Z4943 u84 84),Z1141,Z1141⟩,⟨Z1999,Z5841,Z1999,Z1999⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7069 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4295 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1343,(R Z5214 u103 103),Z1343,Z1343⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨Z3199,Z7386,Z3199,Z3199⟩⟩,⟨⟨Z545,Z4548,Z545,Z545⟩,⟨(R u93 Z1496 93),(R Z5367 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6430,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,(R (R Z7479 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7808 u104 104),(R u1 Z42 1)⟩,⟨Z936,Z4813,Z936,Z936⟩,⟨(R u100 Z1854 100),(R Z5600 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6801,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u14 Z255 14),Z4096,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1193,Z4968,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z406,Z4342,Z406,Z406⟩,⟨(R u91 Z1389 91),Z5240,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2246,Z6254,Z2246,Z2246⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7418 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z573,(R Z4624 u103 103),Z573,Z573⟩,⟨(R u93 Z1528 93),(R Z5410 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6534,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3615,Z7517,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3938,(R Z7850 u64 64),(R u1 Z89 1)⟩,⟨Z997,(R Z4851 u103 103),Z997,Z997⟩,⟨(R Z1920 u103 103),Z5636,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,(R Z6857 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),Z4202,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1212 24),Z5005,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2158 u46 46),Z6060,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7244,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u14 Z472 14),Z4401,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1412 91),(R Z5286 u103 103),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2281,(R (R Z6322 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3341,(R (R Z7447 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z611,Z4676,Z611,Z611⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5455,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2510 113),(R Z6608 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7627,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4019 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z4896,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),Z5738,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 Z2797 56),Z6956,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z323,(R Z4256 u84 84),Z323,Z323⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5045,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2188,(R (R Z6110 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u60 Z3072 60),(R (R Z7302 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4452,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5329 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6368,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4746,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5489,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6672 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,Z7720,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7727,(R u1 Z9 1)⟩,⟨(R Z771 u80 80),Z4771,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6690,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z141,Z4027,Z141,Z141⟩,⟨(R u24 Z1098 24),Z4926,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1976 u104 104),(R Z5794 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7000 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z334,(R Z4262 u84 84),Z334,Z334⟩,⟨Z1322,(R Z5197 u84 84),Z1322,Z1322⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨(R (R u60 Z3078 60) u64 64),Z7344,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z513,(R Z4521 u103 103),Z513,Z513⟩,⟨(R u93 Z1485 93),(R Z5338 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6388,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (R Z7468 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7779,(R u65 Z30 65)⟩,⟨Z906,(R Z4794 u84 84),Z906,Z906⟩,⟨(R Z1787 u36 36),Z5554,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2602 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4068,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z4950 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2033 56),Z5964,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u49 Z2907 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4314,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,Z5222,Z1348,Z1348⟩,⟨Z2232,Z6210,Z2232,Z2232⟩,⟨Z3209,(R (R Z7404 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z551,Z4596,Z551,Z551⟩,⟨(R u29 Z1501 29),(R Z5384 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),Z6442,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3505,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7821,(R u65 Z63 65)⟩,⟨(R Z962 u27 27),Z4820,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5617 u103 103),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2714 113),Z6813,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4114,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1198 u88 88),Z4974,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,(R (R Z7195 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4362,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1394 91),(R Z5260 u103 103),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2255,Z6282,Z2255,Z2255⟩,⟨Z3321,(R (R Z7435 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z581,(R Z4632 u103 103),Z581,Z581⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6554,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3633,Z7554,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3988 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1002 24),(R Z4868 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1940,Z5718,Z1940,Z1940⟩,⟨Z2779,(R Z6873 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z299 u78 78),(R Z4223 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5023,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨(R u91 Z3045 91),(R Z7270 u104 104),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z479,Z4416,Z479,Z479⟩,⟨Z1427,Z5298,Z1427,Z1427⟩,⟨(R u45 Z2303 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z616 u80 80),Z4704,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1645,Z5462,Z1645,Z1645⟩,⟨(R u113 Z2515 113),(R Z6618 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3682,Z7703,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7741 u104 104),(R u1 Z18 1)⟩,⟨Z776,Z4777,Z776,Z776⟩,⟨(R Z1736 u36 36),Z5515,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2555 113),(R Z6698 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z165 u36 36),Z4032,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1111 24),Z4931,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1987,Z5809,Z1987,Z1987⟩,⟨(R u56 Z2841 56),(R (R Z7015 u64 64) u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4280 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,(R Z5202 u84 84),Z1329,Z1329⟩,⟨Z2205,Z6156,Z2205,Z2205⟩,⟨Z3158,(R Z7362 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z533 u27 27),Z4531,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1489 93),(R Z5345 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R (R Z7472 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7798 u104 104),Z35⟩,⟨Z927,Z4802,Z927,Z927⟩,⟨(R u100 Z1800 100),(R Z5564 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2612 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4079,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1158 24),Z4957,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2040 56),Z5978,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2933 113),(R Z7148 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4325,Z380,Z380⟩,⟨Z1354,Z5228,Z1354,Z1354⟩,⟨Z2238,Z6220,Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u91 Z557 91),Z4602,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1505 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z6502 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,Z7490,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7830,(R u65 Z67 65)⟩,⟨(R u24 Z990 24),Z4829,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5623,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2734,(R Z6831 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z276,(R Z4191 u84 84),Z276,Z276⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4983 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2144,Z6036,Z2144,Z2144⟩,⟨(R Z2993 u124 124),(R (R Z7199 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z455,Z4378,Z455,Z455⟩,⟨(R u91 Z1402 91),Z5266,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2269,(R (R Z6306 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3327,(R (R Z7439 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z591 u16 16),Z4649,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6578,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3641,Z7584,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1006 24),(R Z4877 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1948 u46 46),(R Z5725 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2783 u120 120),(R (R Z6936 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z310,Z4231,Z310,Z310⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5030 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2178,Z6086,Z2178,Z2178⟩,⟨(R u60 Z3056 60),(R Z7286 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z495,(R Z4440 u103 103),Z495,Z495⟩,⟨(R u60 Z1431 60),(R Z5314 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,(R (R Z7456 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4737,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5476,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6636,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3706,(R Z7709 u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7751,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4784 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1751 100),(R Z5534 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2575,(R Z6723 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u100 Z174 100),Z4054,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1138,(R Z4938 u84 84),Z1138,Z1138⟩,⟨Z1994,(R Z5826 u103 103),Z1994,Z1994⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7024,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4290 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,Z5209,Z1336,Z1336⟩,⟨Z2212,(R (R Z6176 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3195,(R (R Z7376 u64 64) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z541 91),Z4545,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1493 93),(R Z5364 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6422,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R (R Z7476 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7803 u104 104),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4807,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1848 100),Z5575,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2616 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R Z4092 u103 103),Z244,Z244⟩,⟨Z1190,Z4961,Z1190,Z1190⟩,⟨(R u56 Z2050 56),Z5990,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z2947 60),(R Z7169 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4336,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4616,Z567,Z567⟩,⟨(R u29 Z1509 29),(R Z5401 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6516,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3596,Z7498,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z7840,(R u65 Z71 65)⟩,⟨(R u24 Z994 24),Z4833,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1905 109),(R Z5630 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2749 56),(R Z6838 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z286,Z4196,Z286,Z286⟩,⟨(R u24 Z1209 24),Z4989,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2152,Z6050,Z2152,Z2152⟩,⟨Z2997,(R Z7219 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z466 14),(R Z4392 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u91 Z1409 91),Z5280,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2275,(R (R Z6316 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3335,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z601,Z4666,Z601,Z601⟩,⟨(R u93 Z1581 93),Z5437,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6590,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3649,(R (R Z7611 u64 64) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z4887,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,Z5732,Z1967,Z1967⟩,⟨Z2787,(R (R Z6942 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z318,Z4247,Z318,Z318⟩,⟨(R u93 Z1286 93),Z5037,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z6094,Z2185,Z2185⟩,⟨(R u60 Z3066 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z505,Z4449,Z505,Z505⟩,⟨(R u91 Z1442 91),(R Z5321 u84 84),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2319 109),Z6360,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4743 u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6660,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3715,Z7716,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,Z7763,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4790 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6756 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z182 100),Z4061,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1142 u88 88),(R (R Z4944 u84 84) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z5845,Z2001,Z2001⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z357,(R Z4296 u84 84),Z357,Z357⟩,⟨Z1344,Z5215,Z1344,Z1344⟩,⟨Z2222,Z6194,Z2222,Z2222⟩,⟨Z3205,(R (R Z7398 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z546 91),(R Z4590 u103 103),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1497 93),(R Z5368 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,(R (R Z7481 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7812 u104 104),(R u1 Z43 1)⟩,⟨(R Z957 u27 27),Z4815,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u100 Z1858 100),Z5601,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6802,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4099,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1194,Z4970,Z1194,Z1194⟩,⟨Z2107,Z6006,Z2107,Z2107⟩,⟨Z2965,(R (R Z7191 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z4346,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1390 91),Z5241,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 Z2248 60),Z6258,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,(R (R Z7419 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z574,(R Z4625 u103 103),Z574,Z574⟩,⟨(R u93 Z1530 93),Z5418,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2467,(R Z6538 u104 104),Z2467,Z2467⟩,⟨Z3618,Z7518,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3975,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z998,Z4852,Z998,Z998⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨Z2769,(R Z6859 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),Z4203,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1213 24),Z5006,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2159 u46 46),Z6062,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7245,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z475,Z4403,Z475,Z475⟩,⟨Z1413,(R Z5287 u103 103),Z1413,Z1413⟩,⟨(R u100 Z2283 100),(R (R Z6326 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3351,(R (R Z7448 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z612 u80 80),Z4686,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5456 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z6610 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R Z7629 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4020 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z4921 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u104 104),Z5741,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2804 63),Z6985,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z328,(R Z4257 u84 84),Z328,Z328⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7303 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z509,Z4462,Z509,Z509⟩,⟨(R u29 Z1468 29),(R Z5331 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4749,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6674,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3722,Z7721,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,Z7730,(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4773,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1733 u36 36),Z5512,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2552 113),Z6692,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z158,Z4028,Z158,Z158⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨Z1978,Z5796,Z1978,Z1978⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7009 u104 104),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z340,(R Z4263 u84 84),Z340,Z340⟩,⟨Z1323,(R Z5199 u84 84),Z1323,Z1323⟩,⟨Z2199,(R Z6138 u104 104),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7353,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z517,(R Z4523 u103 103),Z517,Z517⟩,⟨(R u93 Z1486 93),(R Z5341 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6394,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z7469 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7785,(R u65 Z31 65)⟩,⟨Z907,(R Z4797 u84 84),Z907,Z907⟩,⟨(R Z1788 u36 36),(R Z5559 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2603 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4070,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1148,Z4952,Z1148,Z1148⟩,⟨Z2034,(R (R Z5970 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4316,Z366,Z366⟩,⟨Z1349,Z5224,Z1349,Z1349⟩,⟨Z2235,Z6212,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4599,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1502 29),(R Z5385 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6446 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,(R (R Z7486 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7823,(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z4821,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5618,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2719 113),Z6814,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4115,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1199 u88 88),Z4977,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6028 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R (R Z7196 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1395 91),Z5261,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2258 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3323,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z585,(R Z4642 u103 103),Z585,Z585⟩,⟨(R u29 Z1555 29),Z5425,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6558,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3635,(R Z7556 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3989,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,Z4869,Z1003,Z1003⟩,⟨Z1943,Z5719,Z1943,Z1943⟩,⟨Z2780,(R (R Z6886 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z300,(R Z4224 u103 103),Z300,Z300⟩,⟨(R u24 Z1218 24),Z5024,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2175,Z6080,Z2175,Z2175⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7271 u64 64) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z483,Z4425,Z483,Z483⟩,⟨(R u60 Z1428 60),Z5301,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6342 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3372,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z617 u80 80),Z4734,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5473 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6620 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3684,(R Z7705 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7745 u104 104),(R u65 Z19 65)⟩,⟨Z830,Z4778,Z830,Z830⟩,⟨Z1737,Z5516,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z6710 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z166 u36 36),Z4042,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1127,Z4932,Z1127,Z1127⟩,⟨Z1989,(R Z5817 u103 103),Z1989,Z1989⟩,⟨(R u56 Z2843 56),Z7016,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4284 u84 84) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,(R Z5203 u84 84),Z1330,Z1330⟩,⟨Z2209,Z6158,Z2209,Z2209⟩,⟨(R (R Z3180 u61 61) u64 64),Z7364,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),Z4534,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1490 93),(R Z5346 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6410,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3463,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7799 u104 104),(R u1 Z36 1)⟩,⟨Z928,Z4804,Z928,Z928⟩,⟨(R u100 Z1801 100),Z5566,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2613 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4087,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,(R Z4958 u103 103),Z1164,Z1164⟩,⟨(R u56 Z2044 56),Z5980,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2939 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4326,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2239,Z6224,Z2239,Z2239⟩,⟨Z3306,(R (R Z7409 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u91 Z558 91),Z4604,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5392 u84 84) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6504 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3570,Z7494,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7832 u64 64),(R u65 Z68 65)⟩,⟨Z991,(R Z4830 u103 103),Z991,Z991⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5625 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u56 Z2736 56),Z6833,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z277,(R Z4192 u84 84),Z277,Z277⟩,⟨(R u24 Z1206 24),Z4984,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨(R Z2994 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,Z4379,Z459,Z459⟩,⟨(R u91 Z1406 91),(R Z5277 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u100 Z2270 100),(R (R Z6310 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3328,(R (R Z7440 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4651,Z593,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5434,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2494 49),Z6580,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3642,(R Z7587 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1007 24),(R Z4878 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1956,(R Z5726 u103 103),Z1956,Z1956⟩,⟨(R Z2784 u120 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z314,Z4235,Z314,Z314⟩,⟨Z1254,(R Z5031 u103 103),Z1254,Z1254⟩,⟨Z2182,Z6088,Z2182,Z2182⟩,⟨(R u60 Z3060 60),(R Z7291 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z499,Z4442,Z499,Z499⟩,⟨(R u60 Z1432 60),(R Z5316 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,(R (R Z7457 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4738,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5479,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6638,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3707,Z7712,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7752,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4785 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1752 100),Z5535,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2578 49),Z6729,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4055,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1139,(R Z4939 u84 84),Z1139,Z1139⟩,⟨Z1996,(R Z5830 u103 103),Z1996,Z1996⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7030 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z353,(R Z4292 u84 84),Z353,Z353⟩,⟨Z1337,Z5211,Z1337,Z1337⟩,⟨Z2214,Z6178,Z2214,Z2214⟩,⟨Z3197,Z7377,Z3197,Z3197⟩⟩,⟨⟨Z543,Z4546,Z543,Z543⟩,⟨(R u93 Z1494 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z6426,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,(R (R Z7477 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7804 u104 104),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z4808,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1852 100),Z5579,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2617 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,⟨Z1191,Z4964,Z1191,Z1191⟩,⟨(R Z2052 u36 36),(R Z5998 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u60 Z2958 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4339 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z5238,Z1359,Z1359⟩,⟨Z2243,Z6242,Z2243,Z2243⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7416 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z568,(R Z4622 u103 103),Z568,Z568⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5403 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6518,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3613,(R Z7500 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z7843,Z87⟩,⟨(R u24 Z995 24),Z4836,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1906 109),Z5632,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),(R Z6840 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z289,Z4198,Z289,Z289⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5003,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2156,Z6052,Z2156,Z2156⟩,⟨(R Z2998 u124 124),Z7221,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z470 14),Z4395,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u91 Z1410 91),Z5283,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u100 Z2277 100),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3337,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z605,Z4668,Z605,Z605⟩,⟨(R u93 Z1582 93),Z5438,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R Z6604 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4889,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z320,Z4248,Z320,Z320⟩,⟨(R u93 Z1287 93),Z5040,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨(R u60 Z3067 60),(R (R Z7300 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4450,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1445 91),(R Z5322 u84 84),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4744,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,Z7718,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7769 u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4791 u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R Z5551 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6761,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4062,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1143 u88 88),(R Z4945 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2002,Z5855,Z2002,Z2002⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7076 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4306 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1345,Z5216,Z1345,Z1345⟩,⟨Z2223,Z6198,Z2223,Z2223⟩,⟨Z3206,(R (R Z7400 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z547,(R Z4591 u103 103),Z547,Z547⟩,⟨(R u93 Z1498 93),(R Z5371 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6434,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R Z7813 u104 104),(R u1 Z44 1)⟩,⟨(R Z958 u27 27),Z4817,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u100 Z1859 100),Z5602,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2682 49),Z6803,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4100,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1195 u88 88),(R Z4971 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2971,(R (R Z7192 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z420 1),Z4348,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1391 91),Z5242,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2249,(R Z6262 u104 104),Z2249,Z2249⟩,⟨Z3318,(R (R Z7420 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z575,(R Z4627 u103 103),Z575,Z575⟩,⟨(R u93 Z1531 93),Z5420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,(R Z6540 u104 104),Z2473,Z2473⟩,⟨Z3619,Z7546,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z4853,Z999,Z999⟩,⟨Z1931,Z5641,Z1931,Z1931⟩,⟨Z2770,(R (R Z6862 u64 64) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z296,Z4211,Z296,Z296⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5007,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2161 u46 46),Z6066,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7265 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4404,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1424,(R Z5290 u103 103),Z1424,Z1424⟩,⟨(R u100 Z2286 100),(R (R Z6328 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3352,(R (R Z7449 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),Z4687,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z6612 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3677,(R Z7631 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u104 104),Z5745,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2807 63),Z6986,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z329,(R Z4258 u84 84),Z329,Z329⟩,⟨Z1310,(R Z5193 u84 84),Z1310,Z1310⟩,⟨Z2191,Z6118,Z2191,Z2191⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7304 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4464,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1473 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4768 u84 84),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3729,Z7723,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38259 ok38259)
