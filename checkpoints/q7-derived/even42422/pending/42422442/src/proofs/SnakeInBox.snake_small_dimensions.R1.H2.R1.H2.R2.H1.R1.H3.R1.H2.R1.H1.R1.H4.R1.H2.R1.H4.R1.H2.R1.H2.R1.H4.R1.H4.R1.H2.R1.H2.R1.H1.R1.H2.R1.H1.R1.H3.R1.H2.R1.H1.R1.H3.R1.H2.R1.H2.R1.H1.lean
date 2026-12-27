import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 972855590743736334) (lf 57349)) (node (lf 127004935774343) (lf 7526983229984559317008) (lf 1062977069367787624) (lf 127004935774343)) (node (lf 43435608825863) (lf 9298113870836938735660) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 14496784472) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083120300036) (lf 711647910458277904) (lf 130853024677926) (lf 9740205152083120300036)) (node (lf 130304812884133) (lf 1008885487811231760) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339913230) (lf 954862082686779444) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 130852286480452) (lf 7449731119) (lf 7449731119))) (node (node (lf 711647915559436422) (lf 864783498371137576) (lf 1098968476817063972) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 864777994706092062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 123151745400904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338057388088) (lf 8559919828922833928200) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14563860617) (lf 117658683621430) (lf 1153049060304551992) (lf 14563860617)) (node (lf 1400987) (lf 9298023796645367906344) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 1098963530625744908) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 1044949471886901256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 134150351650836) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 9297915697060171284496) (lf 1153049062452035672) (lf 57727112241161)) (node (lf 57730333745221) (lf 963865983540707374) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 89619861930000) (lf 14496235588) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 6346436652957855711262) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309215443) (lf 918839882200645686) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358941237388) (lf 107213927022636) (lf 8560118003799113007142) (lf 114358941237388)) (node (lf 9002839869819446395028) (lf 954849988058923038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 9298167937122211463254) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 90169080578056) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 156136825323532) (lf 954868679756480547) (lf 130855843250244) (lf 156136825323532)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179345) (lf 1130522263255973902) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326245) (lf 8781713103371979554824) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 108861718052886) (lf 11074117765)) (node (lf 128104447402121) (lf 783705505234534416) (lf 1153055660595642472) (lf 128104447402121)) (node (lf 42336231399437) (lf 918829986730311726) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1062940781927301158) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 756694358199435294) (lf 15570960488) (lf 95117487743109)) (node (lf 385065) (lf 7527046288075924013086) (lf 385065) (lf 385065)) (node (lf 134704470319253) (lf 117653516173366) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 135253890130038) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425491) (lf 918829992434565166) (lf 8781623047872106397734) (lf 5704425491)) (node (lf 31339772813353) (lf 7822194198753371848744) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 114359612276744) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 8707601867903835865096) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 138546787188803) (lf 140753326932036) (lf 352291)) (node (lf 12953575599) (lf 864785690750533676) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 135249326424076) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 91270471270436) (lf 11208302727)) (node (lf 15772000427) (lf 918813493921497104) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472298815690) (lf 98960878780468) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127590605) (lf 1130533261190987832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750411) (lf 954852741804097566) (lf 134156257230956) (lf 25840603750411)) (node (lf 3691421747) (lf 810734797969588254) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 7822338327135587500096) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577872102) (lf 140754334580840) (lf 16577872102) (lf 16577872102))) (node (node (lf 47832446984211) (lf 954862087988478004) (lf 936857586492817464) (lf 47832446984211)) (node (lf 499763) (lf 7822230227550390878248) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 698139315498287116) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 891787497708224520) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 963886881576763476) (lf 8707908146763358076998) (lf 99517413499013)) (node (lf 581699) (lf 94563235069996) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1071941933532561430) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 13959806990) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 140751448162318) (lf 1204357)) (node (lf 1035920284480454790) (lf 8264852992934283558928) (lf 1099008065410072684) (lf 1035920284480454790)) (node (lf 127008023044231) (lf 7084360467899201519662) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 15838961772) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907717) (lf 774708755769425936) (lf 12348588088) (lf 9731907717)) (node (lf 1062944631225090188) (lf 7896125277042280857616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027423888) (lf 7896125296833490157620) (lf 14027423888) (lf 14027423888)) (node (lf 16040935598) (lf 135250333057092) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206178758790) (lf 1008898686447255592) (lf 8781541981979301953572) (lf 783713206178758790)) (node (lf 101716973740197) (lf 7896071241543333707806) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1135023662652096584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 6124958618387998687240) (lf 2056427) (lf 2056427))) (node (node (lf 14564139157) (lf 123156241842230) (lf 9076897063737167347768) (lf 14564139157)) (node (lf 1548349) (lf 1008898681950765096) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 698140415144149006) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 1107999866670202888) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 828743699860488212) (lf 2483101701)) (node (lf 31338833158153) (lf 7084324422609508073488) (lf 9003083083436616695896) (lf 31338833158153)) (node (lf 12101532535098123534404) (lf 7527136368864564609070) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 860201) (lf 1071946881670430756) (lf 860201) (lf 860201))) (node (node (lf 1155085) (lf 79170072240144) (lf 16375513156) (lf 1155085)) (node (lf 855780147877691534) (lf 7084306415907579953182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369477) (lf 1008911876090232886) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1107994370387132486) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 94563235029036) (lf 1062940778772856870) (lf 1543675923)) (node (lf 31339772796951) (lf 7896161313535881281566) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687700) (lf 698139315229851656) (lf 123159866687700) (lf 123159866687700)) (node (lf 210014640521278) (lf 108860778528776) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1044953867785797700) (lf 1302559)) (node (lf 16980091053) (lf 7895990184446622285868) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474265) (lf 1130534357884059662) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260711) (lf 9076870015751124008968) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 135249997512726) (lf 1006706695)) (node (lf 128105521160329) (lf 9297942718657935556624) (lf 9076897093423981297774) (lf 128105521160329)) (node (lf 59928551661581) (lf 9298077843139431333934) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1107976778201088038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774698310208405636) (lf 878297595452440606) (lf 2097360) (lf 774698310208405636)) (node (lf 4362444841) (lf 8264916051025648255006) (lf 4362444841) (lf 4362444841)) (node (lf 990910679573217428) (lf 1008922871206674486) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1135041812513849524) (lf 1044953871208480856) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10182981059645083369476) (lf 107214061289518) (lf 1153051258119880742) (lf 10182981059645083369476)) (node (lf 3825655849) (lf 6641611585233067819048) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 7305658325498614562824) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 954875282128011340) (lf 972891882009591878) (lf 1400995)) (node (lf 1581121) (lf 954857684640120876) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 747682760361295894) (lf 1876131) (lf 1876131)) (node (lf 3522869) (lf 8560181039900245147660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 118758262374436) (lf 13355835527)) (node (lf 1417261) (lf 1008885487811084304) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 963869282075590708) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 1130538758749208632) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43432789794823) (lf 1008913529518686238) (lf 17181818990) (lf 43432789794823)) (node (lf 16308936883) (lf 810734799580200990) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 954868679756595264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913385) (lf 1099009161364930670) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 972891881070067768) (lf 10671546515)) (node (lf 1564861) (lf 92363809013800) (lf 1564861) (lf 1564861)) (node (lf 1024093) (lf 747682759690207244) (lf 1024093) (lf 1024093)) (node (lf 3195149) (lf 1062924286098440200) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 1008923970718318659) (lf 8781713137456840015942) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1135001672419442732) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 130851414065166) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 9003083042754686468110) (lf 1204359)) (node (lf 31338833174565) (lf 756683905859649552) (lf 140753461969006) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 7822230230848925761582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 16846323828) (lf 16577798375) (lf 16577798375))) (node (node (lf 756683911430455428) (lf 810737552788455440) (lf 127555697705016) (lf 756683911430455428)) (node (lf 1433647) (lf 963849490866487312) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1008905279020580916) (lf 5839167571) (lf 5839167571)) (node (lf 909421) (lf 114362498113606) (lf 909421) (lf 909421))) (node (node (lf 1140973577) (lf 783720904101576748) (lf 8781695104366632828964) (lf 1140973577)) (node (lf 103916265447573) (lf 86866653675550) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 1008918473160114252) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711436585126035516) (lf 6124985639985762959368) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118759605059732) (lf 138551552344118) (lf 1062958370958917700) (lf 118759605059732)) (node (lf 8389140541) (lf 1008898681950814248) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 747682759824424974) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 8781623031379431981064) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 114359141957652) (lf 4630618117)) (node (lf 7046897705) (lf 7822194185559232315408) (lf 1153055659521900632) (lf 7046897705)) (node (lf 5302231115) (lf 8265006131814288850990) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542568) (lf 137999849914406) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5167521805) (lf 963849490866135056) (lf 118760544075846) (lf 5167521805)) (node (lf 1071961176664227982) (lf 7822176178857304195102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 116553870278710) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 138003206504536) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 8560181054193896308774) (lf 12013707411)) (node (lf 30239992635415) (lf 9298167906335885885470) (lf 30239992635415) (lf 30239992635415)) (node (lf 778315) (lf 738675560167014408) (lf 778315) (lf 778315)) (node (lf 17249042656) (lf 129751499767816) (lf 17249042656) (lf 17249042656))) (node (node (lf 10551960982613777367054) (lf 1135012670153392192) (lf 1108004263508508740) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 137998641954836) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244331) (lf 7969633027961332547596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543626759) (lf 3391859) (lf 114359276175382) (lf 1543626759)) (node (lf 1044936279962468488) (lf 7527082309176361648144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285601153036) (lf 1135002771931119662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315693645) (lf 101165472186424) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 864780749256523806) (lf 134154915053656) (lf 918828891447050372)) (node (lf 532525) (lf 7084333437505344225310) (lf 532525) (lf 532525)) (node (lf 1098999269854716052) (lf 1135030259721961526) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2023543) (lf 1130538760896692312) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 1008913530592428078) (lf 1153056755678101542) (lf 12147925125)) (node (lf 4362543145) (lf 783718699374067752) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 8707610875103090622472) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608610) (lf 1135019264605519939) (lf 1098992671576195142) (lf 88255274414894044227608610)) (node (lf 106115624304824) (lf 864785691287486508) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 137998776172566) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 1107999866938638348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 135250937036836) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 864770298527350800) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 7527136372163099492404) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298226494919463764140) (lf 13959913540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365067) (lf 878296496611885096) (lf 6789149506826970382372) (lf 87420906365067)) (node (lf 64325255864371) (lf 9297969747952281223198) (lf 64325255864371) (lf 64325255864371)) (node (lf 122610110881991) (lf 7896161332227578953792) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986815033) (lf 140753461534830) (lf 7986815033) (lf 7986815033))) (node (node (lf 14429642887) (lf 105557613084726) (lf 140751448506424) (lf 14429642887)) (node (lf 2056381) (lf 1008898681950617640) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 1130512367516958732) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 936857583271591944) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 1135030264486920288) (lf 9076870049835984470086) (lf 30239724216359)) (node (lf 55531042086981) (lf 8265060173910305767468) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 12349300792) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 7969732108252646506510) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 8707538824106122330132) (lf 1335435)) (node (lf 2751782921) (lf 756683907470262288) (lf 8707908156658962727000) (lf 2751782921)) (node (lf 40136939708425) (lf 95662343897134) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 2097403) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 864770297587589136) (lf 135252279214136) (lf 2885804043)) (node (lf 7449468943) (lf 9298113855443775946768) (lf 7449468943) (lf 7449468943)) (node (lf 102158438002440724053245970) (lf 9298113875234985246772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 1044943975603830854) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059465) (lf 94561624227875) (lf 1153051257985663012) (lf 114908697059465)) (node (lf 134702322458773) (lf 918821190637289502) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 963886874261880910) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 8781316786604770230280) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302683) (lf 105558351282211) (lf 140750776483908) (lf 1302683)) (node (lf 499757) (lf 9298122875837170237480) (lf 499757) (lf 499757)) (node (lf 1585320401457348696) (lf 891797947900542990) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195173) (lf 8781695088973470040072) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 1044949472692207636) (lf 9463472261)) (node (lf 92919941079177) (lf 6641611572038928285712) (lf 9003083092232709718120) (lf 92919941079177)) (node (lf 13758980235) (lf 954858784151896110) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 138002669289510) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 1008913528579162128) (lf 134153707094086) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 6641602572536254922782) (lf 3154485265) (lf 3154485265)) (node (lf 102762974726248130400632852) (lf 954875276826345526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 138004548681836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161436819) (lf 95668450803758) (lf 1044949473900167206) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 7084324435803647606824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 85221278515208) (lf 1810643) (lf 1810643)) (node (lf 17248813248) (lf 17180983304) (lf 17248813248) (lf 17248813248))) (node (node (lf 999903581552459918) (lf 116561319460936) (lf 1108013059601662020) (lf 999903581552459918)) (node (lf 516151) (lf 7822230229749414133804) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1130522263658627092) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 118756651761676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 140751448227862) (lf 4764917767)) (node (lf 3020251147) (lf 8264952072126085890064) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871693) (lf 8265105211006091182126) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 138002669436984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204103) (lf 918821190502998046) (lf 130857453863016) (lf 17043571204103)) (node (lf 335889) (lf 7822203200455068467230) (lf 335889) (lf 335889)) (node (lf 48934106488855) (lf 963875879145504832) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087049461892) (lf 107214463746100) (lf 1044936275599589432) (lf 954862087049461892)) (node (lf 12416622761) (lf 9297942731852075089960) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 1130538755527983112) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 7305739390291907379208) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 117653516173379) (lf 8781623065464292442182) (lf 99517413531813)) (node (lf 140750441922744) (lf 7896071249239915102252) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 138002669158422) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 91268994875406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 13960003622) (lf 9740205138888510980100)) (node (lf 7315234829) (lf 9298023783451228373008) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879339946054) (lf 8265006135112823734324) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 909391) (lf 127553751547972) (lf 909391) (lf 909391))) (node (node (lf 96217938927759) (lf 810740302842593320) (lf 1153012775078117412) (lf 96217938927759)) (node (lf 64325255864341) (lf 86866653528094) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 9298122889031309770816) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852466233) (lf 140753998405750) (lf 7852466233) (lf 7852466233))) (node (node (lf 10134659209) (lf 112161125400630) (lf 9076770962947600744504) (lf 10134659209)) (node (lf 2056383) (lf 864783492666884136) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1044920335097200652) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 8781541966586139164680) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120682653817520134) (lf 6641539514444890226704) (lf 1062968273274765400) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1008900880974069804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 13288824902) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 8781478919489890746382) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 972891878251495438) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 711647911196475408) (lf 1071984268622545000) (lf 783718705347707014)) (node (lf 98531217785703672605851654) (lf 8265105209906579554348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 16846094424) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731907719) (lf 878288798419763216) (lf 134151559610406) (lf 9731907719)) (node (lf 130303739076749) (lf 1134986279256653840) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 1008905279020531764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040935654) (lf 138004682096708) (lf 16040935654) (lf 16040935654))) (node (node (lf 783705509597364358) (lf 92369916067880) (lf 140748494766116) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 7527136360068471586846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 138546787237960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693417238545760312) (lf 5460875831733246869512) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14564139159) (lf 117653516083254) (lf 1153051259327840312) (lf 14564139159)) (node (lf 2056363) (lf 92364211814440) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 1130537656284774412) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 1062963870396416008) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3359067) (lf 135249863294996) (lf 1089541)) (node (lf 3825541157) (lf 6420241635954756255760) (lf 8781713147352444665944) (lf 3825541157)) (node (lf 48933166948361) (lf 1008901980485500974) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 107212047974416) (lf 15570108484) (lf 11476787339)) (node (lf 96218744414351) (lf 6420223629252828135454) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 105558351282230) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358941237384) (lf 918828892922937388) (lf 9076626837863919976486) (lf 114358941237384)) (node (lf 9002857884217955877012) (lf 963857187447881758) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 698134917183275016) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 91268592222216) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651220) (lf 954870336271843392) (lf 134154378182724) (lf 156136825651220)) (node (lf 16980123837) (lf 783720897994670124) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490649) (lf 1044920335231418382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 9003074032256896827400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 13959872534) (lf 11074183301)) (node (lf 101716168319113) (lf 7822203192758487072784) (lf 1153056760107286632) (lf 101716168319113)) (node (lf 59928551710733) (lf 7822338317239982850094) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1071947981182058534) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 774708756708950046) (lf 15839395948) (lf 112709673787525)) (node (lf 4362461201) (lf 774706002561171486) (lf 4362461201) (lf 4362461201)) (node (lf 134705007239381) (lf 123151745400886) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664330421) (lf 138005219770486) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556941829) (lf 918841538044854318) (lf 9003056034351061729318) (lf 3556941829)) (node (lf 3825655861) (lf 7895981175048344272936) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 138002669043720) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 8781388844198808289288) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 138551552344136) (lf 1108016358136594500) (lf 417827)) (node (lf 12953575583) (lf 94562832269356) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 140754333892628) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 114358605086732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 101166076067876) (lf 13355786375)) (node (lf 11745452171) (lf 79170072133648) (lf 11745452171) (lf 11745452171)) (node (lf 990906280989769868) (lf 918833285130797108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104127590573) (lf 1071957876786708536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794827) (lf 954870333990141982) (lf 135255768875116) (lf 43432789794827)) (node (lf 3557187603) (lf 7084360459103108497438) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 7896125303430559924288) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577872086) (lf 1071986464089030764) (lf 16577872086) (lf 16577872086))) (node (node (lf 30238650327047) (lf 963877534721294388) (lf 7969885253729721565240) (lf 30238650327047)) (node (lf 516147) (lf 8264952085320225423400) (lf 516147) (lf 516147)) (node (lf 761941) (lf 698140415009931276) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 114358336651272) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1008922877850550356) (lf 8781695123058330501190) (lf 125906229502117)) (node (lf 614467) (lf 954857684640268332) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130534358420930582) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 118756785979406) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 8781623034677966864398) (lf 1335429)) (node (lf 1035923583015338118) (lf 9297870661063897497616) (lf 140753327751276) (lf 1035923583015338118)) (node (lf 126458200121538) (lf 810743595270570030) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798631) (lf 15973179502) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454789) (lf 878296495001272336) (lf 108863999754296) (lf 92918464454789)) (node (lf 1062952877763674252) (lf 8265060158517142978576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159329734800) (lf 8265060178308352278580) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040902830) (lf 138005219033156) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 9002902910864219226148) (lf 1187857)) (node (lf 101716973740181) (lf 8265006123018195828766) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1008923970718318664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8707502788712033533960) (lf 2072701) (lf 2072701))) (node (node (lf 14564139145) (lf 123151745310774) (lf 114362497417284) (lf 14564139145)) (node (lf 4362575925) (lf 1134999473396187176) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 10403037198) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 140751448113160) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7305739396888977145876) (lf 4630585349)) (node (lf 57728185999397) (lf 774698305577123856) (lf 9076870059731589120088) (lf 57728185999397)) (node (lf 12101532535098123534344) (lf 864786791201767470) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047028777) (lf 1098968479434702884) (lf 7047028777) (lf 7047028777))) (node (node (lf 3020005387) (lf 107212048023568) (lf 16509747268) (lf 3020005387)) (node (lf 1071961176664260774) (lf 756691603649003550) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1135012667535654966) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1130538759688732742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422740499) (lf 107213927071788) (lf 1071947978161815590) (lf 3422740499)) (node (lf 31339772698647) (lf 8265096195010743402526) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 1130485978969063432) (lf 778333) (lf 778333)) (node (lf 210014103650366) (lf 13959757832) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1288063580368977934) (lf 1008911880586788928) (lf 1062968266563715140) (lf 1288063580368977934)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 1098963530759962638) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 1153052355618258952) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 17181098006) (lf 1543577607)) (node (lf 828755251310133384) (lf 810727101388193808) (lf 1153056760509939822) (lf 828755251310133384)) (node (lf 12249124504285601153092) (lf 954858784151945262) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 810737553727979550) (lf 127557845188696) (lf 918813498284261508)) (node (lf 3020234769) (lf 9297933719155262193694) (lf 3020234769) (lf 3020234769)) (node (lf 9003002018649834406036) (lf 1135023662652096566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 1130531064315183192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12147925139) (lf 954858789453594670) (lf 9003083055948826001446) (lf 12147925139)) (node (lf 35737953542185) (lf 783718697763455016) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 936839991085285384) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 954875276826345539) (lf 1044949476047650886) (lf 1466531)) (node (lf 1441187619047702584) (lf 963864884029079596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130494776001740822) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 972891878117277708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 127554355527716) (lf 11208417415)) (node (lf 3020251173) (lf 1134986279256506384) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472298815628) (lf 1008905279020384308) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930598572) (lf 140754334187576) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43433863667727) (lf 1134993975838007326) (lf 135256305746036) (lf 43433863667727)) (node (lf 16308920467) (lf 7822230222052832739358) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 963875879145553984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913369) (lf 1130537662861443182) (lf 7986913369) (lf 7986913369))) (node (node (lf 14429642899) (lf 1135006073083625524) (lf 1044949475108126776) (lf 14429642899)) (node (lf 1548467) (lf 92364211666984) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 85221546950668) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 1071931485487398920) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 1008923977362178134) (lf 9003074066341757288518) (lf 8412526037914533249156)) (node (lf 1728707) (lf 918828887218683948) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 11007123492) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 134149948997646) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 9076870019049658892302) (lf 1335431)) (node (lf 22542605918217) (lf 7084306408210998558736) (lf 1108019662711341172) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 7896017207143898185774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 16510050422) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 79168461365264) (lf 129754720993336) (lf 1138699)) (node (lf 3154468903) (lf 1008885487811280912) (lf 3154468903) (lf 3154468903)) (node (lf 7718215763) (lf 1135006070466002996) (lf 7718215763) (lf 7718215763)) (node (lf 909417) (lf 138002669551686) (lf 909417) (lf 909417))) (node (node (lf 1140957193) (lf 878297596391964716) (lf 9003056033251550101540) (lf 1140957193)) (node (lf 101716973625493) (lf 954849988058873886) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 1135019264605536332) (lf 5973401685) (lf 5973401685)) (node (lf 14020088509751603462204) (lf 7305577260705321746440) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 972878684649324680) (lf 105564055601216) (lf 1071965570347876420) (lf 972878684649324680)) (node (lf 4094074925) (lf 7896161319033439420456) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340830) (lf 828747553117241358) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490079) (lf 9002983960264349253640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 936857584076898324) (lf 2483200005)) (node (lf 7046766601) (lf 7895981161854204739600) (lf 1153056759033544792) (lf 7046766601)) (node (lf 7181279307) (lf 9298023799943902789678) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542568) (lf 891803996086911014) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3020005381) (lf 963877532305375248) (lf 127556637229126) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 7895963155152276619294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 117653516124214) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 127557308735592) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1135001675037114412) (lf 8707755006783841157158) (lf 14161191059)) (node (lf 65424633258007) (lf 6420241649148895789096) (lf 65424633258007) (lf 65424633258007)) (node (lf 680011) (lf 747682759421771784) (lf 680011) (lf 680011)) (node (lf 17249042624) (lf 130851011411976) (lf 17249042624) (lf 17249042624))) (node (node (lf 855771350710796430) (lf 112155286896707) (lf 140751984590916) (lf 855771350710796430)) (node (lf 532543) (lf 810742495758942252) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 891797948303196180) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309867) (lf 90169349013516) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 8560181045397803286550) (lf 2617368583)) (node (lf 1044936279962452104) (lf 810727102998806544) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285601103884) (lf 7896161322331974303790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389501005) (lf 138001057873976) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401540) (lf 878307491057238046) (lf 135254426697816) (lf 918828891648401540)) (node (lf 368657) (lf 783713201413275678) (lf 368657) (lf 368657)) (node (lf 1761367) (lf 918839882200711232) (lf 1761367) (lf 1761367)) (node (lf 974963) (lf 1062977065811017832) (lf 974963) (lf 974963))) (node (node (lf 14295408773) (lf 1135002774548742190) (lf 891813885987291192) (lf 14295408773)) (node (lf 11511056563710617616424) (lf 7822203205952626606120) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956932425629850) (lf 1098963530357309448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 8781397851398063046664) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 1135019269370642508) (lf 1107999870830952518) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 7527136367765052981292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 891797948437413910) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 140751448145932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3408255) (lf 17181212708) (lf 1122313)) (node (lf 4094009381) (lf 7822284257551779889168) (lf 4094009381) (lf 4094009381)) (node (lf 61029271330887) (lf 864790089736650804) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135037413527748780) (lf 16846028868) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96216999387275) (lf 783718697226534947) (lf 8560036937906308562980) (lf 96216999387275)) (node (lf 64324987412501) (lf 864777994169139230) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653084887) (lf 8265096213702441074752) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986683961) (lf 140754334629998) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532435) (lf 4832280611) (lf 8560262128882793775160) (lf 118208171532435)) (node (lf 1564851) (lf 1134999473396039720) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 114359612309516) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 7969885227341442498568) (lf 3293455) (lf 3293455))) (node (node (lf 88858040197222780681601030) (lf 6198817656675055681552) (lf 1153052359779008582) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 9298077842039919706156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 16845832248) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 8781388847497343172622) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 9932668948) (lf 1597579)) (node (lf 7046766631) (lf 7822176171160722800656) (lf 8781695132953935151192) (lf 7046766631)) (node (lf 57730333745223) (lf 918829986595913774) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 747687708499165220) (lf 16040911015) (lf 16040911015))) (node (node (lf 9814001136676590682123) (lf 864780748316999696) (lf 17181376568) (lf 9814001136676590682123)) (node (lf 25841409253391) (lf 8265105194513416765456) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 7986896979) (lf 1130531063107223622) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697043081) (lf 94568939175980) (lf 1153052357497307172) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 7822338308443889827870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 1135023662652096590) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 6124994647185017716744) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 105564055650368) (lf 118761215164484) (lf 1269907)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 1130512367651176462) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227941) (lf 9003056017858387312648) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1062963871201722388) (lf 10000343173)) (node (lf 128104447402149) (lf 783705503623921680) (lf 9076870068527682142312) (lf 128104447402149)) (node (lf 15772246155) (lf 963865983540854830) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 1130522264866586662) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 1134996725959720976) (lf 135253218738246) (lf 95117487743115)) (node (lf 385069) (lf 774706000950558750) (lf 385069) (lf 385069)) (node (lf 102762974708232082422267924) (lf 963882476215304246) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576213) (lf 130855843618926) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 1062963872409681958) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 774711499716657192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 137997836648456) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 6125057697579801018376) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8191210140077751713934) (lf 117653516124227) (lf 140753058463812) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 1044920335634071572) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 127552744914956) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 8560262110191096102934) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 9297969740255699828752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960662733) (lf 9298122879135705120814) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 1130522266074546232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 918841536971112478) (lf 134155988795496) (lf 25840603766799)) (node (lf 532497) (lf 7895990176750040891422) (lf 532497) (lf 532497)) (node (lf 65426915254295) (lf 1008911876090298432) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896983) (lf 1130537662458789992) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 864790088797028387) (lf 1062950674377506872) (lf 1237015)) (node (lf 12953526441) (lf 810740295527727144) (lf 12953526441) (lf 12953526441)) (node (lf 8389402717) (lf 140747891343368) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 936849886690082824) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 123151745400899) (lf 9002983994349209714758) (lf 95119098552453)) (node (lf 140750441906360) (lf 8265006130714777223212) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 972862741730230294) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 101164599672846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 118758396592166) (lf 79791760605864921497911300)) (node (lf 90673421238057828838834188) (lf 79170072281104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322848423038629232654) (lf 9298023803242437673012) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 909359) (lf 138004279394372) (lf 909359) (lf 909359))) (node (node (lf 96217938911371) (lf 92362600939555) (lf 8560118002699601379364) (lf 96217938911371)) (node (lf 64325524299813) (lf 954849988058726430) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211661586583) (lf 9298167925027583557696) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047159865) (lf 140754334695542) (lf 7047159865) (lf 7047159865))) (node (node (lf 12416376981) (lf 13086867510) (lf 8781695115361749106744) (lf 12416376981)) (node (lf 1466539) (lf 7822284270745919422504) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1130531059214909452) (lf 6510338127) (lf 6510338127)) (node (lf 3211543) (lf 9002902895471056437256) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120685952352403462) (lf 711647909585862672) (lf 1071975472529522776) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1135001672419491884) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 16845946950) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 9002839848374808018958) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 1062963870799069198) (lf 1106053)) (node (lf 1035923583082487970) (lf 7822131135164449013776) (lf 1108013065641574504) (lf 1035923583082487970)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 15570526312) (lf 7449927751) (lf 7449927751))) (node (node (lf 92918464454791) (lf 756694357259911184) (lf 135251071254566) (lf 92918464454791)) (node (lf 846771849111306380) (lf 918813494055895056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556881) (lf 1135006070465953844) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407344877742) (lf 134150821412932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908618) (lf 107213658587176) (lf 7969885242734605287460) (lf 783713206245908618)) (node (lf 93091568025196665124454420) (lf 864777995108745246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 963886874261880904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 78074452492296) (lf 2072827) (lf 2072827))) (node (node (lf 12416360585) (lf 117660831105078) (lf 9076870042139403075640) (lf 12416360585)) (node (lf 2056347) (lf 954855485617012776) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 1107970729880502284) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1071971069651173384) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3391835) (lf 17181081620) (lf 872488965)) (node (lf 2751766537) (lf 6641602564839673528336) (lf 9003074076237361938520) (lf 2751766537)) (node (lf 57729259970569) (lf 1135002771930923054) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1044925283906158628) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 918813493921341456) (lf 15838576708) (lf 13624270987)) (node (lf 105015105872015) (lf 6641584558137745408030) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929188018558074372242) (lf 954868679756480566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1098987171132375110) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941221000) (lf 918841537910636588) (lf 1153022670817132582) (lf 114358941221000)) (node (lf 9002857885867424645268) (lf 1008893184392675358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 698136016694919176) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652382) (lf 101164197019656) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 156136825651212) (lf 963875879145439267) (lf 135253889826884) (lf 156136825651212)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1130531059349127182) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 1153051256106614792) (lf 3211559) (lf 3211559)))) (node (node (node (lf 738671712145571973) (lf 3391851) (lf 118757322850326) (lf 738671712145571973)) (node (lf 128105521160357) (lf 7895990169053459496976) (lf 1153052362329145452) (lf 128105521160357)) (node (lf 59929625468997) (lf 7896125293534955274286) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 1098969578946330662) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 878296495940796446) (lf 15973613678) (lf 112711552868493)) (node (lf 532527) (lf 7822194193255813709854) (lf 532527) (lf 532527)) (node (lf 134704738771093) (lf 138546787237942) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 17181573275) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704425477) (lf 95668451000366) (lf 9076843010646034153510) (lf 5704425477)) (node (lf 35737953558569) (lf 8264916056523206393896) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 1130522262853320712) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 9002749773083725561864) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 112161125417036) (lf 140753461166148) (lf 1351843)) (node (lf 12819226783) (lf 918828887084285996) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 16845553686) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 1044912086343778316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 108862657576996) (lf 10134610055)) (node (lf 15772016811) (lf 954842291477331984) (lf 15772016811) (lf 15772016811)) (node (lf 1062963875027697804) (lf 98961281433652) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307497500845) (lf 1130534360702631992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863536651) (lf 963857187447791646) (lf 17181802604) (lf 43433863536651)) (node (lf 92487031301390908245950482) (lf 810734799177547806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 8265060184905422045248) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 1130534364192292972) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447049751) (lf 1008905279020367907) (lf 8560181064089500958776) (lf 47832447049751)) (node (lf 417835) (lf 9297969753449839362088) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 10403020812) (lf 8389369933) (lf 8389369933)) (node (lf 3457291) (lf 972852292208853000) (lf 3457291) (lf 3457291))) (node (node (lf 6641602578041397330052) (lf 1135023665269669972) (lf 9076843028238220197958) (lf 6641602578041397330052)) (node (lf 680003) (lf 963864884029227052) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1130537656955863062) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 127552879132686) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 9002983963562884136974) (lf 1597573)) (node (lf 1384489) (lf 6346436645261274316816) (lf 1099009164921700462) (lf 1384489)) (node (lf 117661100425350) (lf 7527082325669036064814) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 16846274670) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 783715955024183312) (lf 13960151096) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034097808) (lf 9298077846437966217268) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 17181139012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 1134999476013858856) (lf 8707836070477622345764) (lf 9346855575561)) (node (lf 134702591025331) (lf 9298023791147809767454) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 1135030259721961544) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037532) (lf 9002650693891923230728) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101165137297544) (lf 123158389325878) (lf 972886377069330500) (lf 101165137297544)) (node (lf 4362575917) (lf 8265060171711282511912) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 16845488142) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 8560262102494514708488) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7969822183543728963604) (lf 1409392645)) (node (lf 57727112224777) (lf 7527046280379342618640) (lf 1153052360986968152) (lf 57727112224777)) (node (lf 12101532535098123517960) (lf 7822284274044454305838) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638249700) (lf 1130504672680280102) (lf 15638249700) (lf 15638249700))) (node (node (lf 5167489035) (lf 954852740864573456) (lf 2097220) (lf 5167489035)) (node (lf 1071952929991475342) (lf 7527028273677414498334) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 112155286896694) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 140750777180230) (lf 2007157) (lf 2007157))) (node (node (lf 10109185075051545919507) (lf 954857689941966892) (lf 936857585284857894) (lf 10109185075051545919507)) (node (lf 65424767508519) (lf 9298113863140357341214) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 10402988040) (lf 761939) (lf 761939)) (node (lf 1720439936224313406) (lf 118756383326216) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1288081174635470870) (lf 1008911876090257472) (lf 1071975465952673860) (lf 1288081174635470870)) (node (lf 4362592311) (lf 9297942734051098345516) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 1107970730014720014) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326247) (lf 1153056753664835592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 7305658333195195957270) (lf 2617319431)) (node (lf 1044936279962468516) (lf 7084360451406527102992) (lf 1153056760912593012) (lf 1044936279962468516)) (node (lf 12249052438445024641036) (lf 963865983540903982) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389501035) (lf 140748629696550) (lf 8389501035) (lf 8389501035))) (node (node (lf 7527046280383705464964) (lf 89620801306654) (lf 129756868477016) (lf 7527046280383705464964)) (node (lf 368681) (lf 6641611579735509680158) (lf 368681) (lf 368681)) (node (lf 1098997070630109332) (lf 1008923970718318646) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9298262528114529304756) (lf 1130534362850115672) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295408787) (lf 1008901980485435427) (lf 9076870032243798425638) (lf 14295408787)) (node (lf 4362543157) (lf 7084333443002902364200) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 1008918477656555596) (lf 1062963874557165638) (lf 1351717)) (node (lf 141300197744825) (lf 1008900880973873196) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1130504671606538262) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 1044949472155336716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 129753378816036) (lf 13355901063)) (node (lf 3020251149) (lf 864770298124697616) (lf 3020251149) (lf 3020251149)) (node (lf 61028197556295) (lf 1135006070465806388) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 108862053597252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81604190059559036492267526) (lf 1135014319085289502) (lf 17181868148) (lf 81604190059559036492267526)) (node (lf 1089970077883973778) (lf 7896017198347805163550) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311441748167) (lf 1008911876090347584) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 1108016360619688046) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671546503) (lf 105557411676195) (lf 1062963873617641528) (lf 10671546503)) (node (lf 1548459) (lf 954855485616865320) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 137998105083916) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 1098953083654275080) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 1135024762163740739) (lf 1153051260267364422) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 11141341222) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 135249460641806) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 9076897040647423164430) (lf 1597575)) (node (lf 57727112241189) (lf 756683907067609104) (lf 140753864622196) (lf 57727112241189)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 16846340214) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 89619861782544) (lf 130854232637496) (lf 1006739467)) (node (lf 3154436111) (lf 1134986279256702992) (lf 3154436111) (lf 3154436111)) (node (lf 5704933395) (lf 7896161325630509187124) (lf 5704933395) (lf 5704933395)) (node (lf 893033) (lf 972886381565771846) (lf 893033) (lf 893033))) (node (node (lf 79724190736521) (lf 810742494416699427) (lf 9076843009546522525732) (lf 79724190736521)) (node (lf 134702591025317) (lf 1008893184392626206) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 936830095480487944) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118759605059720) (lf 107215269199936) (lf 1098987168514752580) (lf 118759605059720)) (node (lf 499765) (lf 9298113868637915480104) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 85221681168398) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 1153040260990173192) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 9003074085033454960744) (lf 57728185999369)) (node (lf 5302214667) (lf 918829986596061230) (lf 5302214667) (lf 5302214667)) (node (lf 15638249640) (lf 1130512369261789222) (lf 15638249640) (lf 15638249640))) (node (node (lf 5167489029) (lf 1008885487810928656) (lf 129755660517446) (lf 5167489029)) (node (lf 3154485289) (lf 8264898036627138740254) (lf 3154485289) (lf 3154485289)) (node (lf 64327135043605) (lf 123151745351734) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 138004280246376) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1135014320024813612) (lf 8781541983078813581350) (lf 12013723795)) (node (lf 34638307581975) (lf 6641602578033813061672) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154291384394) (lf 1130494775062216712) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304157438144) (lf 134149546344456) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999886538786652302) (lf 112163272884296) (lf 1062977062656868420) (lf 999886538786652302)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909264) (lf 1130512368053829652) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457325) (lf 108861046964236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3375481) (lf 1062963871335940118) (lf 4764852231)) (node (lf 1400875) (lf 7822230214356251344912) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8265096203806836424750) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389500973) (lf 1130512370469748792) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 107212987498526) (lf 17181638744) (lf 1171471)) (node (lf 4362412049) (lf 7527055295275178770462) (lf 4362412049) (lf 4362412049)) (node (lf 48934106587207) (lf 105558351347776) (lf 48934106587207) (lf 48934106587207)) (node (lf 974935) (lf 1130533264412213352) (lf 974935) (lf 974935))) (node (node (lf 14295670933) (lf 1135014320159031342) (lf 114361557876792) (lf 14295670933)) (node (lf 106115288703145) (lf 7895990182247599030312) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 1130537656016338952) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 9002758780282980319240) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 116553870327875) (lf 8560262136579375169606) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 864785691690139692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130512368188047382) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 81373390077966) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 101166210285606) (lf 40134926016521)) (node (lf 3020201997) (lf 7896071233846752313360) (lf 3020201997) (lf 3020201997)) (node (lf 52232104501263) (lf 7822284277342989189172) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 118757658394692) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 783718705078321192) (lf 9002758795676143108132) (lf 87420906365063)) (node (lf 31339638464533) (lf 86866250874910) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 9298113881832055013440) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597337) (lf 1130538762775740532) (lf 7852597337) (lf 7852597337))) (node (node (lf 118208171532423) (lf 4832387126) (lf 8707836081472738623544) (lf 118208171532423)) (node (lf 1564843) (lf 864783492264230952) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 972862741059141644) (lf 16980353229) (lf 16980353229)) (node (lf 3522835) (lf 8560181037701221892104) (lf 3522835) (lf 3522835))) (node (node (lf 88859811120685952419553314) (lf 6346391609265000529936) (lf 1153056757825585222) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 954857684640317484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1269828) (lf 15638241445) (lf 15638241445)) (node (lf 3211591) (lf 7969741115451901263886) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 108861583835156) (lf 1335443)) (node (lf 31338833174537) (lf 7895963147455695224848) (lf 9003056061838852423768) (lf 31338833174537)) (node (lf 48933166964745) (lf 95662746550318) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 828752501791981604) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 864770297789153296) (lf 13288128580) (lf 9597722763)) (node (lf 61026049810471) (lf 9298122862643030704144) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 13651122103080490516530) (lf 1062958374113345606) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 79724123619464) (lf 864785690750451747) (lf 1153055656032239652) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1135030259721961550) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131196) (lf 7305586267904576503816) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 105558351306816) (lf 127557308317764) (lf 1269899)) (node (lf 1024061) (lf 6641611587432091074604) (lf 1024061) (lf 1024061)) (node (lf 193520556818520) (lf 114359612325902) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260709) (lf 9076842994153359736840) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 140751448211476) (lf 11074084997)) (node (lf 101716168335497) (lf 7084333429808762830864) (lf 1153052362060709992) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 1008901980485648430) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960491) (lf 1044926383417786406) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787531) (lf 1134986279256612880) (lf 17181491270) (lf 112709673787531)) (node (lf 4362461225) (lf 7084324430306089467934) (lf 4362461225) (lf 4362461225)) (node (lf 102762974726248130400518164) (lf 1008918473160097846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 138004682899566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 878307492130979886) (lf 1071971071664439334) (lf 1220629)) (node (lf 1515577) (lf 7527046293573482151976) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 891797947497889800) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 7305649318299359805448) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 117660831105096) (lf 1071986461069115460) (lf 303139)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 843811) (lf 1130531059751780372) (lf 843811) (lf 843811)) (node (lf 3244337) (lf 129751768203276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 8707836062781040951318) (lf 9597689991)) (node (lf 11745468587) (lf 864770297587744784) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 9298167915131978907694) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 1044936279022436408) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789811215) (lf 86866653634590) (lf 135255500439656) (lf 43432789811215)) (node (lf 11215908652483279650832) (lf 8264925058224903012382) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 65426781003847) (lf 1135012667535720512) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 1108013062084804712) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650327059) (lf 864790095440904244) (lf 1071957873766465592) (lf 30238650327059)) (node (lf 105565532881064) (lf 7084360464600666636328) (lf 105565532881064) (lf 105565532881064)) (node (lf 794717) (lf 140754333794312) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 8560117987306438590472) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 123158389325902) (lf 9076770970644182138950) (lf 125905692598437)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1044920335768289302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 9530015758) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 13086818339) (lf 127554489745446) (lf 9740205152082650513412)) (node (lf 130303739125925) (lf 954842291477479440) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920480632667160590) (lf 918833285130944564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 129752774836292) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938911367) (lf 92369915920424) (lf 9076626836764408348708) (lf 96217938911367)) (node (lf 64324987297813) (lf 1008893184392478750) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 954875276826345544) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338862825528) (lf 76974940848136) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14563860629) (lf 116559171977270) (lf 9003056044246666379320) (lf 14563860629)) (node (lf 1466523) (lf 7896071247040891846696) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1062934733606715404) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 1153030365385375752) (lf 3277079) (lf 3277079))) (node (node (lf 96218610196615) (lf 7084261372214724771856) (lf 1098997070293794904) (lf 96218610196615)) (node (lf 47834058006599) (lf 7896161321232462676012) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1704091) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 9076626824669780443150) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1138821) (lf 3490125) (lf 1071971070053826574) (lf 1138821)) (node (lf 8486285992611741450374) (lf 7895918111459421437968) (lf 1071986467645800556) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9298167914032467279916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520455) (lf 878294295977984016) (lf 17181229094) (lf 11342520455)) (node (lf 1062952877763674276) (lf 7822338300747308433424) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15034097868) (lf 7822338320538517733428) (lf 15034097868) (lf 15034097868)) (node (lf 131407344877742) (lf 138005084799044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 918826693899681832) (lf 8707755005684329529380) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 7822284265248361283614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 1008922871206674504) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056435) (lf 6051171642093026263048) (lf 2056435) (lf 2056435))) (node (node (lf 14563844233) (lf 123151745204259) (lf 1153052358839484472) (lf 14563844233)) (node (lf 9224227824150015983770) (lf 963862685005971496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778319) (lf 1130538755796418572) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 1098992667415445512) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 8707601874500905631764) (lf 1409359877)) (node (lf 7046766629) (lf 774698304369164304) (lf 1153051261475323992) (lf 7046766629)) (node (lf 57730333745161) (lf 864786790799114286) (lf 57730333745161) (lf 57730333745161)) (node (lf 860233) (lf 1062939682415673380) (lf 860233) (lf 860233))) (node (node (lf 7453250302387237781643) (lf 918841536031588368) (lf 15972810820) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 756691602441043998) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 963875879145439286) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1130537660177088582) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 94568939372588) (lf 114360349917222) (lf 1204243)) (node (lf 31339772796967) (lf 1134993975838097438) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 1130481580922486792) (lf 15101272277) (lf 15101272277)) (node (lf 210014640652350) (lf 9127362568) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1279072875734794252) (lf 963875879145463872) (lf 17181573188) (lf 1279072875734794252)) (node (lf 16980091061) (lf 7822203208151649861676) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 1071941932995690510) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 9003083039456151584776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3285391) (lf 127553416003606) (lf 1105927)) (node (lf 128104447385737) (lf 8264925050528321617936) (lf 1153055660864077932) (lf 128104447385737)) (node (lf 51132458639373) (lf 8265060175009817395246) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 1130537658029604902) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 783715955963707422) (lf 16510484598) (lf 112711552835717)) (node (lf 385041) (lf 7895981169550786134046) (lf 385041) (lf 385041)) (node (lf 1098999269854716114) (lf 963886874261880886) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513980596) (lf 17181925584) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704687637) (lf 95662746656814) (lf 1153049059096592422) (lf 5704687637)) (node (lf 4362543159) (lf 9297933724652820332584) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 1153011673687425032) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 112155421147203) (lf 140753998102596) (lf 1368227)) (node (lf 105565935485086) (lf 94563234922540) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163)) (node (lf 3506485) (lf 936857583540027404) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 13959987236) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 963849490866290704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 954862082686631988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130537659237564472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603750407) (lf 1008893184392585246) (lf 135255903092846) (lf 25840603750407)) (node (lf 12148170899) (lf 7527082316872943042590) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 9298077853035035983936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577773782) (lf 1130537662727225452) (lf 16577773782) (lf 16577773782))) (node (node (lf 10256777044238822162438) (lf 1008905283517022260) (lf 8707755016679445807160) (lf 10256777044238822162438)) (node (lf 1414164371881738282) (lf 864783491727278120) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 761933) (lf 738675560435449868) (lf 761933) (lf 761933)) (node (lf 3178765) (lf 1044909887320522760) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 1135023662652096579) (lf 1153049061244076102) (lf 8412526040113757855906)) (node (lf 1630403) (lf 1008900880974020652) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1107970730551590934) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 129751902421006) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 9076770939857856561166) (lf 1138823)) (node (lf 2751782949) (lf 6420223621556246741008) (lf 1108016364176457838) (lf 2751782949)) (node (lf 126457193447558) (lf 810743595673223214) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 16375832692) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342585993) (lf 878297594512916496) (lf 118759604551736) (lf 11342585993)) (node (lf 1062952877763625100) (lf 954842291477528592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329734800) (lf 963869282075787316) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976937) (lf 17181925444) (lf 7449976937) (lf 7449976937))) (node (node (lf 1140973581) (lf 783720896249823267) (lf 8781623046772594769956) (lf 1140973581)) (node (lf 103916265447589) (lf 918821190503039006) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 963882476215320652) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585662906428) (lf 6051198663690790535176) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118757323341960) (lf 138549404860470) (lf 1044943972181000260) (lf 118757323341960)) (node (lf 532541) (lf 9298077839840896450600) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 738675560569667598) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 8707836055084459556872) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8560117993903508357140) (lf 2483134469)) (node (lf 3825541129) (lf 774698305979777040) (lf 9076897081329353392216) (lf 3825541129)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 91269867536422) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3020038157) (lf 954842291477438480) (lf 13960265798) (lf 3020038157)) (node (lf 1071961176664260750) (lf 756691604051656734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 5235081270) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679253) (lf 140754334302278) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 7969885243834116915238) (lf 10134659219)) (node (lf 65424767508503) (lf 9298122870339612098590) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 16845438984) (lf 761931) (lf 761931)) (node (lf 141304224555201) (lf 127552476479496) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1288081174635470862) (lf 1008913531800387648) (lf 1098997064119550020) (lf 1288081174635470862)) (node (lf 4362592303) (lf 810742494550982700) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714764496) (lf 85222083821588) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162411) (lf 78074720927756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 936839992024809494) (lf 4764803079)) (node (lf 1044928033423917192) (lf 810727102596153360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 1008901980485697582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742797) (lf 140754334040102) (lf 7315742797) (lf 7315742797))) (node (node (lf 918828891648401546) (lf 107212987351070) (lf 130856380121176) (lf 918828891648401546)) (node (lf 4362444817) (lf 783713200205316126) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269653364884) (lf 1135024762163740726) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041811574325428) (lf 1130537661385048152) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 1153055656166457382) (lf 117110136283283)) (node (lf 3825639465) (lf 783718698971414568) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395)) (node (lf 3416479) (lf 8560036922513145774088) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 1008918479804039244) (lf 1071971073811923014) (lf 29140078370853)) (node (lf 141300197728441) (lf 1135001672419295276) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 85222218039318) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 1062963870664851468) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 134151425392676) (lf 13356032135)) (node (lf 7315234859) (lf 7527136352371890192400) (lf 7315234859) (lf 7315234859)) (node (lf 43435743043599) (lf 864790089333997620) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 138001997414468) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81605370723237347941498886) (lf 774711505823563816) (lf 17181884534) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1135012667535769664) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815065) (lf 1130538762373087342) (lf 7986815065) (lf 7986815065))) (node (node (lf 14429708439) (lf 105564055535670) (lf 1071971072872398904) (lf 14429708439)) (node (lf 1548443) (lf 963862685005824040) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 891797947766325260) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 140746615717896) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 9003083073541012045894) (lf 1368103)) (node (lf 42336097181701) (lf 7896125292435443646508) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 16845684774) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 17181032462) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1153056754067488782) (lf 1204363)) (node (lf 3825541159) (lf 7527028265980833103888) (lf 140753998839926) (lf 3825541159)) (node (lf 57729259987013) (lf 864786790262161454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 2097307) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885787659) (lf 107212047826960) (lf 134152767569976) (lf 2885787659)) (node (lf 7449468967) (lf 8265096187314162008080) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 8265096207105371308084) (lf 5839151123) (lf 5839151123)) (node (lf 202317522370664) (lf 1130522267014070342) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 114908697059469) (lf 810742501865848876) (lf 1153049058962374692) (lf 114908697059469)) (node (lf 134702591025301) (lf 1134993975838048286) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 9298167931624653324364) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653533) (lf 8707529810309797806088) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118759605043336) (lf 918839882200670272) (lf 1107994367903711300) (lf 118759605043336)) (node (lf 8389107765) (lf 8265105207707556298792) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 137998239301646) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 8707908112678497615880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 8707754996888236507156) (lf 4630814725)) (node (lf 101716168335525) (lf 9297933711458680799248) (lf 1153051262549065832) (lf 101716168335525)) (node (lf 15772262603) (lf 95662746697774) (lf 15772262603) (lf 15772262603)) (node (lf 15638233256) (lf 114360350629926) (lf 15638233256) (lf 15638233256))) (node (node (lf 5167751181) (lf 1008895936393117712) (lf 130855172161606) (lf 5167751181)) (node (lf 4362461229) (lf 9297915704756752678942) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632900) (lf 138546787188790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 129756331991148) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 972891879862108198) (lf 14161207443)) (node (lf 65424633159703) (lf 774711498508697640) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 828747552714588168) (lf 1827037) (lf 1827037)) (node (lf 141304157438144) (lf 135249057988616) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459926) (lf 13086867528) (lf 1071984262045827140) (lf 999903581552459926)) (node (lf 4228309023) (lf 810742496161595436) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214430691536) (lf 138002669142036) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3457327) (lf 13959790604) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 1098992668354969622) (lf 2617434119)) (node (lf 3154485291) (lf 7896017190651223769104) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 9298113871936450363438) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 114361558589496) (lf 7315497005) (lf 7315497005))) (node (node (lf 17043571204107) (lf 918823944785068062) (lf 129757942218856) (lf 17043571204107)) (node (lf 532521) (lf 783713201815928862) (lf 532521) (lf 532521)) (node (lf 65426915254343) (lf 954868679756546112) (lf 65426915254343) (lf 65426915254343)) (node (lf 974903) (lf 1071984265065775208) (lf 974903) (lf 974903))) (node (node (lf 117110136283269) (lf 98966985687092) (lf 972878680487919672) (lf 117110136283269)) (node (lf 12953526453) (lf 8264925063722461151272) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 1107970729612066824) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 1153012773199069192) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 117658683621454) (lf 8707836089169320017990) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 7822284272944942678060) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 114359612391446) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 8781325797102559870990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 108862791794726) (lf 9740061023700435124228)) (node (lf 7315234853) (lf 8265006115321614434320) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 7896071253637961613364) (lf 61028197523471) (lf 61028197523471)) (node (lf 909419) (lf 138003205521476) (lf 909419) (lf 909419))) (node (node (lf 96216999387271) (lf 878297596123529256) (lf 9076545771971115532324) (lf 96216999387271)) (node (lf 64325255864357) (lf 918821190502891550) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 8265105220901695832128) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 140754334679156) (lf 7852597305) (lf 7852597305))) (node (node (lf 963857191810515078) (lf 13086818358) (lf 9002983986652628320312) (lf 963857191810515078)) (node (lf 1564827) (lf 7527136365566029725736) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1130522263121756172) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8707754990291166740488) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 6420178585559972954128) (lf 1044953874765250648) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 963864884029276204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 2056260) (lf 16443613413) (lf 16443613413)) (node (lf 3227975) (lf 7969822180245194080270) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 127553281785876) (lf 1597587)) (node (lf 57728185999399) (lf 8264898028930557345808) (lf 9076843038133824847960) (lf 57728185999399)) (node (lf 57729259986953) (lf 954858784151748654) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 90170355908644) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 1704004) (lf 11476770955)) (node (lf 61026049777679) (lf 9298167898639304491024) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 105557948629046) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1130533262130511942) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 864785697394393132) (lf 1153056755543883812) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 9298077834343338311710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438565960) (lf 9298167936022699835476) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345000124) (lf 8707538817509052563464) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 156134677839884) (lf 107215269249088) (lf 129756331606084) (lf 156134677839884)) (node (lf 12953559221) (lf 783720896786710572) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802136) (lf 972862741193359374) (lf 193520556802136) (lf 193520556802136)) (node (lf 3309861) (lf 1153049057083326472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 8560262109091584475156) (lf 10000375941)) (node (lf 128105521160359) (lf 783705504831881232) (lf 9076897090125446414440) (lf 128105521160359)) (node (lf 1679437) (lf 1135002771931070510) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535279146) (lf 1130531060959739942) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835723) (lf 1135014318145765392) (lf 14497218648) (lf 112711552835723)) (node (lf 3154452497) (lf 774706002158518302) (lf 3154452497) (lf 3154452497)) (node (lf 134704738771155) (lf 116553870327862) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 138005085552756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3556941843) (lf 107214061240366) (lf 140751448358950) (lf 3556941843)) (node (lf 35737953558581) (lf 774711500119310376) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1130512367248523272) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 7969732104954111623176) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 123158389325896) (lf 1099008059235991620) (lf 319523)) (node (lf 516127) (lf 9297969755648862617644) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 1098963531162615828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 134149814779916) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 9076843001849941131286) (lf 10134560903)) (node (lf 11611234443) (lf 79169669480464) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 864790088797044788) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1130531062167699512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863553039) (lf 107212987547678) (lf 17181769832) (lf 43433863553039)) (node (lf 1466419) (lf 9297942726354516951070) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 918839882334961728) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928259798) (lf 1130538761970434152) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371475) (lf 107214463893556) (lf 1107986671322300472) (lf 47830836371475)) (node (lf 516157) (lf 810740296735686696) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 698136016963354636) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 1153022668803866632) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063557) (lf 138546787237955) (lf 1153040265150922822) (lf 99517145063557)) (node (lf 565315) (lf 918828887084433452) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130531059885998102) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 108861181181966) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083120300038) (lf 734173610343907344) (lf 129753513033766) (lf 9740205152083120300038)) (node (lf 130303739125901) (lf 963849490866438160) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 98961281581108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960527) (lf 138004547862596) (lf 7449960527) (lf 7449960527))) (node (node (lf 6420178585566483398790) (lf 107213658439720) (lf 891802890871013412) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 1134993975837900830) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1135019264605519944) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 936825697433911304) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12416376969) (lf 116561319460918) (lf 9076843020541638803512) (lf 12416376969)) (node (lf 2056371) (lf 8265006128515753967656) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1071941932861472780) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 972891877848842248) (lf 3375389) (lf 3375389))) (node (node (lf 127005338443943) (lf 711647910793822224) (lf 1108004269548552280) (lf 127005338443943)) (node (lf 56630151028807) (lf 8265096202707324796972) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274567) (lf 2056400) (lf 7047274567) (lf 7047274567)) (node (lf 3457353) (lf 114358739304462) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p34485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c30e840e8e83000c3a18740a687191c21e441380da104a9a0c59b267f1cac99ed25f1061104e1f384ff0c3a104a99dc23b0c614ce60e3823f04114cde2f281d2a65f0f9c99747cf908e1f3a206c3e708194cd624d8552a66709741424da99b52369c2a947ef905e1fba27bc85f0f31103627b840ca663184c994532f89ee1042996c131070d1e8627a86e48e9b1d343d040a7833a029a978c0a502011e2e978878aa6570f9c206532987ce103a993c619264b1884155531987ce4c62991c1db00411d5e3ca859b0eae20f2990c5690aba301a98fc57f0b122fe298ec01702ed4c4e989878aa4f319d415747918ea61e42406d27910194c6e3208682a633188420753178c3e082298ac1c704154c4e4388830a62305340a98020a61f076c142530d84ba0aba985c57109914c261f38412a60f4bd42cd530587ce18842095303838e1884105476b90a61daa980c3a307ad202643888088fdb05243f68779908e1de297fc69f0d891f263ab87c8a5fb1c1439052fb90be1fa297cc621041120664388818a5ef1e0441947538ea6203297ad26b10654bce40c92f190e2218240fc83b103d4bbe3a8881ca5b71fbc417879ea4f715d42344a1587424b12410c7e910be20823c1c7c510b21e0a3aac199033a0402345c4850d161d5493d872f24f6285451f82d905a62d3c9678ba2942b0ef433d82c7058229ec5418a150b0e496c96d527ba5de49ec53652ef85b60b1451f52ed8d6a0e5c38752eb8c8219aa974c7c510b2219a972c7510f9a0cea970c6170d054b5612e82aaa53b1844316466584ba19940ee8286a5071b5c873525d8be61b1c2e6862c949f170437046378c6e1bd437b908e8c6f424437c90ca8c6b18d42e086369147425c86886fb21b51d56941872f0d1612142d288a30eaa293a437c5cd0ba61a0a3acc5c10b861a0a3aac75514f60b6416992d48eab1d5492e8a8305a62fa23aac395074209741e8833d06b64a742b492b30d6a2184433886b0eb21d443aa886f0f8a1e1c0d280a9050a073418083632553161c939529fa4a621aa92ed2b310c21d6443792e5033249740db4a4f949e31fc64285870cf215a41ce82d317660e8463083b90e5621bc3ac877f10c24a6e0d287110152192c9624a2b8c2e1b82451c48525061cbc451839d07322fa43d7929c91474a0c1cf868b11460f42424c86f10e22122451c56d0b4a16b4242868b25061cbc1aa8a2b25364a7494588610eb221bc45192e4a53b4a7454148a38cf2161c0cc81b901f64aa406a88a3253a0b649458b6910c20ee43ac886f0e5528ae1cf86ad145606640db81b901f64aa406a88a3253a1acc94d85870cf20b64481890516d22e141dc92e10e56008443981370e9e4a7a973c60f0c694a7616c8b8a945728ac5418d03162e4a749324a2ba53628ac96e92e4a53729ec16c8b82945715a4388864b25324b9443787590efe069405492c5157e499494d8a2aa5cb19e42c392d30e561b5c971c3bf15e94b860ab84d0909b1d4c426529987324a6296fc72925bb497c43052db8e56293c96cc87325af49ac959525da4ba4b4a96acbe1259e2e0a969c5870cf21c92968c3a107a14ace1ca92b2a59f0e84957c35b07a149661ab9258a4bb1b5436b816f1965228e53d8a830b0e19e445187250dae297a451c39d1142228c437925d0eb2192c32a886114564a2c1d092c50d5a1acc0638a7d098e127c01052938392072c1c352838e661a2c24285a5252629b49418199036e06e407d80fd132a264c38282d317a20ea4333825d050e4b141c38041026a0082949c38f090a4b1c94982d705b64abc1a692cd8b0e4b2e1d9867925934b041e552c785b629ea962c25d05154b0e36b8caea583495439552bf8dda1bac84752bd8872154a95dc36d05554ae638283a90cce1c8a95bc6eb0dd2432a185c18f0616065295ac05d0122001c08052b38ad21ad438752b1a5220f2a957c485149e1ebc50a52ad8fbe1e0643287808f5f0e9412e81d92556117c143473f8e7e1ebc12d52ab83b20e9414252a981fa06e23e1c8650f854a9e1f483eb0aa54a9645188a1004112e6289849109714a8e24884e8a5430c2494b529f8ad21e0443181a30e1e04f435684caa53b340c06e8b16a5372afc06e8be0a53315a432a8710a52f09741d28386a52b15a40d1529385a20b6c5155291a4d61f7a947ca7b01d627fa946c2e106754a2e2b4870ea51305540cb52878be618b2942c7970f4721743d1468b890a1a2c53d83ab0cf2161c395886f0eb21f7494283c114da297c1a3838f07954a1653d8a3f058a29b41e189ff24fb03ac932468b85b649f2344c6890b961a2a93ed27d25060f04942527d83520f0c93e5285a50a0b1c5695285820e0b1c61b528399aa2c04083c0dd24c90416082800f020d1f8e3ab87e2a50319ec36b8726a4ff19e42c386d70e4949f658083c524f70b1c613483f8e7e20fc2df5279909e21da3dbc84f0f6d49de33d92758b161caa939c6790e5549c60978020a4df06640dc526d8936132a935c86510c549a63ee926790e21e2a932c5890cf20efc3959263835e498643c879390761e4a92fc87110dd497643788770eb21d4c430880d0e2214bc23f525b86aa49661cf83d0a4af0e94143525590de21c43ee52538eaa1e1a928c57b0b35493e2ae838f0345167e2bf83b1035916762cf852b0b39) (ReplayFast.packedGroup 6 0x1d1e429874685cb217c172476990be1da239ec85d0e791a76428869c8c7f211431f45bf908616fa3eac8410b7d14d641685348fa7209c29a47bf905214d23d9c8230a691ec641585348eeb209429a4499902212621b3c7d506cd1d963e9836685cb1efc172425b8f66096a3a3c7b104b504b63ba812c81371d9404d40038e8e000a3a2c74500051cf639e80028e931d24001474b8e96000a9e7c7150bee4f3aa20c6190815500e02a9402a76f14849db53dd80b64f729f7c41d27dd0c961f3832489df0fac277522f80b648ba9a1c3e926851c863828720a69716249a552d187824b42206c06d08194cbe036932e8277066c09d46ab8e0e1aaa133c1c904cd081e0e38206840b071c102443d87d210f20f6c1c503d907ae0e281ea83cf07140f341e9838a07a2101c1c70405192638486488e3f1c1438f471d8e0a1c7238dc7050e350bb60e582ec894b0fac25241e5838a07920dac199036906ee0cc81ba836706640d947238e0a1c8a945c39d251550fe0359316a67301ac99c530380de4c0a95cc575257150f601085cf040d50ee24d8500851f05a4010428985120db41475439827a0642a1bc61d26514f1e01a93c6a86b018ca19c619265110461f384f508211f5e32086688f0f1e1c1b3883b0fad50c60308209838e186c10447ad8fb61eb2a17c5390a0150b630b86dea68315f49a0481d8a6a2074274542b865e13946595429838e187c1025317838e4c5a409c86510254f1e1ef85e3278d507e1f0941ea60b01bc98254278266154aa12c1bf053e07da1fbc3df07ed07e60df81f8a847043403d53e38bee4f8aa10c02700f9507e26c8404a7a706fc9e9481d903a2164413541d8c024f6aa0dc06926115066089807aa82f187c36f54158c86154aa09c6410e2a19a2a08d37900ed503e3d685bf0fb6210a9fbc06d27ed4ef602b93bca81b15c4265540b8c26103e1f38063081d1db642e876c908f013c094833709ca211c9ee47d190e21f441b354098c2218cc2e286e0a80f0e9419153db837e08649ed54058be201faa01c60508ee100aa00c32b27b94be634f86e089a3071c97c44cd899a14e426853ff8be64d8a9fec0ef0ee21fda9fdc6110c5d4fe61b682a8810306fc04053f78c264cba9fac5cf0ba200829f9c29102054fc61f08337278a4f749ead3d50ff14fbe02793d8a7db1a8c1c353eb838e08229f4c01701a14e2e0df804d0103182c9c5407f8c8219b2000c07f000202029f3c3df00560fda9f2c60f0d0d4f469e8871504ba4aac33953cda79a19a29f1c69f0e2a1b129f0c7810f194dbe13283868fd34dbc3f44509805614229efc1bf0c160cdc0fc53dd837e18340fc53398c2a4ce29edc29503ed4f661f0860909ae10123f9c7f310ba1d6c03e53d7a5f61fd29eac82f0f554f4e14b81f6a7a31c549e7c66b279b174c362450987be17ac25783f68a0f141c2a08508a63301bc98c53cb8a464f2624d8504a78f12c41fb53bf866e4efa9e2c60909ca10123b0c82f0ec1104630e806308214f0e2f98632a77f06fc9df53c1837e0a540fb80ed0f4f1e9c3b8c8530ee14efe300805703f1102e1f3840aa77b06fc094832b03f2211e0b387a90efb211c3be432580d2103a190c32506d60c829ddc57d077e1ca49dcd26103594ede2b5858d0b5d4be603792f88d9f05bc2c88504845708ac367906b04524242367c22d046a418a115cf2f1e4a08ac79046c9838a01040f246738d9e1714364466f8ce6170c33747b5909e1ed29dac6b50d6e33d29d9c7330b694ec63208684a75f027406453ad8d3e1b1a0dcc36f06d2163c0dc53ab8ade1cca9d4c5db00414e9e2e085c30d09401e33e90068dcf1c1439a46e38dc6173437353a58cce1cc2105c1c70c3e082a9d1c3c126194e86081825f013a0a322dbc375050d16d62db85370b694e7e43d87d986ce1f943ec539d867621d43e6c8590f994e6e2e08684a7330a1c147825f01954e5e1e08684a72b163c2d75393813a032a9c8c19d01954e3e04e8100a71b072412f8020a6db013c9b6538b865a07e29c4c3c107a14e1e1488686a45f1834201c3e1080545e691786f70dea45e2917d1890df648ba9c2c6190d054e0e1f0805b08094e06026805b1ef54dfe37686eb22e54df61b7838105094dee0e3861b0bb944c6026804f22614de63d1875a89df04dc27784a4a6ef186c341537584860a129b9c2910d11296e9b98a5b0d6629529b9c6b50d6e2a629b8c07b0f331e649b7c85f0eb91ef642987bca6db0f84201936b80f64da63f9885d0eb54d9e008801702014d9612e82a8902b1ad43598b60896f12dc433885910291a962ee87070d4a154a9b1c60f0c5d218e0de92db03ad1d3e431874f1066166242bc8670dfe1d463a8885687eb0f7c1fa536190ba1fca9afd35f20fa083c835535f844e086c83041d3837a074a9aec2a90d0d4d6e0fe8686a6b3183c31653538e0e4d4a9abce131c021bbc70253558ed61e6a9a9c6a10aa54d467db810f1fc14d3e361871ea69b06dc1e2868881a710c42ac844c819f033c00380d2a6970eec07581aea6931afc35d85dc8fc31b543924659873619643884453907220ec3f041b7833206da227c44f0a5e114a9a3c4e90f1f4bbc3c747218aea1c829a2c7050e3e1c8434f85f70bb90f6e0e2803d0bf60c5412181ea87b30f6c1b483d88e87128c00f80110a0a)) (q (ReplayFast.packedGroup 6 0x12142b685aeaacb0304ab2556ba4be49ce2c483bf24e555a630a862caacf19ec395556581760082ab1c1d90495558624280c50cce5072aafc54308cd541e12a9506aa7f1ae4a9f555d8b165392aadc56f0e3d532ea65844aaab31214aabc0c502495556218844a9093212434b447f886219e423f555385c254faaa8c1ef067154fe1cb953eaa9f186c102554d80ce0abaaa5c6d70e5253cc37e5549893e04ea40bc789102d551e36a8728aa8b218497655438b1203ac0d85541850a17e40f5553f86061f14433870eaa7b0d6c0438194aa730764a9c953b8e2a0a1aa9cc1d9063954de1d094ecaa6b126c28155338d6e1bfaa98c6ad063d54be0f88338aa5b0b8436b81f106721f3443a94e4aa571b5436b8cb2aa53163429285b0aa4f10c423f541da83a119aa92c5650ca6548e1ce8710aa4318a437e504d84fe0e1c17685c52099547e24485b4aa3b1acc35a8c80aa370a4c19c5519818a0a2aa8bc56125d954564018450a9df1b7417094eeaa270ef41df8ad2aa230e8ca7654db878a536aa87c5150b39498e1df92630e51203e30e840a8f2b03ac2c4868108fe202c40787530eea1e5443b81b109c21cb2a86c80d08f1542e2c3843129fd54269a986caaa0f073414255058d021caaa81c5cb0c595406439926b25d953fe395880d08fd16de2db83d0a9fb1b5c359858707721ca496e928aa9f71584359870ea9f31acc94554f7a5ba1c3aa7ac6ff29e71d4443a47db8fb621e2a78c7b110f153be9cf872ca9db0f041eb54eb8a2e477225fc4bf0aa553a62c383fd0dba144424884e6a9cf1b7439454e58772538e36b8728a9ab1634a6a54e1a9a21132a6fc3930abe02dca6ec147034d536e07c885ca9b3149c2b585b0a9af0d6c1ec54d58a4216c2a69c1ef055553464028784a99f023c08e481f903e21e2a66c61d081d532e3ed886aa99317ec0f354c7887a154aa62c28504c219a2826c5d30cd13d2602181e49e3b17d40f34f1b80da4caa02cd04d1e3a016c02c8f1a9e3b41347a480571e394136025804d009e41328dfc5ef28f10d9e01e81e8866b088ca3c43318be646fa139c049022201da04dc1bd07c21d743ad84f70f464d840e993dd08061014139826b066a0cc40b083670e8210d404d527180ca49c2a61c60d03ed5306a3c811326e104c609882eca97f00a40899371293952f60898000a97701a4a195445896a5112a5cd2fb009a06fc01585e30e820fdc1fa84350abe52de23f87bf8ea61efa427c067109d52d63ad87a3105d52ce0368504a96301040f454af844a17b417e80770f320752a48c043292152b62c8926ea95717d49b154a9800a07aa9f4d3e902b1529e35182eca94b00fc0ac54a380d64faaa50c0430bf60c640f5549f8b5a0474245549d8bca51e2a4dc7df07955266015807ca847174c2e186ca89e30094024942289db13c427685528f3b1e740ea54978bc652561fb83f50abe1244a49c451100a1efa9e9c60727a5524612285f5291f0c4c0f5548d8c0e20b2a43c2f7290d522e0369330a91317bc1fa54878bda0752324c4370c91521630983248f3b1e740a4548380f64de40fb5481841a18d2a3fc6130c654da630a863280f34da403c547d8e7a51ee3b380b8a7e7017408a809d27e551e6017827503a551de01a82f503a951d602b832b03f151ce2fd81eaa8e314dc282546f8b824ca2a36c5c103d151ae1d292c4a8d30314232546782aa49b2a32c16b02752d3e10d8295169d518e2fa81e8a8c30f0492d545f8a8216baa2ec0370bde516417a87f10e9a0752a2dc05b0c1a4f4aa2cc4b107ed515e1d083d128ab0dd4145541f807a07923cec7790f394ff6300822103ed11ae026822128411196232853b08d54fce306805b0f464fcc0fb484f854e213a322c059283d027e13f8645013d015602a940305324ff2a29c13b0041099e2e58668813f027c13354518a821322a27c60f289b17c4317471b8ade1c6aa25c3c107a951262b584c8a88f15b423054458bd60fdaa21c29503ed50b6a1680ee8f4f0a543d35337878606ca87dc32b266d43c662681651839214642890fb043643c2a16c7710e8950762a185aea8031e5429a53f18b1e06d29edc0950e814f46031932aa78f10e40534e239c42388c2a953c586920d3c57053c18e921eaa9bfc053052a18040fb534f8c324c2299bd22f21e74f549ee48a38be218b2429c0550c1a0a54429922e90e31d649ac486590de50b242fc87324d64a6242ec58f24dd2166307931a8f4f03bc3d381f690a71fec3d681f690a308c410b90f2909f186c10348458ef2000a421c613261121062fb93d09077187c370483980a64f0231bc637114520be024941c905b01349ed482b80b64fc2414c3e12789209e02d9400904b1ba49bf4823837a4cda408c705269d1f862c187e083a306f40e841d7837a075a0eac1bd03a90fce1ef83f287f30f7c1fc41fb837e07ea0f9c1bf03e510161f0840483ef06fc0fb41f5837e07d2203c3e1080d1f9621093c6825b1f9409647958fca1e523c4c7e50f111ec641d87b0900f20ec41c47db9076201a3a5c7db0e951d8e3ed87628e9320bc3a447f9905e1fe23b9c82f0ee5026e427809a900b213c40247ff909e1ffa3fec8590ff91f1642c87c48d3b219434e463f90ca18fa3bac8650ee91d9643287649007219440147b390e21eca3e5c8710f95) (q (ReplayFast.packedGroup 6 0x222e2d683d683bf0dbc1c0828b111623140ef8d2d166a37d429f855108d200ec01e827908922fb4224853f0aa211a41b7837d28662f7c6d984171b76183c94383231a9636fe124863497db50cc5ef8bed1b0337e420b8e0497db00f401d8bed0c1e02349e14bed86de14fc1be854d0646133c5da814717d92cd6691803d0076583c34a8d79166a35846b38d6b06de14fc1be854d1b020c8c2678e2683bf077c6b24769809e06740cc8109054e35a410c860d2c51077e0ef875f8d2a38120efc113118a222c01181df0bd20894a3c879f0ec21da43af804f00ed1d7e11285e928f21e7c3b08113004601dc024875e8ed3077c11285e928f21e7c3b088c51116008c0ce819926621da4a6084f1009e01346cc8e7d1c651da659a87690832107473a853f0aa211a47468bf38b5a121a3b4c53f06de1c8c11285e928f21e7c3f7827900460e041458ea50aa214fc2348e6d08920fe43598bf28ebf3674a5d8e9083bf231413c888b06de0e04145875f0ed2010c0ef8245166a352e29f855108d20dbc2a68723099e352c5da8bf317da1ae40a38dbe9a9711247288e851b5e0be43298bbe8ed309e41b78381051614fc59a87231c561da403985510a7e11a45f986b50d6601145da815717d92cd62f993588f7b1fa403d47698892387a3afc75f04f201cc462836f07020a2c3b4961f27fe15441b7853f0e462d1c329846916791da6a5588c48ebf2314445836f07020a2c70e87692956183c1038291045e0cf4089827906de0df46a5875f27fe1ef418e82dd069a2cd23b4c8c504761da475bc19d033239f615381088ed3387408982791116008c6c79067012a3adc3ae87691cfa02e275bc22f004609ca73ec073087e04742444e1d8c6a08ec11f8e1c9c830df42a693172c1a1aaa713c4b505fa2ee26bec57f2bc9352e08980230aa2151c29f854d04e601dc6c7804f290a388a4a1d62b0239248e0ce81992c2923163488e0a91170dbc1c0828b03360674b11888b038a589401088c5124609e471349238a7e1544234838106ee35f477189230556390414b80b71285248e11d86931da52316704836f07020a2c29f8551033a066c4458469038a00840e6962306ee584c15588c49117588c1b783810516066c1bb819d2c62583c491962f055e0aac0e380211116352c713c6911afd352e2248df49117583c6be8e270162222cb0b8eb71da6046473e82251a9558beb07819b033a5844b1788c51dc6389c14b8e41038e00842e79617040e3b4c1068e7c918b58440ce81990212066c0ce962d038e2314010562fac2206740cc8d7f053204246af560fac5e583c6be56318aa214fc234562f84ea09e4713562dac5a0a6414a8e42ac5b15442a3853f0a9a364414b8da8ac5706740cc8108ac4b066c0ce9624ac5306740cc81090eaa0a440859482ac4f4de403d562583d207142e38020ac47066c0ce962100423a762e78e9cac4317442eb868292570ec41e54923833606744918925004123160cc892b124a23140758d950892357ab0fd61f041e0894699561f9c360864698561dac3a089c10d8e1aac3b38941078e3cac3704643aa56198ba217243165615823203fa74ec5d50d0539f673e85ef04ea00c41f38e9d11e209046a584192c29585e1f38e9d1cfa105c4905615809e5302b09c5c72c2609e449284491c3e07a411d86951cf1584e6b381e904761a546bc56118336067448989110041583e13b8d66902315cc1d38810ac1b0c540f3560b816e0692b04c5f7098d581e0e481c7055105d60b98175004158162be855d0ee9580e18c95dcac03098c157446187d2118235ec6bd0d821772affc57d2bfb55ccafdd33d0b3157e62e685c10d9557de2ae95e0abeb16440b781b4abe716440b781b6abe31574af092f70b3157be2bd95ed8aba5784af5d2f70b3557a606e81af26261672af3c5490a861412af2c1af2bc74c4c2cc55e1873202bc0d255df87861ce2aced19d1f0210648e552e9877e5672183d2e9060d57762fd81ec856307f412542ad85620dd415655db811e094aab7c5852add576624887b2abaf1a2c2444c61869a0d1c63055d581aa06c2a99c72929e60d34a9955d38daa561240dc81b2ba349aca7c55cf8daa1244218855f29e21ca2ae6c6d7193d572e08b82aeab93163429285aeab8f1ad435b8d08ab5315bcad455c58cea07bc1e082aaab87156c97655c1894604ea957c3c1255d56fe1d192fcab7b0e8caddc72f07ad56e64399274ab3f162c1df86dd2b3d56de1cf835707a956d60338202ab6718a491e5275877e49d2ad8c73107b149de1dd9276ab5f0e4c0e7834f060d56b62fc81e8aa6304f4a9855ab87824962ad4c72f25f9569e2b28710ab4b0c5c36355a38dae0b849cf8728ab431a9c098485790ae4a2aacfc1650e5a567693081b0a4f3035493c559b8bf2079aaccd2e9060153562b594d4ab2f21d443394e50a561c42acac6d715a6544c33d8726ab27185c342559183ce17ec2fc8722ab1f0d5c1ec558d8d1248f2ac5d25f255119662b28658ab130d941358300ab0f10c422855858922144c274485b8b1a16ca3e4c7c910b5560e0448124ab030eccaa3c5832a8d55fe356928aaafb1b54abdc3b30e5155e640f84e8aaef0764173831aaaeb497cab9c57d29c91bfe36b86feaae3161492f956f877e551a96fc585077e1b5496f94f8aadb) (ReplayFast.packedGroup 6 0x388a72ecda3052a38f272bce1b052a363a6abc64127c9349670e9328908f0e041bb8d248ba709d470f4509850a19b203cc38106ee06740cc85d31aae35047489387108e3aec03c82ab1c6e042414b811f1b3a11dc52040798ba635046ab8e91009e2efc9c38d730a123acc03c8e5720ce397420c8e709cbb53042f78e709caf174c2848eb30c2a211c1c083770476081c75682ae80f3013c106822f1cae4ce498b8e711bae3b0420c80789ab717c49b44d578a124cc47024d53850a19ba6a7c07b26f24f4a69ec04d28224f4a69cc11d141d174e28485d31c0934de1178e5c8ba7077c1c0836f0be2174c142862d1c3a076c31a4d339ad2390c71980551b213496155962a977f00940158d6a911718545df45d38ba63bc442381df0be20e041bb888b2ad20aaa691cdf5083237e24a1c36f06ee0f42445c84703be174c2f88d25128658ac1b783771a4628fc4458d318c2618b2445c36f06ee3adc445848c9a53091431a4d25ac5604743d3c7a7058a0aec5144d23ac5a1854103823f07a12d4e2ae8841a4a255ac41847a794460b4451e46b197460b4461346398be2540c33645d3908e353c69181df0be20e040cd8377033a2d4c335866f0c7217542eb85cb00421ac42e98d330556181cb158d25012a043c02988410f4e083410b961f2c1a34da420c477266234f22e9c84703be17c46918b530cde19ac31c85cb033a066c2eb85d500421ac469c8d290c6206740cd81df0be219ac2eb85d50042174c11d80451ab621040ab86c69a5310fc01882072c5608ec11f8d251a6234dc04a810f04ea17bc19a935501711ac669c8d4f07020ddc69486b11a4a0abc14c8d568d6310fca428d3d0c0a1ac45dfc23f0c611ac6358823b26d51ac669b8d530bd600c41ef836f06fa34c418e81bd04ea0bdc19a8bbf0f2e1e7c41f87ef0d620fe26abcd5306de0df4103823b047e34c469b831d04ea0bdc5ce4d299a72354c2f58d4f07020dbc1bb853f06fa153469982ab052e58ac6928053296e010c6ab8d29099e0c7ca558d36a96f34cc698961f28f244c694293d29aaf09143184b539a72353c2f8838106ee14fc2a69131267634cc15582971aae0914b0694911aa634a426784b5174e0b345a94d579a6e356c38a8d53114618443768d56a95712d417c8c10a6d70dbc1be8f1d2c4a010c18f533b8c2a4cea898cd4f114634c42fe86150c2634ccb0f8d3d052e016c8df928503ed211ead288469d6f3adc20e84191ce93ade73684231d29390601480251acd351e11291be908f077c42385091af2351c73c8025022639048988e25237e17bc3cf876126d65304278804d1b463adc71e536b883250cc74c51319a8e39042fc94ab263617f430c861b226238f403d875b2c524daa9f7c0432c054dae3d1882d1b453906320820d043208941178e3d1c4a39740e3861b0bf25894720800d0bb9211e0ef850907020dbc14294b72b4a35e42fc94ab108d352e027936b27dd211e089802528663a64027931b0bfa387430b861b00863b7471e8dbb0432211c03d8ddd0eb6352c9b084d327e9569642c81dea96f14240ef88591a8d52aea1994ab26b2351aa55d4ab08324d6474c54aba6b239e2284c5092752527ea19949f084a107c728549f9a7a105c69c549d9a82109473854138d263a02992c38106ee06740cc8109264a0c929ffc75d00ed142628493a98d26382a774c10902391da63498ea08a1314246968769022600940ef823328664c6c2fe861b1c660134b14807b296a3662728d4331cd9142669685090ed2044c01282330bfe013c03d875b26c24fd42698ee91cea219474486f1105239440c18dce9dd334b42848dfd0ed2044c11980250bfe4db4027807b0eb64d849fa85810eba4bec2f183f707ea157c248843f08823ba4700949f1c2d3ba633a80d5296d1da611981df0c9635ac01586931afe50cc77487691ade17fc027936b27e91da601594331dd235bc02785ff04664db403d85810eba1da497d8d5f08de525a774c10b0eaa3ba29c3c1131ae53bc60898d649dd304440898d5e9d5b04943aa4055812a043c23b80549d1b185c98d4d61844e5272284c5090a1a077c37d86f50dde14fc2a68e511d0a3a346b08e888a1314340ef86fb0dea1bbc75682330a113ab629f854d1a6e354c6ad8d571ac317dc9f1869f0e2a5694264450983be1bbc37a86fb005614246b087e70f461a4c7568ef1270e3ba4027807c9dd33ba47524e49a752186c30b8e48a7533bb430f8e42a70f4ea430c861d1dd93bc602681f7058e01ea756c1df0a121a4c2fe8eac9dd33aa4719869f10753ab69d481de8a1300ac37786f50bc61d7497d83f70d26144c77485fd0bfe180401585e307ee129c75683e70a113ba6349802b0bc61d7497d83f7094e3ba43ad936127ea4e1c7564ee99dda3bc49f18ee8a70f186432083e70d261d6c3d1875d25f6178c284804d270e07da9fac04f08094ea698d94bd1afd3586119802b0fca37c4a5e8d6102f601f40258d629dc7010c0ac4509805614241fa83f7087e129c726ce4d26363ba2726c5f71c9a3bb4a098ef89c9b17dc34f93e31de23934769c64126f53ab67548ead27c63a9203cc079105139f60cd819d0bb24ea2715c22900f9389e10e807c9c3b066c0ce93f49a97066c0cc817697db1e6403b41df83be382259ac04b00ed231604a810f0171)))) (q (q (ReplayFast.packedGroup 6 0x357c3b7875d0eb64bec9b08403080a11bc23a8bbf292e35aa040cbbf06ee0e04154807300f201c420f804703be142470485510a8e14fc2a6807b0eb61e8c69c8d9127a636a40408dad0c2e4ec2040c07b0eb61e8c6a580811b3e060c6c94d39883e01e402381df0a1201ec3ad87a306ee0e041548509083e4dfc3448d3291f7178c1fa405580f2011c0ef85091af2368c0128dbb00f61d6c3d180551bba01ac71e876d8c1a20b202acda31af201e4422807302b601c46dd80551dae186c100d31b1c1103b64228079008e077c284838106ee06649be8e411bae01ec3ae875b09ee4d8469c83e104020a44154806b03fa03b47128d791b4637740de94c104ea02543a085b91542057c20240ed87c2077c03c80470a12390403d875b0eda4d842ff84051be2363c6b38dc7012a03b40af816511f61cf26f8c1df00f2011c2f285090bfe52fc6af95031ad534e674c8ead10463882100c0791a7201cc127820103be011c2848e41108a375c03d875b26c237c47148d73297e35fa714d3b11c1137c603c81df008e142472088451bae01ec3ae84f71c4a35e48df8e789baf36ec74c8dcf884a39b26ddc41f083239e26b9cd8f280638a26b2c47726d934e603981df0a1234e49be81df00e6047415d8a0c908b0ddc03c8069070201bc154806d008e077c70485d30a1221146b28da70d26368a6b2c76f0eb61e8c69b882f291a3b5a69bce3d0d26390a422c509177e34dc42284251c5e373c41787ab0ec22cd2422cd37177e35e46ee8e3d1cba02544224d379b4610946ca48458b761d6c59a47f780da01a46ce8dd71ae638dc3b78025012a0a54a55476f89e235922ded3070e211426704820d29021424422876f124601e4037820d290214243b7892300f22114033806b0702151c1bb854d04663a646ee8da30fee16f46ad82af1dae142c76e82992a451fde74c84771dae1dc630d931a8edf08cc1128e248a13142469645bd8c825204106837d0a9a211430d8d37294608cc1128e991b46377471283e1009e04442fc892300f235e400a8005004a02549bd81eb06260c546dd86ab025250a414880ef0ede1dc43a087f70b7a4ea473c4d37846634da491c0411245356e1c083772852553498b49238bf20a0c0f44509924637b40308509041a01e47608eb69247142410b8df08a1308340c5850912464c5c6ad93569bcf117c9c849238a1208344918de701123874a264de7ab4a0242284c17f0316083402e806100c6248c2a3854d0a060e041bb85f1289e4fec15985091bda379c6cc8ea91d423a5414f833709b630826f3ce0b0332376c6cf8dad09b20cdc61086811981376e14f847721e22b5a284c54707020ddc159854d0a06376c6c48dc91ba637846f384d7053e1422760c2831d81580e00295a5807201e2ab5c19b033a17542eb8020aa47139462654b7852252daa81c04f005601ec9b6875d0eb611d423792fb26c252549fa479d8bda0bf43ce54b78f4607daa55c5bb0eb551fe122947e83e7086414a832b04e64de40f95411a50a074a9f2c38106de067406580cf00820a1a9d4c41908054e1e08d803901214dc60cd819d038e01bc010536b8bde00dc9b881d2a6d3084c03d45bb837e1db43d181f703e603b42dd815d0e794ce6292840aa54b162c0d74ef1800a0422764c067021139f675d93d31c6d39d62b495229b0349a41e54b3b8ad21c42491ce05043637b2422c219046638f23cdc21706562d2a358c8450291174e30c93b08a1311dc62641df80f2359408781131b160174696407983be01e42e9838106de1424358828503ba076c32f81c5048e387473e85dd07ce1e6c9aa819b033a023c952479b83be01e42e9836f07021ac414281db1c3a07740e28e7d0a12197c2ee83e70486091c1bb83d126aa0b6c4ca46b183be01e46fe85d303360ddc0ce879b038a17e401e8239048e07b401083e70d62496c9aa8995059e2482358c3e703360674358935525491ac61c083770232362c154925b26aa37b414a86b08f3737d403c8dfd0ba608342848d65087e00c46f58275237e1e6c3b588c5124524fe01b85ef1de246fa491d61b1b1524161e887a68a1301e42848dfd0ba6022c2444903920a240c20b84211d2924167368e79083639d2481cec91d3114260cd819d0a12171c2e480208a13077c03c85d30702066c1b7819d120600842ea8905048e1422482c19d0336240c01085d503be19b40ce819b120600841f38e1d03be01e46fe85d307020dbc1bb82850472241449f8e6d1c5e2cec1558e8112460a5c6c08d94920b0e041bb890507ce3a6471e838106ee0aac76b8923052e368c6c0c477129124fe1f3838106ee360415589232c5a24fc20b87689b03387459dc38106ee2416b0d82a92761240e0ef838106de07142eb85088ba74ce431a8dfd00f20e041b78905038a071c142961d11de174c48182752c36071c6b483772c0e357c14a88f4920717440e2932926d6240a482d36906de0e0403c8905007a0a1499c8635270e35946fa827516763604a1993a8a70f00f46f5536980f2241401e9339044e37aa482d339033a066c010890504364da29b5c4171c414da670e93eb1bd924161f38635120a4d566c08df49d93105476453398c6a3812778d2db07e935fe3498d7e9d8300f4b1245d38ba635aa75bcdeb044637c2756c5510a8e14fc2a68d6f04ea) (ReplayFast.packedGroup 6 0x14241f393710f7a1e643aa810b09e237d41f39371033a066c01081c50c0a00ac03d875d25f658a42dc83f5087e0344134936b1bd518163028e2e8f330f9c01193710f3201340248d908f330ddc1f3802326e20e0415487bd2ad6000430985090d0e1e62302c19d1c361814355936a8f7b000470483e700464dc4284838106ee011c03482a90f32184c9d847998f3239c473e802b2c4d181670d8e2f00521ef4a4444038402008c284807903be100a239c0671c664f4c42c8ea08807011c00a8e9126e21fda100c201177e08040148deb1c12008c100802b033a0a0c20180d0810300a4015819d177e387c22f80808403013c01185091c120674423820108e6117c6f3811701a2042c134828300f61d6c9b08d7326d63654a018e8088e70804423804f0002142441684730f3201ec3ad93611b3a500c75d44739c1220bc054819900ce4e3c085804f0a1201ec3ad93610eba4bec75d8e7120ce1814a4485ef26da10142188473292920be11d8922905b013c1c0837703320aac4168105021601ec3ad87a3105d20b66ce882d1c6d0806000860f040134ce307864107020ddc9ae944f0c1e19049ad8078908f38240008859009e14240ef807b0eb61e8c2f888472ad20fec699962d2985211e02781df00f61d6c3d1807900ce20be70593d31bd91dc61fa92db03a51aae21f86aa80ab181441740239c12000401186151145008e3b880551c1200042848859000a38bc71984190046390c42386051b2220be0888d648ee3015470480010a121dc43b7885903de008c00288471b3a20b602681ef022201ec3ad88298f4639f23b7c00500f217c43b74771800a01e42f887710edf117c45185cb0cda03043b747719ce21064748476f88be12223b4c5ef28ed058630988a280ab0014998800180e61424704838106ee01540008e05083e1094a4e84031cda05840028023293e3a0499282af1b2a044469e93031c5d05861f385091c1206749b88de701a238bc08b8269050618046ca8e1f105a00a4942882281db071402080208003381402a80731c1200041f380ed004600ac014802726e20582076c00100aa03b43b7876907f639423b7c0ed28251da670484030a120014023806f00d24e44085807b1c5e52d46ca40ed800201542848e0907020ddc0ce877101da0014023806905521da422f85d31bce03440858269050601ec9b58e5710511da64178e3681db1dc400080551c121da40768e37009a1dba076c38106ee174c07682a88edf18043b7482f9b3a0444b13882e8edf1424704838106ee174cb1482a88ed31dc402a85090ede58b43b4804910522116088807a90531d6c3d193fd1a6d1e660888d9c8ee3000402a806f286601bc1c083770ede0abc981476f81aa1da634985510a8e14fc2a68da901da3aea278c04d1bd9058670f8daf0bf2248c14181ed06260942000c0551c1205840008023005600a4201819d01a20a0c70f40018a1238240ce800109e2042c0658de701921dc413482830fe21da483344f180021424704876f009e01ec3ae92fb09e21dc621f882889e31424027807b0eba13dc97d8e090152067406882690506208c2788e1e8edf1424704819d1d22117c6f3811701a2366413482830092388403d87991045000670486410a1200143b88001087e030c3b792fb105323ec201477180820014284826901821dbc27b88231bd51dbe3b7875d00f91dbe0ce8199009e01340248e331b320a9c07f4001808200fc0548509019e042c3b7875d00011dbe2848e0909ee1dbc6d78e1f0bca075433682fd0bee3a123b7d2fb1c1213c46d994451d4a17dc33644f18a12013c2ff807b26da1d6c9b084f108091da63a6882282c301540b0810b1c1215442a3853f0a9a04443498da91d76379c002875482c301540b087690152142402785ff26da01ec3ae875b25f64d84202869309e23a02355c26901a113c62c085e307ea10c4a4a440388be39c20b0c02b282503b608b875481030a0c068405580f2015403380811a6e142403c805500ce02044228dd701da05840128d7e82c301e402381df0a1201ec3ad87a327fa0a5c03c80470a1218040ef807b0eb61e8c0fc93610eba019406a8ea11bc20f849b684050b02137c0b094b91d0103b603c804703be35e471e8ed7004a353a040c8451bae0154704864100f201940338845008e077c28480ed010235bc7198dd3004a01ec3ad87a327fa4efc14895931d51020628481df00f2011c422805500ce0194704864101da100c7468080880717fc06a8509004a01ec9b6875d0eb61e8c9b084031b924dcc9fe44038bfe10142c083e11c12190433a85091052137c20193fd27ba0a440b0959329723a22201c6751c12392498d40ed9d3235e471e8ddd004a1834415807b1dba1d6ca5b9592810335e46b18d691b0a107c4154055908a015474c8d990a1235bc7048dcf09e21d6c3d1937f1c661dc43b4405581da211403c804703be142402a841f0bfe0204201802500f64db43ae875b25f64d843b786ab0d26369a355c06b1b1219d4355476f80f201ac70484770d561dc46f046ab8bfe011c20284d310521aac0f78e491c124c6c74046ab83de392470485f9000a00541be854d0bc60fd41fb843f094e34e43b7823703d60c546a586ab1da63bb26a5c8651ab534e67248e090dee39323b7d31b1cc5100e2ff841f0a12)) (q (ReplayFast.packedGroup 6 0x389e16d944506ae0d647134fada02e04447d64eb3873a3acaa55c86d0e25527e0db806524dd387670e8284a93b218492f8d4aa92f0e94a4ac73107ad1e2e3c5870ca91b1b1418e54898dae3642a40c37b0509511616d9444a8ef1cd486a54598d02439aa22c3a507a2510e1638c30a86304f418d54298c221b8207fc05d0122001c07f541382aa148c0c85403894a154a9fec585077e352c0b293b8a7d34fa4114821d20c14fa679182111e414f369e6821f043a3cba9e6d07d046a3c8a930cb5716e22ad41da9260a77f1cc41ea53b1a19a433c34790caa7531b5c8775399877649829b6c2db19f64db41aa82d917354e4601c8284a6db4db416d8cfb25a22e6c15f8c5ca6ff0f0c1e8537d855e50c4154537180c24faa9b6d36d1a3b2cc466886d71b22037468e536d85b633ec1e1925aa4c319ec712926124e94dae2c18d94a6b70e4438753578da2357a9a3c67b0d1243a29a2c0a925550a7614e8726a2e345c40d2533b8b0e313a992cb910dae161c394531782de0642983c15506414b8e1d39538a5474f8441452a1a54e4d12947c15b0319211e9cc884702a20c6a93cc38f105149a62c39504a4c72dc493f8b90a2f30174032818ea2ef060c0db51718a561ca289fcddd10f543c626885069ba72b2498f8dd29dbb37b45fc4ec18a7215242344ebb839638f2750c3b31d413ade93a927925493ace2b48711253e20b2756d26b0f0215a441687110152192ca354ea98a6e557a752c70904c20e1a712c58b1c493a86430886d1d33351c6ee428f82da0a3a74ac05d01213a460b49548853b0d9414e83389d1b15a41ce8e7d0345395e07e8e569d1307840a883209d0b44fc82c832b22e13a0606e8cec9cfb4a7c9454e79a4de027470d4e718d8a0c7a717cafd1986162457e8e2f035d06ae93481aa9cdb0d441a38b709ba72b246e98bf89cc705d40db4e5d86f60db418e4e5781f60082728c14b0041393618e831f1c93010c0f44e43925e24c42ee4e418caa2fc271ec2e7004138deac38cec9c670aac71482ae9c5f330c06e8afc9ba70ec46e94e2980ce4faa713cc31057e2dfa712c0db035d388e2e285c10dc90a3614683229c430e1c94982610bb9379e1d28de69c3f20a45c64e1d84be040a70dc1b724de01940814e0589164322700c847252d37e603082029be309741d2800125420a126f6c0dd0b1206ba6f3c28706130c241c34de184c219226eec7e30795375e1d881ae9ba703740d74dcf82ca16140d64dc98ca6569a6e3c155099936ee2b495e09b674a642b4929f2bc10a361bd828c9b5f09741434dad844a53026d4c3b92a95369e01994ae8f7b105c3de41f3809a07ca6d1c57b2bd1367e0268e269b3b0e4cac44d998ade55826cac3bd2acd24162bc89048b7317b42dc447388e63aca6c9c027166936462c5926288d7109c2354d8f806a51626c5c053288512661f2849885cb070c172425b8382096a39fc1c10e7d1d1e0e087469acf0e646b34d5f8b16357a6a5c3b91a9520b61ce882c9b13018c9c34d85806e52226bfc05b29850cc62f883309af300d4a224d7784364dfa6bac3c310b935ce8bc86e90de21bbc8bb47f78bf21fda6b7c3a32b5135ae1e195f29ad315642cd4d678ace582a6b2c58f0a4e16c26b1c56707964ab4b054d5f877e1ca26adc39d0ad21e0493581a32a624a2a6a7c3a702aa1b0c18f4d4b8b06539a6a3c58b24ce497c0d6832f0e5120a62b388289a8315f42cc4d3d9062166269cc5791a6f15742cc4d339aee35d42a94d2da68e06b2692c37506d20a1a358c095005a1ac2691c57f0b364d04418867524ce4e8c06a81ae977f0ee49714b4f8b3228fe99e8728920b143c95148598862157c29a484786f60dac0ec8286905f0e44a7d482d8ad20692390c6670e4120a605881a489bb13743ba47f780820a0c0f647bd8056178c2ff807d0eba1d6c97d936107ee144c9fa4799807e4fa23b8c04d27f90a062fc828103d11dbe01b85ef07ed03b60cd819d01d913d627a86e28eab17dc9e646ab8e2a18162d687308b730bf40ea45518cf23072284c35b049513c66fa8e01082a37e2201c5ef09e10006201800100c6580c6924023818a19a2000c0011a5a008c6fe44739d22105c7384081a51e28fa011d6030a12008c704838106ee11cc040807900c20174154855100ba362a2a8c06126aa37b45a78295010a28fa284c0231c0913c601b8770804738242f895691c1217c49ac850907020ddc155802308060174b1684f10b7215440ef838106de288c5078247050916e60ef836f06ee09a431a808504922412278c023000a100c0ce84f104d2154406444f19c12008c0028047080611cc2788551810a18d2278c5091c120674064828320ce39c410088290f2d11ce08d8de6880700046964201806e17bc0e940238002382403c802300721dbc6a040239c1217c470e862c8003008c0008d228103042c6f381de800338240b080008047382400085f11a62382400080230806020410085091cda13c403c81df008e01ec3ad87a308e6151c100853f0aa2153470480010046100c73684f11ade02040ef850900f2011c03d875d09ee351c711875b0f4617c46998ea127a64cec71944f18a1238240ce845f1bce045c068810b1b320a0c02484f11c41100e10084031bf113c6014807b0eba4bec0ce936b0d565222201c4030046) (q (ReplayFast.packedGroup 6 0x4a564238c7919f60e5495996a710c221ac679925f24a64dac414929519ee339409e849b0a464c2ab53d67b253e545a6eec39d10e621ecaf48ddcad4b07140e3824ca5af215c42383a12d4a2d8c5ab8395077a4b5c5cd8b7105c20d0c14e877f2502387c439866725721d9412a9666a5af211cb528b6316e20b841ca8b5725660d0c96b56a590ae5a8e1d08dba8f07051c3c1567d8cf619e462754d38072032a96bc29d10c1374e1e183a107ad0a7636b829c90af0b4c96b885729a62f6c4238bbd072a374c93387dd2c4b0eccb4054d3878a2f6c1d98847177a0e545e6962505c21b5c1e587dd24be1f2c3e8967d29a60ce2b47c7dd2d1b497caa355518dae554242bc2d310ae4b5c5a2968387464aba76ec3e11db959e61a68b0aaaa30ee41a182e10b16357c6c895a310ea035412a87cd2aa20aa2aafc5672b0d4b5e96b82d32abd1a76369869d10e6357ab2ac1470d6e0c0aab3c6130bb94b5e96b9566aa631ab4b4653c1868e31aa9bfc5730d954b5ea988857074636ee1ad937e9a3b0ef41dc8c2290af215c6dd8d1c9dbb016c9e08d7e9b7736ec42b8ac9179a211c5de83b725ae1e3476e4dbb90ae36ecb41968e90af215cb3c9655180d59e642b88472cf231e41678bbcacf30e74b3c96a187665a7e96b87df2d030d341e55625979a0cfc5ed55e9873a5a02a5ac49f093a0bb242bd625108e215c1ad94b4a9a7095433a94d2a96b334436b8c9d068657a29d7c03f275d215ea5a8847177a2f3435a83431ad6300c36c88570a2e2f9ab4ec3b90dba4e746a55673827e050c3a554b5908e59cc63594b519215896b128b44ad2b17e4b4a569b84ba4b14143969980825a5e2fa81eaad2b00f40f55693a5662bbab48c25d253621cc3c68eb6ad1f211c5de8aef1b760efc3bf92671bda3242b46c1cd06015a2e3c4886d25d95a2695992dd2a8d5a1e2fa8288ad0b192c23256838f1221b495956818f0249ac94a82f9251559feb1392b2acfb2fe42c3872cac4b2e6c4238b630d6a5892b3dc3950ac6051c0d1553f8ad2051ca9f5679ace62f6ab3bc7df2ceb0eb41e5529b873a15a43c0926b25353ade1df8eb6a92f525c94f8dc89b9f0edc6e756738d6a39f2b38c5c10d8d59be2b4966daa025572b35c781034559a62f986c6869759a4635834b195159a61a0834518f11e0e3c18302a95715a41ce94ab1059599e14582872ccb0104a3956458a86118aa5bc6d7296d564e33c85870daa497c3924847908e564cb22558bab161f72ac9c8472b260d54b115663aaba2c92b30c3b3255139361d38e4d0e450abe15482af26f73a749bd565f855e0aac033938e819b003c00280cc9a8f0ee46a3877eacbb162c1df81acacb70e9c36185730e4559661df8d46a54b0efc95256578c520d246d45655859e33eab29c157261559462b884690a92133ab27c67913b952d66dd94b50efd5936b1e803d0635592e2f986c50b9a18baac9d5932c930e7c9c45647843e3d5ab22c2db05a62f6ab21c3b30b0e0f2c92a94e4ac8319d406a82acac7f17dc335563d863656c40f4563ba5522c92b1cc5f90cd558de0ff82acac6b1b74396536f8e124dbab19c5cb0cd558c692f96310cea49d2b18c3b724ce497c952962901aa1f4412a82aeac5f20ec156562dac3a01ac154562b876e37b2b14c3b90b16357c19981acac4f52d443056259cfa2e6ab11c2d905a62d12b0ec2af04120aa299ac5712669586e7978f23042a3c82b0bc005020558563c095e0ac271a7c52786c4ac1f126c267560d8dae4262b05c81f09cd580e2518552939b27344e78020a96356c4a58831aabd342646b586e2ab630c6c2fd831e9c9b0c742fc8e4cab5321e439655a7849a094c0309314ab4b0efc6f65593858e211c1698baaa983530456e558ba4be357aac4c87325010a761da925f0f960a743e8556ba5224a2aab3c2db17b60ae461855618c3a1b82941c67b2505557e56493991755553636c84910a2605942744e7d9cfa36eaaa5c3c324b152ae3c494aaaa9314dc26455398a9614f426453cda79a3c9483a8221212154c6a9882b9057e2d12a98cb5705962eaaa73c58719d9389e25185029c0b1ce44084df1a55a0f2a423d4e703b237c471382db06b2381495c832119ca04f40aa85670162510c6798785100a211c325844f07da336a702ce270216211c33387151c09211e4238e27074a1c846f887389a5b16146964847a9ce042c1ac81d9074a211aa91c73925f9545637e84b30e0153fe2c394feaa0f02a4a835505a4d233b2a81c05d00c20aa2a73cdf1264b0b6c16c8b7ea4c30d2436b90990dc2184430f9091043641d26f8c3a51c4e37c41aa83d106aa0e941b983752a720f626f8ce270e0a4984a6183c104ba379c32586671be202a416c8b71171a0ee45c89325086221cc2b395149bcf1c141d28de7050e14fc18a8722a9870b641638b56a5030ed49405261a5a20e949bf92609d4b3a9434254c1820e313a930c2d924c1510e05881a09c4f0b6c713944307820f14740cb0b19521b5c7408d90a92f0e74414544385b61d1ca21536d873a4a523a3c3572b611d163a38744a02f19e46764e2785b6525c713936d202e0ee4654501799da405c95453b9877e162c9dc9274a97f19e487454b99f3e089c7a354b78daa3332a5ac3b92b1552be20b8f70a88b3d5c10d8f9ea02f21cc756c39d1d59) (ReplayFast.packedGroup 6 0x147466c56f581860082b79c5f906cd51961739464ad8f044479544c393ea0b24b6b44bf898612fa710c3a51c41541eb639506ade3071c12556ef8f02359a7dbd1c923ee107c7bf4e518076394277ec111021e3bf2086cfe1021a3edaa29c18502fe514a086c10d1e555bb6031803d01215bae98981acabc715fcaf181ac861f00f474a4309861e0c22b74cbc12be22972b73c18f06260652b72cfb702263caa191c37b06da0c8ab71c5cd09495b46173814b02752a861678aa0ad8b373c52e56c3ad8a5b0a71ed2931c7a0e1ab65c0630245420614c8295210129f628c851d14f95b0eb6596c32da22ce2b65cba1169a0b2c51e514185320a548a056c5ad965b12b70c5cd0b821b12a46c1c50396176c2e4948cadbf20bc1c892b0adbb15fc0d756db8afe0ec4b6cc59b262606bab6bcaa9157a0b2c4fe56d5843635fab69c3ad067154be28e851919ad0ed61da952eada30ad415c8a12abcb15fc1d895e4ad9f0c7c34f8e71ab6239c2b66c8070b395b16b628a230592283ab65c2cf05860b5459956c9871a0e4451b56c797020e6c59c56c5856e0af450656c3857e0ad4514550796f653ec5c042ff872a1e043e18765034e541c17f56c1802200140ac56bf8b0a05940d856bd811e048aa96c3412a595aee15d8b569a3b566c364846496770e743c0926b105a2cec0548d1c9d031adc74056b99b2a4b746e456b7a5ba1c42826c6ad20995ad6170926288d71dc49bc846a9a3f17ec3634c97992e347c64e4c978d6a325ab59c5f903d90d2e1a58b7116c60cfc5bf5617800e585ab58c007000a0402b57c2ed070d5ab6316824c8d4f04d435382eca34f161c06f91a6a9bb0e542b194dcad43080c6fc806b03195a7e36b8b70aa8b15cc26352ada55a5512b4ed49d25315a4e0b2969cad2305c402e8194acf30d041de952c9cc7164473154c38c6a437aa60c3a107825a42992d4c101f703ec99254c1a98203eca9b94c2acc70e54aa85635842a3e0294ac3b9252938961de8e248f231e44a934c978d66325ab11c67917f15306b1180fb841a03ea9e0c38b06054ea660a833f18454dfe1c88710a59317b40e952ad872e5412951d2f90d3e59c2948c4a302760dfc2a946a58c3a1a92931c25707261d928d3c6812a4d1c4e1cb8712a09b04f41814fd3a5d619049cd4e419c82345c32b8c069c83194c720472187521c82063c1db018d3eb69518dec9f170ea41c34ec7872a5a7a742c5f90cd13a061ca87832cf538be00b80110205199632586649a3f1adc68f4d1d8c960a22351c6a30d8d215e1ce9496818f031c14242eb8d52128c17640fb9a3a03ec42b82ea9c3f4ab4b124857908e2d8c1ca885704ba1f1c70f877f24be498a3e3c3a90cce599c95c4665acce1c72175c0fb1736211c5b1839505d65a845bf42eb90ae530468e40fb9a3a215c423963501f60bac4d58e810cca2bbc635838f1d0a59d2332c3b307160f2c3ee87df0f02497c93388290cca37b4b318e2e8ccb0ea412e8b1d0cce4ae46d7828b0d5a073405487c685d758d407d88470cca0efc4d582eb193a31e4635839d07963a1692a955c85d7211c4d58665077e3a141c583cb0fba1f7c933925f0f02357c36b82ea9d0b33ecb378ca8935726ac9e08c7893570d341a18ca88ccb2bbc585967916620e541d983cb25225a4a175cafd05d6043c952464987664b22175c82d19a103ee42b963501f60ea439b82af8216123486440fdabe61b8a07dc8571a3a097407d92c5078a0664b1a873901fa1c14333865d070e413442396ad04ba0a140ed81c5078a06640858e572d66122c17581351fa60abc0898e8504863e2a07ec8571a3a097407d92c5078a5abc42388571a3a58d439c825d01f60a140ed81c501fa0f140cc8e5705d60abcb5a92d4855f07740e2810b047219242458fd302263e2a07dc1991a3a0f1442b825d01f61c141c39635108e1ce4390937f0cba198c3fb904d03320f14382838702164e4c24582af007e419c81e91a70e3e485425a85732d6103eeb1a8d1d078a215c12e80fb1b5e5abc6d7884701fa06641e287351356097476396b30cca031c32f8e5705d619242ee92d50c2e4ea207dc8571a3a58d439a83c504ba03ec98682a9047221bc51596b30dae3eb207dc85703b6211c68e9635021606641e289ab01fa097407d8e5725aa0bacb5aca2b2c6a1cd49d496b385b632a2826d30d209a0aa2b58c2fd192d5abe98682a90c8241360ff868281fb25a44d789f1131a0e541d9929b067e526a07dc0fd01f60f140cc825d03ba076c065802105d619224d5c2db13553b1e1e2819902164e4c245800903b63b1c8268dae8c9309740ff82a70bba197c32442eb8e0e0bac1c356ad8bb2007c1765171802e00240654eb7a4ce497c75b47c7872a2bf41dc82e106861b5c18087c10f8e497c9299170ac6b347442b94a787424aba157c6a3294e0abc0049392a6ff36bc38e92fd03ba1a8c9bf54c18e6254da99dc38b2c49347668e92d7858e530294ac5832c69347696b8857252a211c68e933b0586305299dc38b0586308c19f86d72cea1f7492f933b2af55416170829c9a3b0ea468e8847186231e4654839505c20d0c14e877f0f8220a4672866725721ab418081cd050e09549cf9504a52b4b5c42392952d5e5ab460a56afa5ae0b0c94ad29518615ab662e96ab871e5a82b54c5230995))))) (q (q (q (ReplayFast.packedGroup 6 0x3baa31fc6af0faa10cc31f95889df71c1c3828e689ce339e4b724e69862a347a630c70907060de430c94bb26b920ae1e982451c0d0f4e1e984c504a10f4e6e6882b098a0dc42a283790a9607142fa8de925c218447348efb0a0239841e98c610e0e0dc4382837f0a4605f47384efb9cc24ba465986d51df54ba636b8efa98c3318464f834318dd39a60e285f51bd239a2970c5f50c5943ce2c592e89d5f1b54732d0f3270537ce38386e09bd31c2438383e72acd378e30982509b9b398473546058e0a18149704dcb884a5262415c4c5041a15142a582511be637a430786130a1620ac7308efa90570e0c1bc82ab1b9a3994734882b2856372a415c32d105638b433d8de29ccb0e0c1bc82ab1c6a3a8c19682971c5b1b546104dcd87060de41558e2d1b9a3954732833709ca5e32734ce611d5e3a3c20c8d5c9bd3071426282510bea37cc38487070bba15142a583e70a1637a473494291ab23aac20c8e8aa853261419683371b9939a669a8e35083238c24c2c6d5130939861b883791c971c141e887329bd315142a583e70a1625dc4de86dd1cd2392c1958de89be71c1ca1444c5841a08e41218e612f025de46f994cd09895dfebc78eb0898b13142a2854b1d4f140c37144c588225dfc75384171ba238c472987070e0a1bdc37086e31d0e170426986c5277a13146d84ea7aefe1c1c3828e551c6a375437184d3277a36d437b86e11d4e170426286c4af1f1084739578d852e3082bc5cec30de23962bc1ce8b0de2394a6f9d781048637cc3788e14aef739ac3788efaaef35e0c20682432f06104cbc097792f06090c209977b2f015e0e1218e612f065e02bc4c4171bf55e1e74984171ce55de6bbc8e5aaf070604bc15785af0a3a5c2108e6eaf075e0cbc2c41b1c055e0e72a86fb1d2d3af63498ebcaf03091c703470d8d5a192c386577d8e124e12970c6f10dde396a730c2470472090c7038e611de71c247798693270a3992779c3e70e12153c38383850a8a14f40e28ef30d4a177430c92e0adab1bc474552e18d261bc47774ee58d263b92779c5f90bf61a5437b8ee69cc31c24779868905223984b6a92e12ef95b5637b86952daa3a7c75386fb1d2e3abc3558e92adab5b543d587f92706134c37b86950df61bc443290e31da23b0c77d86ab1de9398638487050d2a1d6472c8e6b1cc21cc43458668aeff17fc3008e34aefb1bc4725577b8df61bbc73457798de23b42779c6931cca1a5437b8ee51dd61bec7668ebd0d563bcabbbce9b1cf610646a445e18bc6178474357758c1a083c6c5928504015d3e1d1974eaee709dc0e957718b4e13b2bb7c6570caa2a32bb6d61b045a088483055a98b160ef49a586810f2656a2ba6c3b30ab65d32bb5c5190aae3502bb4c67b26815d9e1cd86550b7959d61a39674accb163c1e181b690c700ac2f383f68bdb17bc43141d7806617b40eb5297862a5992752c3a5252e3a92a0cd4191efa466421191dea83350647ca84192365506620a841d1edd0096012821928314da60149368aecb013410c807aa70718349c152db806e4b6a83ac2f72345418e831907504263c92bb1c87324d639d2bb0c50f1a715d7e2b584c6aebb15fc2cd933d1abd5d6e2a4853b098d5d662c69534947f15f451f57578ae2131a431c86307f1081e0308206aeab03141445753806e521c96dd2db07f15d4632b8b469cc70f0c731574f8e5e1c7a936c56b0a4249b2146c3a503b20a32b42c5690b2e4bd4945560990661e04935882d1cea02a4b425415ac1219a43849414a7c34f840d6574d872235045a78833107a49ac3f1935b0dda0f2aba5c5950e715d26309840a8d7f167422996248cc3198435f8722ad030e2cb4057478e721c829cfc257273e3652ba2c5790a2a1662ba1c395034513ae36a84eaa9530ef45a74205840a080c2e094a8ae8307940f380050b824faaaa6c5852a99510e2b394428f7b013c3de56bf876e5afa748c14d1d2149a61de92689acb15ac6b245b9806616e2b9fc3810002192c1b7828aae7b00a4833409b80b6026a691c3bf1a4516ee02885baa9df0ee4a7755a38772568a3cac3bf0f2916f62ad85bcaa670ecca99573b8772305a6f8c38f1be15ce61de88c8ae6f15f499fd33f0b315cd68a08ff5052e402ab99c39b0e1d5cc61cc81a4ae5f003c00280d0a87b071ca1e572dabfe2f026f8cdf1034951960a594648cb34a7c32c572b8f0220b405483a505160dec6ad5729878e0e1ab93c06d26115c96007800501915baeb75859a8c4318842ee4faf8afe57aa782c8330b353bf677e8f0502263ebaa1fd43f0a015b1eb638fe0ae4708b41099138ae1346a47b297091f195c861d38722947f28fc2cd571f8afa55eab8ecb47059e2882b8dc37306d20c72b86c1c52e195c661d99340ae2f11244da49fbabfe27eab8ac49f02ed5c4e212919a9ac70e646b1571187d617642e786e10a155c3e05496d7871e06928d4d6d7235210648ea570d83920a1ab85d6d71eca5c2620b8f72adaf107c212918c954315642ab8c4289875b5c55082d509852a8655089f2ae0f192c0005465894651927e7c27704ea3f3ab82d08d218208d4795570382b6140ab80c55b0aae33d2b7fc8ef059e24025a7c57d169d500e173837f05d2500ab7ec38f12555bee0ad95e2ade30714b7856f9adf2223415b8888adf30b3c1618910adef) (ReplayFast.packedGroup 6 0x1f9c9b08df30c3e16fc71f462186a6049c01387071cee3b4477d8ecf0c4236e452786048c431c1c41d8e3b1af21f9c9b085bfa706134c371441197162e1435c8b5e881b3b3c11bc5fb046d0d4e2088353081a1ba40f185be881b1034208435383f63b8436883531df65dea308cef71d1e18fc6e146058086523a2dfcefb1d9d10460fd8ecb03c63b82206c6d10c0a5dea1a9cee10dd23bda159c21d271508de01387070e0a5284a9c86c4843f1c243828668824f049c0fdc0270c69078e2d687050e61049e70381fb024e06ee6fd841f1a5d049e0fd8027007a049c0dd969703c63a6cbc2806100be375471a805d1b3615141bc80830316087c72a41e3804e06ec01e9697024e017402f80611bee0de41c182a9082e10546d28e3f1d960a540c5823683770de4093805d0a8a017c0dd8061002a07ec38483830e0e071404181e31b3638d46ea82b31d3617d42ee82a90c220a547558337183a28ec06e8ace8567049c02f81fb1baa018471a805d1b36020c013854506f2087c72a818b0565087e0dd821f0656284455380dd16d5078e093808305de0de402e805f00c2009c1c181e3082e1034718821f1ba2209c19587a914221f3c154835305862d2a206c2b30316394a159c1fb2f09078e093837900ba151402f806103f60e0c2a582a903c6381c308860f0a160de42a281bb1bde36347068ddb1b8908de6ef8e3f0f36397a0f1c3790706049c02e80610552020c00a80270e121c1c0e285dd03c64964b614127807a07ec013838306e2049c2e385cf03d207ac11b938705160accbc286311d963a6c20a8e7a8567173c11b837106fe188435593c31dc25e246fb423786e20dfc11b97870c424f0c75a41278a9e0e0c013803d0122049c159801703f60dc41bf81c5046e061c0c5840d2aca52c40f2440d804e00f40fd854f0706024409382b3046e062c0c3870906e214f4382837f08c61044b2695b10cd20a2a159d3870232029a093c027007a02440fd87090706153c38383710a8a0de429e837f0a9607140108127081a0acc9c3811908220bbc728813b02fe56c4b0e85dd2d425e142df8e971d9634cc73b8da11cb638ec30791410062025410b8609837e3b722dfc5bf1c6a35c46cd8e6f1b6a06fc02983df09621ac22dfc4151ada365c7188db11ca600b404a81bf052a085c76e42b383f608de7398eb1082a3a4a0fdc2b3046e009c01e80632dda0f9c1c1854f038a07ec6c48119014e0084208946527a11046013838306e207940f585f9051510360c08187027507ee0fd82b3046e1824bbf818b08225e0a159c1fb07a639ec0fd84270e0e39dc1598d831d150ace37886e91ca63bec743429f8dd23baa11bcd3b03f70f9c38483830a9e1c1c1c2854506f214f40e283df0c12178c21285bf06321a942ee85fd0c3208dc023806d00d2018c2048d2b0566349c69a8d591aa20cdc14f81bf184230740fd867f0db6503a11bc609084a07142df8319084218ec69a87070e120f9c2ee86190a8a14f42a783850d4a35646a28027081a34ac19b8d511a6a0e0c1bc82ab043608da31dc1c50e0e1c241f385dd0c3217f418c80270706153c1bf854b007a5bb40f4863b0302061c0c5813b00425594053811927a238e46ec8db71cb2134c10d93bc8c771a4c7664621830e062c18f45bf8c12108421285fb0bf217042f183df064a51bc023806d00de018c6958d351a8a35346aa8d270c0231846a8863b053e16fc4158d588b7f06fc34c83370b7e1eb40fd460987a6381a262c1bf05de0f7c1c1854f06fe152c08c811b1b4a35ec053805300423944093813b1b7a1ac40c084b11d950f4e0e285f51bd108de14b8b4a804f009c1e982370476071418c85fb1c0e361c7084027804e37ea18cc7090e0e0f9c3104027804e13141e982371cc23572013c3fb07a608ec26280272eee0c621f9c37106f216b41e886e686330f4c11d80270e0e0c642fe86090dc23b7a18cc3d3047608dc0138e5f009e083418c85fb1db639ec376802b1dbe3b9c26987f327e90c661e9823b046e009c72f804f0e0e39ec18c8edb0dda20ec76f431980560f4c11d820d0e121c1c3828d1f0d8a0764253807d0eba4bec43183f31daa10fc338402787a608dc6e692e907a608dc01383191cc23bda18cc04f041a1c1c38285fb1b961d7497d86c5094e39a2013d2e91d0e107c2ff804f041a009c9ae93f4804f1fec3b1807d297a1a540138d6d1cfe36c418c87f6a6bb134c1e98ee72da94ba61e982371b0d3b9e38394169b0f1bdc6e6482b8e0e360a1e9c3d31bdd1abe38395608c7f105c6bc43d3898a18fc41583d31aaa1ba43578d589b0718743d046af8e0e1a4c5158d5087a73bec1e9463f87a63bec415863f0d5e107c34a87ab0ec2013401287090e0a361c3748d8325d23b9a6c3c82b0c7e1abc20f804d0d2a1eac3b080250ff24e0c26986e30e121c148718d8725d30a0cb1c46af8c7e1eac3b0882b07a608343578efb009a372c741ce870dea39da734c5e3084a4f9a357c3d31df618fc3d58761009a20ac1068dcb1cde3a1c37484f51d1518fe026882b041a18fc212841f27a639bc6308e828c7f0f4c38387051cd220ac2f0820d009a4f4c3b882910d2a1abc37492e900560f7c3b882c70526083402693d30c0207e40df97650eba1d8497d88fb0c7e4f9a974c7071d1628ac74146af8d12)) (q (ReplayFast.packedGroup 6 0x31842f045ff87d20fac2d285ab0aa50be63f483e7217a105449090d4803f0f741f38c61003e4274851841f08363c9c85082f90b3a20cc935928b03161bdc84442f9803e0f9c84e83dd18c2428c20d90a1083e3c9c17c84970316023c844823112150be600f83e7213a0f7463090a30836428420f8f270e16061c80d82f90316422217cc2ef0b8e176417c86c72151007e1ee8c610bfe106420a84172182432c797818b2122007c054811b105a061c3c08789203e20cc436859d25160be424b401f87ba17fc20b8c61082a432c20c8f2f03164244385801f002a003400d8fbb00621ef434381870302407c82381290ed620cc2ce8497139a0bbcb538b6b13c51dae3cd95e90fda349a343c3dd18c217fc20b8fbb0e1617542e3868704d209e433590d68d0f0f742ff841718c2106479790c102323f943858fbb0f7a00c420a85d50b9e171c2ec88c50ed61fac69388331096167472189dd08ee436434b86870c96179ca3583f92d4e25a2693d26b0f364a2c2f583f88f7b17542e3843f089219a486b45ff87ba31841f390b3084a108479490b10bfe062c84545ff87ba0f9c63090b3084242c46fd93550e16171c1f485d90bfe1b1425f86f1217613cc3de45ff87ce31842ff90b29a3f4a14a434c618b9e171c3164b89884a52ba5b5c70b0b8e176436383e907d615c42678469027a192c3e7c7cf26d9196632c8d6693c307040e18764936b497c934495f8ad2532c73a4923909a1a5a490c7a91bfa37fc31d90c890fb0f140db483ba4d22772415c0b129c11fde35996848feb1c2c39847e9a13e42b42d285ab1bee37d495347bd8b9e176436f463b8b52168c95344b387660f2a24bc8b9108e25a2221c51513c10f7624b89bf07ba15a431d89b9088612cc41987bd0b351f3e94f8e7488870f7485087cf10661e049358443105a39d42b897168f9f125c2ce89be8c77125c4df83dd0c7642843cd88330b391e6e3c0926b26da12d4945463b892e14644df449787ba125c4dc86b307ba125c4dc870b0b8e1764945886b24a64db4362863b21a1125e1f5856b092e1324256c6ad027a3a3224bc3eb2ebd0f7625683dd1372134c38585cf0b8e176436286df0d661b5487543dd8a4e0f72221c3eb0f0249ac9b6928b027a1ab426743dd895a14343cd89b50f9e21f42b483e707ba007c00a800d003626fc2cc88330f0249ac9b6882d1ace4a2c73a813d005a02a422180ad12421ab432587750922125c35a895f02920a34b95946b0eee50f40c5818300b21cf2256c50d0f3626d43e78569137a14944df859910661e04935936d105a4a2c73a84430eea12b429189b88f9f1fa44de85250f9d1fa62c089b68f5316b470b87f48f371ea43cd87e911aa06643fa87ce8fd316244db479b8f3615b43e7c9bf0f7b15ec4db47a98ad21ef43d487e90fea26fc2cc96850f9e20cc2b88781137212d49b647f58b5a16842d38e19254d1fa629f87cf137e16b470b47cf8ad20fac2cc968510661ab43c0936d027a12d426789b88f531ea43dec5690f3615b44df96090b311ea63d489bf0f5b16b485647a98b3a5a1441986ad0f0249ac9b6882d1cea04f4054864b2ca21acc4dc479b87d21184231864b0dcf02a475944b3a4d61e04945936d0d5a04f425984cd13711b6e25a83f8865b17042e5866c83eb0cb414b81f48d4b012c0148e2a8cff126caa495348ce30e6c32a855b0e211916322904109b642ea322c4d909ae412231fc63b203612bc810463b896612c485442378bd208da2ffc6f72171178685f90c1083642ba262c56b0b5d10361ec83d107461cc21e9c22322d50d4e320939b0cd10c66314862717110a7e2b7974e846f09dc11181d283f71a2c2d84127873a4ac473a40278c76103434a8237053e39bc74f8027063234fcb798269124635c401881fb1d36049c1a9843f11f61fac3b588c51b3604641874319804e248c6b8803103f63a6c093870902261a4c751835326ee10fc71a88fb0fd25d9214fc127004e1c2438381c507ce0f4c14f8e7b1daa248c2fc8d7b063217740188e3f0bfa186476c82970b7e352401e80632dda13140f545bf8432044c0269482853f1c249c2829e870b086c6f7429f87ce1c242a783850a8a14f40e28ee50d2617e43528ef31dde3bec14f440d846e3a4c1e98eb5081a08dc74983d31d6a0f9c384854f070a151429e81c50bf61a9477d978a881b3afc37486f51d8620ac75843f38e120e0c1bc86830d12186c15443538e121c1474242379bfe0d4c28682370c760d4c2868e8306a614342a5853d098e18ec1f98127004e1ef42068b85095e12c46aa81851b811036206863a87e707ec1f98e7b06a61434093853d0e0a152c11b84c71db6571c37c84af0dd6320472f8edf062616fa1f9c3f306a6143438386f50dde08dc6aa8ef5044220ec72343f386a6143411b81fb1c0e0d4c09385ff0bc20fcc743863f0c8a37940bf840d87e610341a9463f824e1fd497d8d8f1b820614206c6fb1ccd0fce37a835386a6103431d83f30dee396a1f9c63b081a0d4c1f9863e88db11b43d943f386a60fca31fc6f71cd518ee0fd8e068c43013ca10440d881a18460f18e1886a7188477d835303c63bda1a9c3530c223852318c7071075184638386e10c42078c30f8e4f0c423bec09381fb03c606242df86e309a64e0c3fa92fb0c2116fe73d8dbd1af2) (q (ReplayFast.packedGroup 6 0x6c4c692d50c76222c2398d48803717fc3d485ad002a006c08489ee8f5317fc00a801b0f52169c44b89352a6e374c08483d913df062c09149358f5215bc49a85fe912f1ea42b6801b001a032c2b785ff0b4e365c2e780150bb2006ca9b810326a21b8444b86d7242d1ea63d4858d0b9e176436f898521dd1ea62d987a91ade192c38285ff0b42000495347a98bfe1ea42e785d90b66163436f89ee9b2f173c2ec85ff0a4a1b7c2ea85c70cd60f74492898521c5361e33d8679129134ce112820f044e3d3a630c01500f24a9c1b88383004e0a124f8d2752e721caa26ec4dd08f127ae1dc934093a73dbc4e98f7c88c303e423049e3ad6e49d24e9c4171f3d24d62ea85c70cd615b42d3920b124b249449a865713a51d7e3af8000930b1b5c4c249cf804e0a1a4dfc3bf2e6d068609e80a9034106ee0dd9776935f0e6413c81a4931b009c1c18371050d1fb63f689a892d331848564955803e25523f6c7ed1329254620f8f6292630ff423c445388a60f2a485d6ef106523a61d492fc87a7089c1e948b98af615fc46f483ba23a083c8a744b987ce16440b79710892f158c35b84b887d3068c3c087df09650bfe17f89af003e27c41c7849707d220ec3ef87810346067c2aa85670152273c234866705a224c241dd67513190bfe4f1883b13e20e8c4f589510cf60b1c16088b9121636344e7856713d625441de89bf12d2125c6dd88e9131a49d4170834305fe21ca4f1c9eb13c6254241dc9bf12d215a44f5895125da218492f883a93d7171c00689bf13d607ac48585cf002a17644c693eb0dc21b5c3178629228a083c88a49eb937e26341e085cf0bb21b8436b835b07a20e8c6d049bf873e26fc4858355271226fc48587eb137e242c699839f06aa0f441ba837312a24b8c4f1c2bb126126fe10685cf0b8e18bc31485d50b9e593c34190d88fd70d541ec44cf876636da1f5c3eb0d8615cc2674497892e365c4d787eb137e278c1f38db9068e26324f1c5cf0b8e023c4df890b0c6618ac1a890908fd7361c0c585cf0b8e0f9c3f5896906b2242c4f189be8fd7361c0c589bf0fd6148c4f549e38c6618ac85190b308323cba3f5c2ef0b8e17644f144979b0e171c2ec87eb0316125c17789bf13d6148c4f1c9e30d961adc6de49eb931a173c1f385d913d61b9436c8f372156106485d4dbd87ce3cd46de90b88fd7125c6cb89af1b0e0f9c1a6908b028e278c29189bf0fd627aa6dec419215136e679290890832422a6dbc38b2d1e58926dac2e106865a4a6d8c6d7069207c48914da58daa4b646af4d9ba1ea08647a24d979b2e22e49928d9b0e6136864f885c70bb225a436386b5068646226cdcd9b1b2e22e46c3813d131a36844f1814712d20d5c163964912a136861f585232cb615cc26789bf13d625a435686270b060d0c6d44d9b9b2e22e499283a3027a0fac38b8715099e278c0a3896906ae0c7c1b9840c9b2f365c4e785cf0baa366c4f1814712d256ac4a886850cf6171c2e789bf0c5a0fb431391b69b3717642e385cf1b0e148c4df862d13d61b7c31386d521b9365e00f89f10bb2171c2e78d8707ce365c4b4814713c6148c4df862d13d6189c36f86d50fd647926cbcd8d126256ac15d89509b1b0fa433380c524f5361e08089be9b0713343638d7b87d635c62b984c8932355cc4c84c6187ce42f4630841721bd35b66b392f70b3935761de97369ab3056c36885069aab4fa48314d518f1221624f7c01f13de1b54863445b8ade1c141f483eb08b535362c68500936f497cb30445b8332116a2ffc1010baa173c6a68705136e1a0c33c8d5121d2382c2ff4d51820226dc33c85d50b9e1a0c8624d4d82023522492c6530caa24926a4c01f1385351632290449a7f16342814d3b878652b22dbc3a10b6d19b622f866c9a6b0f049b24101820234ec20d8d350b9e171c31690a29a7734d41f3909c9a6b040420a842107ce31848594d33803e27c2697c5e92ee5349e13a94aa820334cc0808c611a4d040663081009a5709dc100479b84ee5dd2080cd331a56040490c8e9d0d22486a22dc58f0aa5087e1e295f282031e6c32580010202046c22f821e8203040469d85d50b9e3184341921a820334ec6998d2f041a1e6c33a81010232432c1238241055a116c8008fb11fe23fd48df805b2261116e33a847722822522080c3e91a6a116c1f5864b000234fc2a98101091934fe2ea85c70e0a0dc41c18027050a19aa080cfb9003600542c781011a663f8c0878477115534ee6958d329a6b34ec3258001043f171c10f8d349a7734cc697879b1a7642848348417048e432a69dcd331a561e6c2ea85c70cda046469782691a66432c8508fe304825dd483d4d35891e17fca8f4d3387ce42c2697c3e72162173c2e38633219634ae20b90a09a4f466c20b91f68f370f9c3cd8c6116d746a420e84270846463a4eec41508363d9a3f6c3fd133d17b601b85ec8fd70ff44ee47e987d655123cdc3e70b9e171c3cd970b0c5a3e323cdc5c70b9e0f9c3f484150f351fa62e385cf1eca0f9c7b0841b0c5a3d9a3dec4211ee91e6e210862d1ee91dae85090b108323cb2343c57f076e5baa278c731219111861e2926e87bb15b423042f987ce0be200fc3e707ba007c17cc7e90d0e0be449084f08d0f0f9c6fd841718c2381a17cc2f907d20fac2ff86870b4616a42a9468787ce) (ReplayFast.packedGroup 6 0x3401047eda6521fa62e5843c8fc31cc4992470982323a5235fc6bf1e52105479346bf8846107484e46af973a2edc0758ab88c6326d44304617a99a140a2ecc5450a961abc753453d8a7a1c142a58463899219ca201cbb9016e321a0f1c3791c32078c1b88e4a87e717c433543858c2a09049b841e383c617647034353809a4da20f1c1e32efa1a4c70641e3870a38641a981e32f090e161f984031bf637bc36b83f3070a3aba201ce151be61a4c30b8e0c87e738641a9863103c638543778e0286ff52ec09143538bb2381c35f802720ce089c75e8e73004e419c384870506fe350c212835304d219bc7e9963f087e0a4475f8d850fce1e8c3b883f286a710940139067006e1c243828403104610fc3cb83530cd21e8c14885f70ee23afc1f9c6e90fc10dfe1f9870906f21c14344837f0b92581c9758669297609a421f978708050fce01383830a9e0dc429e870508c6354a1bfc7e907e6003401c837f0a960274a2947e980ba0fca35fceb90d2a1afa3f0cec30c6238e235fc5d91d6917fe35b81d48bb3386431a870506b61cca2e7c6790cf63132263c67b0cf230da259d5c72a3a3212255c38f0aba3ebc0d2447f893614842634477801a0a2c143809d2645110e1bd836d06350fae00680bd2de90f9e00685f91da503b600680ed00f10bfe68585131a0d04060808f2f043241f2080c23304363c8a00fc3610795003625982ff003e00341f388b908fe0fac286810111aa146445389b90efe17fc2218429827a493a1f5c5d907d6003425982ff0b9e17fc2ae95e50766007c45c8599107a1f8c41b87ff10661e04418925f2e6e1b5c4bb88f112f6493c00d847108ee1bc43d984ab085117fe23f852302aa04046bd8d488bb300341d984b305fe15745a745cf8dae256425982ff0b9e00321f5c47f001a0ecc25982ff003e2354080852311c6155c1f58b4e8b9f0e2c35f447f801a12cc17f801f11722614abd8879100e11fc69c84b30a2a0bfa23fc4b305fe00341d989bd0a3a2d3c259897e87d7007c36b88ce83771394858401f8376007c17f85270bfd007e00f855d08fe3504418925f1322003423f855d037635044198781249e04f41c78d7b07d6148c2e786bf12c5173e3828199037615cc9538577001a11fc2ae84b99a8220c492f957c88ff143408081bb033200341c785151a921c142b987e91af64a9c361813d0b22258c70f924e88b71f8c17cc38f2ce906ee17c82ff0aba12e400683b30376249217cc01f08b60be44e140158daa54ca006c00d132a0404286847f05fe149429389a91346160c36a8491002a234c6af887525de1fb42734015801a2654080847f05fe14944d486d50b9e176436f80151d3a0f9ca6d893d133e1fb434091f088ff1654006847f132911b62c184910aae165c418925f10321c9423684e6802b1f8400a82fe8fc3003417c8994802b003444f855d0afa166c418925f1156234c25c89a9002a1f82455c00d0afa15742cd883124ce22aa459c3b11b4518ee862863b215d22aead2899e914f499c92f859f1ab255ea447d5e505325cda3d4d5fb1b29171e2c88460896724842ff447f8e7225a200dc38f096500560068679133d00364e7801b05fe171c45c859b1062497c0068015003e23b46ca8d2312a900564e7801b05fe171c45c859b1062202492f8015001a3a746c687a911b6365446493a301aa11fc46f47a9939e006c17f85c71172166c41887a9139e006c17f8d2300191ea692f8d8713e1171e1e1800d07420f441ad801500360bfc2be855d0b3620c492f8d951d3a173c2e3862f0f52252447b86790c524362441c7311ba5005600d82ff002a220c4538559001a3a742be859b1062497c4048d95111e4e8c06a847f1155220e00a888300360bfc2ae8199003e22fc3828575254e15f42c8859b115622ccac988309107006c00a88ab05fe2d4c4414db78aba365a6d0c57d1b2931863af8386802b003474e8c61002a360a630cc61001a0e8400d82ff1b7615746d088c9108225226d0c01b05fe365e1de9768802b00341d08e9d0b9e00541e0825d255e38ca00ac5cf002a4c526c1c3c125a9318616382d911ed27be28c95fe939f006c4bfc55d05fd244e2be859a91ff165c99e87e091e355cc4bf4887ac2a20ca428c8510447088c113820f2241110e2e385d91b0506ee28c8442801b173c2e381bb0c5e00340f488ff002a4fac9af88f105a6221a445c3bd273d06ee0dd888b11fe006c17f83ab0aba244cbb4888e91170d6c1e883a31115244e2be859b106220cc92f87812bee365448941bbad0606ea49ac57f2be124964c28b4e91ff23fc445c88b037706eca6b48ff91160d6c04785cf0b8e00541d192af262a18b4128488b80360bfc445857d2ae621e440388978aba166a445c5cf002a4fac2e3862f001a07a49af88fe8f533a742e780f9266e528c156463b88ee3f822eac8331a8111ce349920687bb15f4af841bb8e62006e2ea85c70bfe1ea439785a90b4616b400d866b07ba24947048eb9254d006e00d83a10bfe1ea42d685a30b521cbc239864b00024a9c73085ff0316173c2e383e70c5a06ec6a4447398c20f749f28473254d006e1d085ff0f52168c2d4872f0baa171c63080c50cd211cc31d819906ee006c1e844738706273a00dc7a9079a1cbc2ea85c70bfe16a42d18c61018a19a42d68e9d07ce)))) (q (q (ReplayFast.packedGroup 6 0x934b1082aa929f12146e0493392660b2448648f98396071447c42758bb6174436f83b304ea006c3ee925f129d09d61d981c5068e263c4c086d52a8e35ec439891b0f0241c413a882c929f551c4c0927f13ad22b645d94f91159252e39994d4926f1f74933925f107524be1078227228523e618d8155291909e66a08fbd04f223e2493c3ad075e18cc1f9893891f309dc7d948c18ab64d6a448d56b079520ee952964124e91f0628c88de8d1b49acae1463387620eb446645558ab61662284c13d24d90fce0e381c9078a376a1a0c38b071a245a18ec57d0e550c06316824e856b042c0e381c92df20b3c15589170cea249c1c5858707664b04b12426b84d60b6c168888884d7226c169891e849b093448882d11275093615d82c5123d01e6135835700f2176c2e886e1056a0f040e3824d06020aec6d888ee8603071c0e288f50dae0d24891820f21f9093613583f300f20da40e581c5049a0c7215ac26b00f2246c15a88fd2c320fca15ac3c1056a24e2135c07907820f0c13588c3118e0ad4460835b1a8509ae13583010682246c15c8894868301e4135830107560d04448888905c2498cac44341858e0c0603c83c1122224dc1e089390ba217240e385db038a1b8436b9071039e23d41ad96ac84d7162c135807907820eac2aa8911126e24e41c982e10a1223d40e7834106021f0492f94e312711556284868d0aaa18ca284c08f0a11155603c83ab0aaa245c15a88f88aab162c2aa468d80f20eac2c5878d035e0f042eb85d1038e1a3484047878d0203acacf463392360ad447e455585c2498ca9688ee8a7f1e1ca6f426b8d5a01e41e083ab06d217442e481c7038a18cc14f826b122e246c488892f0afa1adca96892d11de15cc38f83cd2d5909ae31985db00f2174437086ad053e0f041d58369107609ac38f85550ae615f429f895712c21b5c28c8b4e8a7f0e4c35b894b0a7e25f2135c3c10d5a0a7c41d83cd04d60aec49c426b8afa071413582bb126d09ae36b83930686568c13590fc90770aec4a7463380f20f046a486331076192c1e18d9b1b56162cbb194e49077176c2e886e1078218cc32a883a9b571ad44ab4d9b8d6a232a683c51d2bfd31861c9853e9077438c35a86d712ad18ce15d89528a7f095cad1407983c601e21f9c3552d4909362e8928680f301e40e481cb07460e1c29f80010c961c8c2e8928700f207240e583a318c101e6683824d10760e7c0c2807907e617242ed818b06b61b1c31984cd145918ce2e485db0d8e1744319865512d624340e78dd4907701e41f981c903960e1c0e282771bd501e61268357049a341c2e481c70016072400985db039620ec1c380791ba21b1c08a82a92c22352472282951b5520ee2e485db079e1b1c6a4883b06b623ba41dc1c7038a20ea126c5d10b92366c31681c7038a09326cdcd9b038a071c428820d0ba217243174d9b87e619544868d43ac325a92683c3f31a0e366c1cf85091a8617240e385db038a1b1c3b588ef04ee44726a1c1c7038a35246a182771e8e086487c4d9b87ae341e1f981c90396341c1c381c5038e587c6f582771bb1341e1e78d9b038a071c6aa4a2d9a0e1ad45164d9b879e5bc4486865511dd1dae3b58d9a9bb703e415443f380020fcc9494dd5838e0714693d113043643d21f9c3f30cd708342e885c9038e0714317935e87e70e7c2e485db038a19ac1f988f9121a23bc36386b51a4d0fce1cf835b0bae071c00581c90bb6071400c96a51baa59a41f980c9022a424c836907f21c20aa47f382f7052a24da693cd2720dd19ae3358dd98a1223ba335c509073e0e2447c890d0ad219ac3c4886d0d6a1c4a335c90d0ad2175c2e481c5034a19ac6a04509838e07142844dd58bae0fcc2ed81c51f7a424c8368d412cd2245c17b90e09ba3002c0098019019201e26e6c1c903960e84b869707070d371633383a92e19370e1e183a325251dae112820f1ea91afe35f876a9b8315b4a0e4213aeda586c83e821320d536f619f8d869b730b8419f953e9b1b023cb784d87967659da6c0c5d100264ca26bdc5832af62cec4394d599e2a40cc20c90309aa7157c21894929a93245c35a89329a8723e435a890c9a8309e413a906c9a0f25ac35b89e4945b1acc4b049f18d86519a4e7c6132835270e36b8a68937b5dbc5168653146d1fde28c87f69373211c50f49b593ba3d82126c24d10a223ba4d4c00f000a032a4d1c3c32b79267e0b283430db20edc94649959b0206b211cc23926e12566007800512b12646345932b130b0ff4a75497fa132423c377909092f7163c3014977878a21724b4c58107fa12024b1c3c501f206ca4acc58f051e03d40da4955ab4a4c4c9284949894605cc282493da4aa006a1f3c25d05524b141f3828487d30e3c1f4492583b2097432592569243023c0cb48f7a4ce4d2a478c3b3169d07e60148213009a50440fc48ed84324f4a1fbc03107ed238e04e803f00192116024884485cb01a4995412b82560ca4172877b02cd237e2ab85988d634db4358882c91b71634a1d46038ada12142d941f58c06085c0fa48d58c86028421e400d801a49c2469c00d1cc5233e0068e209193003475d48bf801a38f2147c00d051d22e60068e56915700347694175801a05d2453c00d26211af600686bc913f0034ab24823801a4e3240cc00d2691177600685dc8043) (q (ReplayFast.packedGroup 6 0x83c19582490316434c19ac5070c8a2e1a195d0490bde083c84c882721f60cac3d28e6525f613dc26f84e30ede361469583351aa50d4e1a9937905ed18be08b80ce8baf1bec86945c98df64262275c0a108ae4d0a24bc31528e511fe094832f02cd11660cd889f2e7d0f4e1e9906688a70cfc1f443f3871e032a1d7c58309d50e2629189f086fb15f4abe4341828e125a184c0350db50c0620e89dc804b013401242f7809a23b2178c52111b50b0e2c88948856b15ac23f42a98aea19820ebc2fd03ad0a7622c88d48527197c6f0409b841e026a13ac705254109362c194ee842b0df4a01402f805e36b2013c0270611072eab888308393127c26440cb88a6166200ec8f7106100661d486672a31004e31892b280170a740e481cb0026002c1d0970d0c96000400c82150045006600c895301960b1c45d4019839207141d0828501525c343258eb28017004c14e81c9038a0064b86828924ae0e241d480a911c2002c15489b0801723840548275003a0b0c1d782bd049a0314005833d0526363448642938152071c0e2882d0efe1e24436928b05e20bdc3e8829320c1093645d8569069a37c200ec2a912a50066009829d0032093410a801c849b192c00081c90396008c00ec01d058a279444640238e0a3e2a00ec023074a238416281c512a60d0449c4019802624ec2e885c9038e07144f282c111360c044804013853a004c00e80190392071444d894f13620934144925701522574154c5692d1620b2126c89b0c96253c4d881c703920714373828506d20aac33a8b3b109618bc34b401d803a0a72065c3a1004500661f988d10032032c4d840198392072c00c40cb838e071459d88730f1a20ea00ec1c72c42360a00cc70507525c343258001042a0e1a009c29d01960b5c12682a9068e249c4c081c9038a24341d48dc5050a27ac483400b8016004c00e80191be222842ae89cc8553249c0e481c5131e23f41d48dc51b1a0d64142897912c227aa126c1c50392032c1f981c70e162cec01182750f1a0da41d282a9119603541a089270499032e16b83c9038a032c1c782b50bae0cf46c382db1129175e2e885c9038e071416d96ad11090d061c78dbc856b0b6c45d429d80f2247c14e88ef13920af4444891100f2247c47783f3071e230c0e38351126e24aa14ec5d70cd601e448f835912360d0448b96750fba497c15a8079123e59d43ee925f24ce0b842eb8683053a2442341c1c707e623d215ac079123e2224b7c82b5078a5574461466b8ba2176c370960d1235175e03c891f068e246a011c5d70b9207240e2828500465c32317c6271325093646696dd131108563358369042a21fc31783f30d0625041d58369039207141268dc5050a02a416288b68d07175c2e8887f07e61a1410a81c70392071449d897d21023fa41268285022e4312317c87f0cd6266c3178dc513022422317c3690cd6266c3178941038e175c2e88683055a035446b83ab06d2071c0e481c5071e22846b183cb01521f74142926724be23d24a0c95712d5235e46b9265138918be2eb85d10d06071c0098019021218bc463d081145918be10a81c9038a251431788c724ea09344398dc5050a5c3440189410152192caaf49eb815222824cdc21511a2266c2eb85d1038e1a0c1e382ad01aa49924c0c5d10b92071c0e28301811e0c024abc33d1a85242616888ee91eb20ec46148b7928222862b38df08c5f19e44a242158ba217240e381c5042a2284106862f116e0f3442848a18e0a228410a872f07820f346a188f5121223f433d855d13d522de38288a19b9a01e210ac8a12a2208342eb85d10d0a17240e385db038a1b8431788b70dae447c8a88215248522de49c867b2b652286a8885d70ba21a14874867b29ae23d243fc0cb129e255c43f8d7b116e15741df8d81130219d4b9b851d114126061d1894f038e07244c0867b055622326c0c5d70ba2176c1e09397111a225437092829af71cbc4a783a30e0a17440e485db0396225437086d71df20e1c1e0888d0522175c2e8867b0d0a43a26a4c33f05c24f023abc57f0eae38924a7c10b129e032a6a0c57d2bd528b67ec82971fd1279616d82c71275275e1ca882893935bfc16a82cb123d10ae1fd842a92d70d1c47e426b894a531a065c00b003225ac065826a92fb19ec49d49678a4a4c5a4a7c94f12cd25ae0e481c512ce09ac1d4828492cf07240e283a3050a01e24abc1990e0a370a4a7c10b0016006406480cb9b8a032a499c0eb200d24b62ae925091f305fc0c5850491c32574465c27512ce255c456c2f90c6755d43ee45098d5a142213ac2750ba2176c31986e10a4a360446d463384ea23e44658633067a14941c785c90bb61b1447089e50ad2049c1e58df10c961f7c054878124d6068c09e897d125a196416789c9129e22b2470c5c90bb61b1413a88f9119618cc1ac833d071e158c1e587df0f02068c09e897d126609d447c833d2dbe18ce1d595f30c65232e19e85c90bb61b1c4eb8a2d071e232c4f2889107560ec4af988e091970e3c465896b2cf63a043c083632935232e1c788912d4e0eac1d895f31195275e292858d24da05ec6c0953491f323e413a85250b92176c36385d10b92071c0e296ad0c5e18da4b0c34d068e255a47cc8f906d20e941e48960930307240e58e0b1c1a0e1a4bec1cb038a501a4b0c1c70392) (ReplayFast.packedGroup 6 0x138e1ce85bc89bf15bc391447780b610549ec93d70edd11d62ad95012ae511be1d983912e9a156c1e586f30df253dcb8f445f8432089487b4459818a3aa2223c4c721d111064208b82880b248c434400b801611621fbc00b11c50fd6005895887d7002c23b435380160faa19ac00b11a50a3e005828e864f002c45c4275801609d20bac00b02e908f600588a68477002c35e42378016227a118c00b103108a600585dc8043002c010422780ae4f7a0f9d3ed0e3d071e1128f5680f308647a340338066026a005c0790016071a0eec6d90019071e2e885db038e25ba03cc1dd00f1002e168800a83bb09a400541d5878e22fa0e9c653024d071e37081c58dae00320dfc6d500190586417886124be5602096c49b0a421412072c1dd1b5d024e02184cc80fb1344a1f407b8aea1c8a030c1e11191015609480510e79009602880952859003600690dd215600942128f37082e42eca1a8160806301049c9402fa6320942012d0c7004a3cdc017800d21ba42ac01592fb11f610fc8778e69094e015486986f521d600c42234055804a3cdc017800d21ba42ac01592fb11f610fc5f990ee80631c543aa402f8eba42ac0128f370056003486e82330d2621148738fed297642ec0278dca804b0094842802f00c2003422090dc805f00bc0129085001a437434a90e3047a426437b90eb21de1aac863402f801a4374012908521a600bc11e85c8805f434c018800d21ba00bc19a817f0b9100c600690dd0062089c8384031805e003486e823106a6426486983db02fe061432284cd0c7e141c682402f89d6009600690dd043601ec83890ab001a437401290e30bf2074c85d869321ce1904863802f1fda00c47e082830cd900c62f18d7700b618043d587f9080a1e9497d885308de11d414a8031012a043c1fb88fb0c1220e42af85130922057c40e402f801a437403d9071218e00f438481190486123484c90ef0b5a175a012c4df001b18d40068f37005e1794842400d805e4214855800d2132009420c90bb00f641c42fa947e804b003484c802f210a009402a90710bea091417b936321cd009601790850ba61eac3b087a525f600bc842800d213242aca488245204635e48759297004a3f02006c02f210a0134855802b043a024c00687ab0ec201f2049d0ab005600bc8428419084642ec86993f7290a0394824400d805e421410e804d215600ac00680930fe1003600690bb025a522c824412d801a42ec0179085215600aca4280e583e63fb2006c02f210a087402690ab00561fcc00640938ec601f2006c02f210a08749ee83271afe0a44413805520e24e0c917800d21c6355ca2c400d809a42ac01581bf0bce218c1fa800d0eba367a006c4310b0241240e290ab07be12441f8855f0fa64bbc2748d8f204604b40218741012603940068fec825b1254096885880ab16ec017d0ab0c2a18d41068241047608fc79b9071213200ac0178419217652147f682730eba13dca4384e2805f08a481190ab0c6a08ec83885ef04823cdc11f9099041a071c0ea90bb009e00bc7e082370eba13dc02a90c6846f42ac01588450d4a16fa02ad0ab0c6a08ec83885ef04823cdc0ea90bb009e00bc7e0802b047e426410682370402438c134845f280a18bc87380551fd90756855863504823cdc015823f213208ec838820d03aa1d7497d84f70ede08dc1009487094e438c13485e921d50756855863504823cdc015820d108a0752114d0ab0c6a090479b802b047e426411d9071041a08a43cf876104e63fb431094852175188620c8620845308a43b445e9a79e43ba2f2c2470ba701ec83845bfa092238c7f645bb80f64212275d31921090d4e118835289bf1a5486e44478d2a438a220d3eb0c3605821a9c18b21310cae1238634813704a43ce407b80f63cdc04d90bb03a7502ca1a90dd02c31a4c873407b813642ec01490ab00f64374309832b0846434c997948520923fb40b0811103a63f02195c07b21ba42ac2f78029009a026c85d802f1f8205840ead4851fd901ee855809b21761a5403d869321c60a442e990e682c30a5404d90bb041e075469790e300f6058486e407b809a083c21287710f4601ea0b0c09b02c242ea0eac295009a384c70a87970f3e1e8c3b093d303ee211487385fd0846434c86384eb081613b4bb8845d090d074e01b8295041e46fc04a85bb0f2d026e0e9809b1e6e1064855409b83a6026c306820f215600dc2f78415218e434c0c5909903aa1e9427b94791a5e0804a438fc121c609a4875845f065a4a1a0ead475030241220e9d0ab0136074c79b83fb041e0cac26f817f2131074e04d860d00b600a486381d31f8200bc08985bf0bd20d4c14890e31aae439a0e9c029041e42ac2f781d50eb61e5c3f3884503a636147f68269087e18ba0eac60d00b61e8c9e981f726e6439a04dd0dd03aa1a4c10790c7013635843cb879f0f464d843f78d77245e4e0c2c090ab127e1dbc22384412a4e12443df41d583aa437204dd0dd0136075620b90aa81373f042f2860d00b6083c0ea8f37005201ec3d1876d0ee23fb41488117013a040c0329049013601f203dc0290bca1d6c3cb807b05a6074a0eac5e5041e18c43cb87e70d2a438c87790ab006e08043b781d504d2129c35b93cf21d518c63d193f31aee3fb2271d28721d5137e0bc902328ba0604869432ba176))) (q (ReplayFast.packedGroup 6 0x221601386e3001a0b1c3f941c5804e0b6c0e2488185c20d0c740487f85b20b4c5a142bf8fe60afc431c6d716dd2166b4d944d289e18546c14853872a0692425c56d0b4a1772422cdb31016003241fc86f2d5d20be29384c4889b0fb422641c5838a329a415c7490f21209e31494c2903b4944989962a903311d4610480d8a3a30ea405c6d717951db63b68adb01be2c8a11ac2352c8d1fe61cd86aa8fe71b5c71647d58dae32ea3e9c39b0afa1aaa3dfc6530caa2fba3d8c5870c911eaeb308b2289d304ec01043df87be13a202ac3df00a900961ef80248d630f7c358479d87be59ca001c3df00051d2e1ef874a8e7b0f7c39e479187be1f523b9c3df107d1d261ef87488e830f7c3a047718dae33023b7c6270e011db606d80dd18991d8e85687558b5a42823a2c6750c911bde2e790e88dcf071466645358a6a469a271c1c5199d12ae2be855b09c5043e255810f2db51b6e1e09494840756d4101806b266d1af692f9356897b0f144bb81b702d20c9a233c6812a150c3ea7d92dd2ae50a362c4867d01d61e449a54027804e161c54840efad9a21aa013c0ef140e12f454d8027134629d41c78a67152219e4051c3470c91009e54e802714ea096c5334027953a12f454d86db15220e840138a45253621cc35e4027952203bc50383c30cf20e842c7949f1aea0e740cc829124d21a2473c8e1b10e643a405280a30f0249ac9b6928b1cea372409e86ad0d6a192c5448a57274215b42338027051a0c3c2d681968db72a74519929910c2497c54886bda4fe299a355d4fb25ea1f02271c4e30d225c62352c6792e3119de3c0926b0ced15563ee883110c20f2c2aa86f911811a160828fee81df03bc522927d152119de1ef839d0ad24db40d28dc9025200b4a3e466b877e499c92f96290fa113ae0f294c90125096e1c894e524aa59d2077c25b14ae13ac53a80ef067e299a12dc4eb14ea096c1688a3284b713ac53a825b05ae2872275c66b153a544439784eb153519ae1e088b1073a530451995ab14ae1984933963108b7597422d92a48cc315a43bf8861135e39d20e2c6e3038913ae2ae8841152112f62ae84bd0a3a29fa25ed5ff14cd12ee4858d6884b70e9412e81d92556299c6d780a90c963acc54e86671512096ca308a7484b7159c1df88a11a8e5b5a077c29107620b5c1688a1d1466097453380ef14ae076495580a9074a36bc32588a1024e2a243338a9c81df162c1d8838b05c2192449589950cee19e43ee816324ce1f44952809901de1dcc12d445b87be1ad402892b31d1a21ac094814324a6059c41693db0ef50f9606a95f487c7116c41e43df87be15f42ae83e507c6581478243df87be12ec1ef898b07be12f44d683470dae24f4abd44bd87be12f44f48d6b11ce0efc27544bd87be1b544ed84bd101a4b4a32fc0d5090518fe1c781650b0a2652317c3b11be1188632192fc8c031bac38745e9871659d22f1c09d031e45e401c80208ba3148ca3b45358ea621dc93444eb87be18844ed44bb8b0e276a1f0c0f501e200821efc3e10daa0f7c2f2444b890a4e521f0c3df07c2269c22588e5134627b42f4856907ca0f8c3ba887329ca260a225c3df0bc627621efc52507c20f7c4b883b90c4226721efc3df089612ec2c684b70cc2146c4f3865f0c7d112e2c684b707be12ec4e043df88960f7c856444b8e5e1634225856d03f616bc24286610a3613ac45e89df1ad6041c47544eb8b1a13ac45788a90cbe142433c95b9110113ae30083e507c615a46d984eb0f6214d4439880b10d61e246ca84bd1cea20b44a389290c9602a450a444b8e5e274422586611366146c4e5862f0a12162c1df85d110e6056c6af86d1025919861ef90a08c7f23ac2f189de8c0335ac300462f9ad6236225bc56f0e5e16c2225c3e108961cbc2b38996889715a42b389d087c3112c31783e1096e15bcae4866105b622a225bc44b0c7e12dc335463f87921ccc225862f29aa18fa317c3b307c218bc4ec463f87c2275219bc6b7066d12de28d84b68897112c28685250c7e26ea225c44b136607ec2c689bb03ba25d20fdc56d03f616ba284d26b0f024db4284928a825b16340964683847a1322336c6c3257119ae1f089de8cc3112c24283e1138d17760f1855287c3161c1f083e30bb918be28b862e8c03162c300465fabea05bc9e5849b0c83140c30e83248bd3161c4ec45e58dc60032225c56707c60f942f2858b0f6620042758873089649d22f2c5670bca0ecc46e83e507c619022f2c5e9079217942b394db058a0f941f18947076619062c385c889770f7c1f184ba8bcb22a42c385e48c7f0ecc31741dd8dc60772317c3e507c218ba318c6d52c16551a317c6d52a8e160cb054621a552203425e45db8eea176a304c3bd29fd18062c388dc897b161c1f083e3097917a61ef83e324f2159c41545e78cf253fa225c3df07c61a4422545e38b160f841f185e28bcb0f841f188a9113a17762ee96608bc749cc2eec6792a1917461f283e30ba1176e43995468baf0e4449545d3a4ce1e4c3ee887912561bccabd45d1a80206b22e4d4f1255112f633c84788977194c4af44b787be0f943598561096e20ba19bc4bb0a5a12f20fcc33703f116fe3568702843b46047cf821d228d16f602080208b7716ec8dd841923cd16ee212841f233113ae1f183e50ee913a60e0826d0e89) (q (ReplayFast.packedGroup 6 0x119a45cc3b9117118fe1db863e818f0b6c0634995874a55da3b6c57b2ecd077626981dc8bd702043b643098bd60c22448c38f112125f61d8899488db143c23649718762578a455c0c102490fce2ae83f291130e9c11d871e907f194c9bf47c78d4a303a3bcc84118551d5e09480248e93097c130843c80071de4001453f84ae14fa216c62707da10b20bac175036d1b8601d811c8d0b08dc955453f87320b8429f461b877a1a0499f43eb8cf62902063c2c705a62e8205fd1cf2406105c8d0408192360204a9b80811236165430d95ab1ad60f0412e83a10e624e9405f87050f8e28549b383eb2cbe1a140b8886f0a8e031a342c3c104ba0e8450a898d107e597a30dc91b010256ac6b583a1255e27141e083a1274634d43ac886f11560f9c9f283c104ba0e8450a898d22e25aba2acc00113665cfa119c6130a01021e6b9921c8103246c6b58233010e156408285950c6a12347f090c10c5602022acca0f143249f44f9450b8ab2365a153c67b1ab90a660258da6846708cc48d83a112e20f441e181048467246c0438d3b0aba165424686890466431414c8fe0846727dc4208a40810f246c0439537054d08661198219228d08961198225222d101e9ea8d7e854f246c04382a71ba60b643ab42a78d12021c874891b07420f5c1e183d90d0a044479c82490d26437a11cc6e10a0d077e4118284813740f482c809b24290366306840681af036406b8748818f097451582ed018e15341c340ff86b60942043c595123603fc0ef80bf1ad6021c6c18067271e4e9450a40878b2a246c07f81df017e56ac6b5825d054e1cc49d287c7142a0d6c9c7808712f9031e46e850a817f4e8c69a861b2b5609741d087310eb24e9443792b90f8e285414386cb018e0d6c0fe80bf0472148c11e88cb0325077e48d80ff03be56ac6b583c104ba0e842ca92af138e5ac49b3896f2cbe22244dd49c787424abc9d18d350c364dc424596c6938b5ac49c9896e91f700240ed88fa806309741d0803093831c5c32e94c693770f0412e80230e61077e00081df1367192c9f249b18d6e2cb24d3c0df155d1d5e2ae8756933b126c6b8421b8be25a1a07fc595091a246c10d8105078616444ce80ff1ce1086e2ca848d043525262e28a4e8437246c4ce89b11ad637e49a88fe120f20a544a48217041e086c846906721820d5cb4c49498aba269a3abc9a70eae25224d8c595091a5b1a4d6d5ff1839269e5a88955154503fe6b580fe933b246c1d0897107a20f0c1ba837313390cbe1978c1c933b04142ca8731091a1a24971908d1fc2431414c8679181e0d0c60e46e189421b824cdc4432555265e30e92f89327097c053498f807613224c5c05f00c654d245dc1d91175260e98189828cd34c644c145f9851617e433449898c2e23d24c1cde313030944970824a92fb094412585f526b125e67f581111e6925d623184ca92e30d6c48d495f8b2a123211ac507094228aa018ca1500620a1a110c0db12bd087610e82351ebe0884892496f84ba0e84aa08a1492d714dc2a1846884cf170413342eb8a9a0baa4b0c25d2a06024401e939088e72584239920092c31a4434a920292bf0374628495d83364cb24acd4c50511255e0ec8e5d2555254e981820b0a0d25461e083a1274634d44a8886f0eb24dbc9bd495187820974b0e93a3002222224a7cf4b04363e024a4cd97154517e614585f905090bae2a582eb070d1c4eacc8712928f109c2108f62924f249c86f401d803a49421c4c5730711251605285529283126c280806d279124fe28e8ad2927b184c2834937926e59ea23dc57b086211ea49dc34d0766032a49cc55d0d4924de3c088330f8118863c087df267503bea7c851901dd09d6310827492531cf43b3410f8aba043a493c4172179248e0a383e8923f335cb3d8c6e9237165448bc48d113d19060b785910c821b3a488c51d14d9243611e84ca9217066cb0148e191c202fc01049098afe5b620fcc60b0bde07e2483c5fb049d191e32380a50879240628c8c2c91fb4ed463d86b318e923ee17685cd27d523de1d988311d3220f247ac53928e123be28c8a7291db146450248e191c20082475c55b0aae2a6211ac2350439239eace8b8912a2462a472c3b3077a5cea471c823014d16ee2dd89d291c3208c9e348dda63252ec96a48db802e128ca6342b186b2076404382b0919705c446548d98a3233a246bc6630d9523560838cde91a757fc655432786ea527c41141738b220f1493781b702e60c9a468c519160d0ed61a483b4919b05c4a9e48cb82d60082461c6b72ae61b5c1a194f4917b01a401048b98dae4e74ab948a7a99a4f220e3c1c721f11db644681c52a6e229c2ca888d108a1c84245876c914f22340e29537038a0f0c013888d108a1c842ae88b92b6e229c489488d838a22f442283a3255e1b8c4468026917b0714422872f004e22f41638c58917b1b8c2ae800d1b2e1fca453c8311066497c3c089d7114d22ee221953b064122e66cb8c44916f076495582890e2a3972458c58b2cf11db6013876d020a4022457c60f055922a628d86b70e05229eab98c688efb059c3be8002914315f4af6489f8e72432244ec2fd0e05226e331865d0451211642284e2910b562c17c4845804e22143718844912b1b5c6534885804e07141d086e3110a4abc446c00d05b2218a444c86f05d9) (ReplayFast.packedGroup 6 0x548a3edd59b08d11dbe28b876e8efb05043be478f81c603846274765857625323a2c2bb18291c761e4843f003d1b4eaa6878f2d7d190632095f48acb1f0c3b28255145913e637194b700190f9e0c684f9032d0936340824c868b49f45fc412ba4be1f446af86d30255007e00f8ce5068a2c741f3883b058a311a1f3c2d117e10d1600f8ce5197a4ff468a82d117e20e3c1628c4707ce0cfc1a28c8b1b4e2e321f3c58b0c9219e4688419f8166067a00fc01f07ce33ec1ce8dc910c2497c2b28b0b29ce5ae4618821f19ee352c6544565803e0f9c67d839d0ca6159480b89e287cf007c1f3871d0fb620ec5988565107e1d14430483b84ba27b23edc7db0aca20fc430925f2cc20b445fc47db85a2301a38ec01f0e3a159441f886124be59841628c4e8e3b0b1462e43e7803e0f9c38e87db1076293c16b8b7090770b5c5cd47db8fb60ac61ac82b08fb71f6c32983b31356049a3edc291021633446d793fd193a369c69043e7803e0f9a38ec7370cde390487242b18562052c4ca43e7871e159c2c583b302160b1462e894d0ca620fc75989e310c221ac05a867924ce494cb2e8a67035d007e00f87db107635dc1f3871d161535e605d82371196020c0ca471d8b160ea45bf87390c5232a436b83491abe36a443a86ad0ea21c7c38e87010ae6198c67984af23764fec8e34d7796fe0b04618483b96fe0b345ed47db803e1f6c41d83e7161632a41db83a9011e1ce436b8d5f10e621d43e187cd25de35e467b8da718f226ac1ca82e11b560cec679815b0ae6148c38f904d031d20ee00f8c31077a19ec41d8b0b0d1233b465487390dae542c92580d52bea1b8a41dc01f18620ef46a18cec8fb72f6c32b883b186235dc2b38db31616087c67b8ced195219e4ac387db252936ce2b38d7717b6195c65486d71abe21cc4018e3690770aec5ed401f803e20ea6c0c49129e24a5241dc83b1b0e39b41f38291021636b416b8ab48dcf03546ae401f9b661b9c00f83e715fa0be43ee8745a4be598459246e79b821d1410f86e703ba36026e0c10b05220b446d68347179936f611b811c9b671ce41628689297e313a6d8c6d7199a0b8414dc29b067136b62c5838f0766006c32487df0cf227846d6483b85a20b5c5a246bd8d7a20ea6d7c58b071e0cfc965838f076617a419f82e10fbe36b40e087649b5b162c1c785670766006c6f8897d07d21f7405a812924ce00940d74da7a8ca0ac200fc38f04ba162c6d3801f1985369e1c796610cf221cc32487811b4e26aa3a2c2d11591007e00f83470e8936ae1ca96548f070e54a6e86b70f0535e64cf954d1af127b64b183c501f205a40b689ed046e533a6d3d34518b1367e041802087cf258c1e280f902d205b41f34a2d875228b2158c25d05611a160a386849b3718a4a8a4d9385ae04740478b449b1f1d049ff4d498296054401046858d6e3522158c2b10d0936366c682bb1a5a313a6c6cbf9051a2eaa4cdc1d906b2266a6c3c2d7058a2d5a6c2c2bb184536061688bcc9af70dd41b9835925c535e6679881118f12cd63a0875d16691d6e0b1875b1b2535de05b8bda8c7f0d1c31f41c38382070c3e84d718c6a16ea6b1c343255935862c186d52b0a4bcca7d481b8cf2278a40bc5830daa206cac243418682205ca6f465fa38a48b4210923c875f0ff434083af09ce056c299865f27e1357621885e69aaf204c1a04d538b0257626a8c67b13c511362af84310899350e33d84311a851c360ec835524b63494386971a92631604218893082eb16440ba4d47a9be12446a84d4381d653fa4abc6d706863334170951a85430d9415044ad8ad6132a00fc58b07621b5c1a38d912af6035443a887b055a1f343f181ef003e0ce2221c1d92556255c256844281cf4dac0734d3b8506093a544ca890815176e24885da9a6b44fcabd4d2d8ace195c05b8d6729a2561a666c3952b45068645b81a1117531ee397951098b3159cb6b40e7acba4a946af812901ce1b5c3be4b8997120fec23c48858dae22125f9c00d256e434437790da9713140c28384a1145658ba5c1d0c10d2a430a56bc7150c6d2abe1d487232cb6599a54ec3a90cc617cc3914a9ba33a47dc2118f8095234ca419296ca95130b9453a49b5ae122dac4da422da0ce3e14116920294ff108c8db4a758c324c641564a678eae4db2304c4310c111ac609486b094af056c0964a4f8aca0e44750883e948b156c9bf4a33876e1b6469647a784c60082063c0c70f4d28b614395310e4528762e58e3294330dec1b6831e942b49ac1c887110196192c19e972a940f0764a1849f19a961b74abc44dd886219e426e92d28cc3352c33049ed81f258b44b1466b8dc606fa330d36b159d180636a94a884df19841c88ea10cd609bc73a446f87220ecc2be974d08de15543ef925f24d61804b8f49eb8cf24ee2319c6332ce9116e959886124ce116a443c8870b3927a61df890893cf0e6c18743e7a61a08dc1d4886f07cd27961aa944a9077497c933965d1076056c87849df8d4a2b0a3adc73d0eb5277607980f70041276e4208bf493b357fc57d49d58a3a165a392c57d2bf61c92045c08b049d274e1de96b493a357fc5674217a272085c8b549cda18a0a5c83c49cb8ca6195c56549c98ca6195c5e749c78b2a121c86449c5a74e4d624ddc67915ad23ee00288fa9367066c9484467877a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec5d045758b2a15d46bd857f1a6e20f43f18bf09af715743bc4d778a3a146461c4bf185f22fc26aacad115be0e2456c85190b3a350e41e87e305f22b3a68ac841181d1d3e619855b0e9e19c45d04bf197e2305a604c4711aa5209e4138b4c97e30b445cf437d86fa36dc5f88c091ad6304c36a8515181e19e42ae872497e3552c5f84d11abfe31562a8872497e3305cab98879100e157461587c7184d2dbe2e6967096af157428a861a966b19ac44642ed8d520bb2557d5ef18e522ee1d283591175299eaf88bf4949f518c6aa4a4596725d9c5c04a3985822dba4f6c5152ded275644a867b2495225636a8894935b157430048898aba248a3e3c57b13a91c469358781073a20b49b68711015204f4325965086fb0b141be855d0f8d180628a860086fb0df4162855d076625340b784ab111214340448151135a06342bd833d07e5253637187f3001912e628a95fe895722240a8888902de02240c7437d858a0df451c82cf09722e721bec2c5129a12ac1e4855d13da0df40e249ed8aba0e2452185192bfe28ea255c2c5129a12ac52449af935e29124a6c2c509720b3c1d9855d147e1b5c5cf437d86fa5d1225cc3c9010207142bc855d107e12e21bec83124be0df241fc3c9107d251e0258b34907f14540e245758aea199c41f4923ae8a5a34418490589ca42f2457c6dd1a96207c48246e1807e1b8235cc3bb2a851a0e2b8868289d302240c284e8860f545c35c8147060d212607180510ced1e0e7bc8f99082e3daa38bc4f31efd19961b5813a8c130024002817689e7251c54d44979f023edc20d8f7088bf27b4564434b800e3bc21a2cd871aed0bfe3a4855281470e2c324401f803e0d14051801904be0dd433380c505124ae42fd83a9258a515c96783db092e181408e800524f63b0431a81090a860c646b59177296e1b8c172930b243e3e745b582fe868b028c00f83a9068a374ca6b953707ae0f641ba83570cca21221a2c0a3003e0d14ad5835724b20dcc1d583c31af6353c344834b0dae59f4393845f0c122ad222fc8750ea21b5c1a48629058254848ae8701095e31521a5cc2305822dc21a2c0a30752007c1a580c108be0d1412e83c1255e0a1c0f583e78b821d64719434588be028c06080bb01520ea41f384f32bbe0a3c99b81b701aa0454ada85370e4651cc1a244f389e625341dc967d0dae1c9c43987810b16182431483491b521ab439185730e2e3054a6e8c548e2f162c1dc96790e2d13ce65e8afd18460a3466143e781460d6cb5192cf075659f427986d70e4e21d443b87cd0ea60f9c58e8b2515de2b742c39527068636c21f3d67d0d121e0c1f390948f07162cb3e86d70e4e21d43e689570e2f322c6a18c9089e72bf4457927488bf028c05d80a907521c14325827f0cc60a0c38b87150002117c41d83c1255e4e240118951067a0b7c07b8115046e04e44ae81351382063c2c984f32c1e003436b8c6b0f06332222fc0c10176248c424828f266e035408a95b5068b35ac37194b70d1259f41a2845f1f5121264248afd129b2c9455a8aef15ba161cb3c4849acfa182493a86291091248e1ad808f049655a412948fb8ae62aba457c8730f0231ac65e83950ace06921a5c0a30752007cb9f88af01460ea400f892328ae0a2c1ad8255069623ec56e8c23182a162c6664923803e0d2cb3e80a30752248c6238add189e308c60a858b077e542c66680d504aa0474142808f2d29248e49188fb91f60b04304c6090689248e0478487024923ee1608ab4803f028cba3801e915f09741e092af12de0a14011800911f60bb44378d828f9336ac3e488a8911357d4a3283e08f1f0154a3d4765811e5932126c39304ae09323a2d72f0d051c7653a93288cb7158c49146218c4259ea304cb5701d62e422e3c3c12aa10f9e60a834318450d16b3e8b57171a18245c842e984ae0d12128c58b2b45067e1df81650dba4e7494a40a38146067c128834b17b509461748251033e0f0c92d84f90b8e299a174c19f05d22532128c19f04a20d2e6b584f884a3067c051801f18f2094407c85c708c2258c67b857702b605b40b48ca919da1b741a982e1077219e439694cf10ea0d2c97243458b0e3332174c5c709f109460518c310e724d1a0cfc19f01462f6c17495ab04a10ba60cf8bbd01462f6c56482e90782598c5e642e9833e09461a28ac8833f067c3a280a3161656ac15d8adc833f1d14051819f2b5609441668b7e84a30d6404795ab003e15d40518739107e196c65488890dae07fc6c8825101aa22ba0cfc745129a0d5c0cf858b0e3a15d41cc82e91c9a1ab46c2858b2cae5aea174c2df05d2222c611926116ad067e3a2894d06ae042c106808f073213e434487651b0a59f452786d727723cccb2c800d1b22058c0ae877f07ce1e3c59a813d033d1d16051874516160e8c15d8add255e0b3455a47458e8a2fc41d183c1255e34441668b629a230e4c166955116e12fc6051801f18f232a44d58ced0b120e4c2ba8739199a49ccaa8887306d21f0c38f86ad1b391d163a28a67859a5aea3a2c94d06b61d143448d850686293eb3e9094868b0d145d54a2d8692366a4a6c0a3057630c238ecd8d1299028e38e82d117e228b405180f912c605b40b483531b25028e1688bcd071e2b242c59623014528b616882c5175527b60e78ab4929b0aec623483f874e) (ReplayFast.packedGroup 6 0x49acaf894f917910b26af894f917ad08be6a195ab098508ae115850d05aa08bc41f8a7d02aa126c98583b10a1a0b245108a0d0cb2285a1c6c6ad099908ae16a855d045e15fc115859910661e049358351144226bc50642d5821e08be1e483de810b02c40578ac0801300241ab82d5010a0e241c6842911de14b4004835705aa02141c4838d085208bc1db855d0cee1c2a214c00906ae0e342ae852d0afe57f4b74438d8a5a15fc16a80850712002419e83b10ba214344598827071a10a41e548b3821e14b22e8c3b10afe0fca042c0850a1a00241ab833d0a5a15fc2e88155031e056c2eb891102aa063c0ad855d103a1a1caf78ca2903b2f0440e8bd48baf0e3c4be45d18a5a15fc042800906ae0cf42ae85d1045e0edc3fc86770ef917462bf850d071e5bf4214c97d0fbe056c3c08429031d08ae2bf8599107a1f8c11585d72e39021616a800906ae16542e8852d0afe00241ab833d0aba1664419883d24d61f8cb7e80852a0d14b6004835707bf350c26142d580120d5c6a181c50a2a0d5c0e28579067a14b41ef82d52dd114b61ab84c287bf15e41d883f285ab0edc0b283df0a5a578a164c57f05aa0b2435e96c90aaa28da33bc0dd121108be28c8ca4810b02142bf8599106220cc933926b04561df43fc8da32c560d7c65294fb195508ae2bf83b101960b54b644085ae0223ac45986768013350c1178195032e052c0a888df001205c404293eb0b821854724822a91bf08bc9448d4311bd244eb24873491bf237c30f855d122620c492f8d5f0dae14645b6461f8a322ac2035c4d10c3e4faa004c177001201ac527422f9a8614341178d8511be165431a848d2e09237e2be8a4511be20c492f8a112be2360a6c2c38902aa596c361818d06421824ad64d83aae62cda117c595045e0e7c1e093be845f14346a1822e8fef1fdc5324a45943657c45a0422f8b2a1cec79c909b098608bc2bf855d148a579408882d11419002611593cd00d605dc9f5800928d91fe63fc8a789a87350c6c187a792c605b40b480f9078a022404787a69b07350c4b1816d02d216546bdc0f9024604746bbc353090d024e18a80929a87350c1e295f31aab19ac0e24d5196720be459b4a11aae628426a1c3c524b1266e006904309ca42ba2adc55b073a266a496c92d194534e69288b209a37098c0798439017a029a68acbf110c5187e30f850696d74dc415649b597e221123e9c7d31415021652793cc80e302140fe80708f7b59ac4194301ae1226d45b583010f79089611294b884330864a224d078cf233a25f8c4d30cd51e9e3d3961c97c30e642ae81a2974b1a5486f495f905a5cc451b44f192be13c211cc2390a0527961cf89e495b7126cb294acd9b9e499c418950e94d72a644f78a6a954320ccbb54a33824604840418352942b14745f149bf8aea06b24cdcd41034525c60448d9e927f2bfc6838b1687ef0fdc0ca49298c6a189c86f47d393ea1f4c50248f3941623cc565490f9b6e03ba479d5ef164d23661ce857f1afa578c2cc92f70ae91fe651487f914e5223e07580db1529222628e8be0904f1464518480d8776223a3c5c51d19b91df66778ce90ff22f523bcc51915891d9643992688e9f19541cd8d508e170e2446c46b18a3a2c0233bc55b0aae346a077c55d01de0df468a8acc8aa3023cab141e1876e15fc2ad85992bc635f441981630f0219dc04a882c825715741d8857f106220cc93387810255072e49488c48257167c0d7924f2dae05140a0802481df15441ab839f0256156c1be86b10afe03bc0e581550e1649641b983ab06360c7c4a681e10d5a51942918d790322515c0ad864b0f1606b2385c35702aa0e7c92c894d06e6148c3b29288839715fc1ab839f24b20dcc1ce8d5b0d5621ccaae8c1e81df0df409586b10ab603bc2f581cb2e8903be1be812b0d6215fc2ad80ef094e5d9c487839d0b3620c441992670f022e7c1db86870aea06ba077d76701de2e9a358c55b159e24fcaff466193ee24fcaf8457580a21ac40d1455186fa04ac2ba85510ab6198428e846f184d1986085857f0ab6166441987810cc21c2c1d88a148e171c2c2ca873b0ab60e740d281a3015204f44cd88268cc315fc2ad8599106649ac33887810e161d3c48783912bca25c40d280510c7b025433b45758aa215d428a85eb018d15d62bf855b0b3220c493380c70bd6373c0408575182d15462ad846f15a104ae1be812b06ae18f42bf8551184a2534ab986d710f24eec403815b0f82504c62b45518aa2253428c83890aba210462545518aba49641d595ff0aa25cda31ecadf0c7a1de456d855d2e8a20c492f86608ef30e2456c855713a118f656f85150a322b6c1c48ad88aeb15d40e2416787325cc405581a3005a1df2095c12b02ce1454406416786fa04ac0b3857f0c7a0ec42ae8599107a1f8c44482f9184118f661781cb1a7115d6087863f14750f7e0b28a3282cf2b4456d85151a8634e2095c37d1aaa04ac0b3851d187d059e61983b10afe0fcc1a38c24825704ac1c48d76825715d42bf83891542166441e87e310661e04418926709a604ac3bc95e50b3e0b5c028924f2dae0be409e8129015200b404a816713361dec4798740825715fc550859910661e04418926717e20ec4af2859f05a201441c783f3249e5b5c5d28ba7025604a40a280ad137e18f41ef4bf19852)) (q (ReplayFast.packedGroup 6 0x3252069c0d306fa0f76b3d878115410f5604483e081a7155c2be80d307ba0f9425495eb2cf5034e4b1816902da087c2be80f90f4e155c00483d501a6114c29f85d12cf61e044198d688ba3002425d8bba88a7155c29f8c891976051c229453f8aae5d8441987812e1e047226ec5150af2165c418883324be20246a584dd197d13c628a8579197257ec6a544a99ad600244f78c6887cb15f41f2850f09e10f96248850f0afa00241be896302b6165c41988af2c0a31942188c6281a717442be80d30012187c25480090c3e18f429f8bd517b20f945d0453f91ca537c3bf925f063a19dc651853f185519de34089008c7b337c6508bd305d230a2254c57d0b2e1aac4198c290cee2e82069c0090c3e087c6718bd919d602dca6f84310efe1e143c087b3100a20cc06984a90b2d187e1be821f18ed174630f80090ba2143c2bc863d0d57165c30d883319be2f5433bc78129bd18f66148ba11a8e30aa30fc0090ba215e44b1815b115e32846518d471781174663981e118bd0f961f284668b7f292c0f08a528b3f19e43924555999e318460244f18b2e355c41944c387ba35ac2618c1f0972314a261c51908db1fcc68843e399d20f8c3b2424d97ae33a4678824d19490f8e5eb89d319490f763d3896301f205b40b483d586a604721cdccd524fe327a1c6c6092e5e4c740684351a5ba53e2187caa7061e2ac21a4c73129ad078636b846c82cf346c51980f706a6560c010400985de243c1ee8167071e00246a186330aba0f8a0b3c00902ce350cad58abd07360f54586419390c221ac933925309e1002600482d100120bbc0b383dd071e0ec40c995ab0afe129c2ae81e10c3e0d442cf850d071a0ec42bf83490aa90f760b3839bab56130a1a8c57f1a6e20f43f18d5106a25bf2004c55d2b56059c0048677032615fc1cd89ed0b310e6e41987811062499c2bf84a705de0e640d281a3016602ac1cd83b7059a2d9a1cdc1af035a014409481490eee1cf44b68165134900260c982ef02ce56ac1c4800905a20e6a1c6c1550f1221b41c688c087370e3c1d8857f0aba187c2cf81e10afe0ec4253839b05f31f7417c87de87370b5c6a842f98f020d220f0c2d7168d00260b380092b560e240c9810b0afe055425381e105f20e6c338886110d6494c40382ef2b5615742bf926707ba13c61a481ac87bb0edc4964349a4ce06bc0e1857485f3157424d852319562e0425d86290b360d246738835281a1d443c585be83c32f045ee891d0a5a07820c9c167001256ac08581550b2a0d6404785d10c7a13c416883b10afe157430f859f02b6064c2868599107a1f8c1ee82f889e315742bf867709e21664286819302b61aac338886124ce06b41db9745194d1aaeba28cf889e320cc278926b0ce233e40b28caa8cef2f045668bd88c7b56ac70245d18012023c1ac816702aa148c0c9815b0ba1187e93387dd071e155417cc2f9179d1746ad58167071213c42bf88968a5b14745e844f18afe20c4419926724d6167c0d683b719564a645e040098012165427844c3ae962042004c16700120e24408950f111900260b3883100120d6436181551432353c1b98eb688530eb457f43e388de2bfa16ac197031a1434b7d42c98f7e3012117ca29020e2f520b3cd4302ce08bc2ae8779059108be0b382d502ce08bc2bf855d0b3220cc3c0924f2dae00b441892670b3e04a4087829107c62464138422f82ce1574ad5972c82cf0b446a18429045e10a46a1855d2bfe56ac579412b821e0ec41cc855d0afe1664af297372bc620c441988f700a21e044f08167181204aa214c2d108521574ad5884119d110a628c855d077e57fc491857f0aba16644198781073235f4af1805113c2059a1eec3b1073a15fc2cc95e52bc620cc028878113c218f40d243d58eda2c12115c5752cb902162bf859910660e7435589e111b10026004808507122cd44084085810a350c11588ed0aba1464165c841151d08ae0428d430aba27ec2ae857f0b3208ac41987811062499c5f09731016657fc1488a6511260504138c8412cba0094952422babfe289a042c085045609c428c83d505b22d02138c57f0a2a1464af68bfc845702146a187790596187a042c22b126a1574aff8084845715741ee8d430591021616c8b36801308ac00480852b562442042c08504e20f7e2bf95ec84e302141388155001214346a184cd0d5a39f4479408584560214ad5855d103902161388d430aba2b2c042883324a22b0a138d5ab04e10f5628695f70d7a1dfa16ac519142909c6138855d045615fc4aa877c84e300241158d43045f56ac4684009801208ac6a1822f04e256ac2ae84a705de29e444c88d9076e2972138c55d141627d432c8a010baa49acabf8710845f00242ae822b1a8608bc1cf835705aa15fc2cc8833107a29ac2bf855d0f02257c935839d1ab639d416f83d504e21f641db87f687ab53e451842d59a8600243e9422f8ff215fc4fe4009801208ac6a195ab045d0b26aff8aba810b1e04935882d251602143568710845f1574117857f059257c42bf84a705de247446c83b72dd108be1ee8abc801308ac117857f00120b241e08357073e165448983d4859357c45ee4009845e15fc2ae8599106649ac115800905920b541ab839f0afe15742cc88331ab60dec2ae83b71afa03541e0937c85ab15fc2ae85991066) (q (ReplayFast.packedGroup 6 0xa44085800902560e544299743005a04fc0a4d267077e070c138412b908231ca08fc00300ae1ac400180570aba15f42cc883124be2c14065d27f15e501460ce81dc8007051400182d10aba2104444400380a204ac2ae81490afe166441987810762578caf284a70012165416880030716032c92796d705ea02a42439067023e023ca0f41498012015c15b82d10b3a20f43f185e91575014609581450aba10fc253857f0b3220f43f188330f020ec4af195e505a2000c2f4924f2dae050c04a88c50ece246402a400380a2002448a924f2dae00b40948149012a000a0a2c55d05a2015c4ef412b82560f8c2ae8057028a0f9458341458a321574004831d028a0f96616801d19d105162bf859910661e04004967b01de0074639412b87c654bc1f181450012157402b831d0afe1664419878118ea214cba1813f02162f5c05980ab0256247c31383e5041a32944d0857f0b3220d43a888370ffe20c493383431b9e1a1c3808cf102b61d6c368842b0a0d05161f1855d0012015c18e857f0b3220cc3c0883124ce0a44085967b1762256c5f097310282051413843e58c6a432a1f1c3e3025615741f482d107ba0f921f4c3e900120b4428c8bb887d30e3c2ae83b10afe0fccaf18599067a056c41987812872068a1f1c3e300ae0fa42ae843707ba34e21f4c0090a322baa1f1c05707c6015c2ae843708b909d62bd85968257015c004850d04ea157409584030afe1664419878107d1100e57183dd160d0fa61f48bd72cf62ec21f4cd6717c233840a38c70825709d42ae850d07d215fc1d88599107a1f8cb40850d0aba15fc2cc88330f0257941d895e300a220c4004838f07e6068c0d2880d025200b42018095025624545da8bb70e8223c4218877b1aa611fa1f4c05707c6157428683e8863b1574571831d0f02175222ec5990af60f74590443790661e04b3d83eb85a22b121f4c38b0afa24ea1f1c009056d0c76b3d8b0684eb09d42ca889e856f0b4455c42758a1a015c2ce883d0fc620cc3c0883124be09d418e967b160e341c93a42758a1a015c2ce883124be002413a8ae324e631ca13ac5950e72015c7f7800904ea03bc15b86ae84eb165439c850d1c2e14a40f1829104ea0f8c08d84571e7242b420c90bd08ba13b21f1d4cf12510c762f4967b05a22f22174c1590336509a13ac05700122b946408c6f02562eca0eec5710aa610e4341405783ba015c1e18bf11ad62234980884484b3148c24d859102de140c9e5861d03321c1499a843704625d5a12bc4cf145107863528a2e83bb015c48d41c186861b643b740d38306103205bc27722d9015e06984530b2a015c05b82e917960aec61040b780ae0f8c2ae85790daa145462a82bb03c1015e13a80d308a607742ae857d077222b41f1837d05c20fa41f583430dae55cc666831d10e621d443b887902b61e043e68753100e4cdc19c80d500ae02dc5d4846717ed02de0e08395016e096412b81a70f3a31343fd87c7270611ea1f5cbef18c231121f4cbd918c230ba1f1c59505d10c761a182e111710ba64b1816902da1e9c6bd427581a600241f5837d04ea114c174881908ea0fa466042e981a60024229827507d60df44a683e326d509d600480d307d60df413a82e9063a114c2be855488a7148c229431d81a600241f5837d04ea0ba426986e30af2165439882c50d121374a6b820309722d5c66242e9984a31442ae957310f2201c3e38c3e84eb0ba400480d307d60df42ca8689095226b42be83bd04ea35ac1d185cf1b760c744398a3913a659e45a142758e7209d426e44b98aba352c43989d30dba19ec8a681f1167e145425c44dd8dc61ce44ea44b98af219f447f44a98012034c1f5868906fa16541e48739099e1bdc13ac7050ae2066413a446186d63a42174c00901a60fac2ca846105d212a46b583a3175236ec1668b5489531c142b88199185e1ce413a42e981a600241f584d30aba12a460e8e2d05d112a600480d307d6157436e85151a2111863828571033216541e4873908c212a413ac5912be605bc291849b0a061b3c99a83690c3a09d2230c4d312990fae2b8846112c603e43d38d1b07d6150c0b68169051e05f41a98045299e1f6a254cc2f12723132229c49b0c810fae23089631a3615040b6868287d349a41f1c68d10e50f5633c83ea859f150433241e18c362f1a069c3d51ad6078406983e30aba00241678bb907cb2fd4928883d0fc617a45e440d387aa35ac06981e114620b4453943d583c20f542be83e51a32145453343e58aba57bc9288bfd1062497c6a58bc887c72f5caf78ce887ab034c12642e98a2a167a126c66b004d0786069824d0afa24dc0f080091ad629345578bb083c3002417481e1177657bc64741e18afa002428795f1176e07845d742e98b7e009a126c0d30aae09340a3834d07d109361c78009049a0b3c3198bae849b0e3c00486331495034e1f2837d01a609346b583d5198e2ff468c82e918a50f56069855d07aa137427843d581a60f94126855d0c02130a126c37d049a0f541f18c2c87ab0df41ea833f09510f562be95f307560dcc0b795f50aba0fa41f9813d0a1a57041ea818e849b0df4229824d1859114e2298bfd056e314a229c45309532f2415b8c1e88a7352c92a85e887cb034c004821f0f4e03e42be855d07ca0474054859b25ee214a1f2cc670972) (ReplayFast.packedGroup 6 0x36c5934149911e292209fc2c705a60b64599412ba6563c6c03481b2823f13543ba40f5a7a24cac077c0690239039e299847881c7199ca3440e1818a199c1d492c4810b49ac3c0839d1cea069c32580a928ad015e00b82b6808305bc0c740258dce57d200ec003003a009441d80410aba348c5df8af50dae28fa020c01d0006009441d80410aba21041df92c3147d01062ae8b010d4a2c42012c57d000600742ae80250292021442080e100ae006463f8041195d03862ae80e10dae5d72070cc190a1632b2042c1490afa000c08f8ae515ea0c1c00c804184aa3332012c57d000600941d0801d0aba16540208d6b1ba636ec16a8689098e1b8c39882030c6a03d49958623010a03149d2807b00320a4c12a8231199a130c93d8cb119660ef421785da810b16542439203241e18a468a4025803a165439c8689088d0076001801d0b2a00941d086db0006097400c83c12b5615f441d855d0b2a147404295ff0b2e2bdc570883310260b2c0708afa810b15f42ae812a804b15f4001801d1076157428e95ff0b2e20c4419883d24be49ac3f1802505da038c1df92730109038e2ae82f5000500962ca87390006097400c89c6803b0074085851d01c6039c2be855d077e578c6be8599106220cc3c0802481cf14742ae822e81c714742be855d1ad61ea428e846c803b15f42ae810b0a3a0c3c2cc883110661e0400e83bf2bc635f4012c025054e03ba012d25f1abe49d4933857d0aba0e541ee88532e86070c04a802d027e039c0718024803b15f42cc883d0fc620c492f831d2676007218ec2a715a10c3e28e857d0aba000c02085992bfe20f43f1933b1b2e305a183c30715c9015e0a4805715ca03bc93e8c7e80af544c2ae8923060e0c3c23a897300ad0c3e61f927d1a050c1e58b847515e90bd617a8b0d1d5a2b8a17ac46f127d038e23880e901c61ecc3a584e10d361262176c51d256615741764085810a3312176d33b11a50b561d083c307a24cdc0b6816902fe36f2165c14707da0cda15bc3591a922652138d37d0239038612e801907820e8495795372b5615cc47d864b0e2a00040118951027203cc07b80e1047a5aa42c941f387f65c0a028c0510d050056289801483c3146c216407181ee01c20eec3590aa1073e2c195d283371434279419381de30520a4c2ef121d04e609c82ec8253134c4c840e18e0a2702065c19b11b5019e38381f2808320ec1be40038082000c2ae8b532eba1b5c5e34057acde116a020c00300ae2afc2ae8ac30f8e20c492f95731575000e0018067008215fcaf6855d03b9019e020857f2bda019a004cfcf20cd000e004808f00060d6c0208595081a0eac2ae839903c20b54286813d01c100260858041001209c42ae83990196019c5af81491715032e02082710216032c25380090b2a0adc0c981cf0e6241cc275850d0251064e1cc855d0afe321433883bf03250ade13885950c6a1cc431590de855304649be4271800601040658009074615cc31a95910aba0e6413882cd088215742bf851d01c2166441a87510c4e41ac17a889c84e3042c033855d108231fa033c51d02510106020805700ce15746a0857d2bee5d9c50540678006015c020806705520e8c28e859d1062497c2be8d95255e1982033c8a113fd0106154808f00060d6ca6b820d0196015c00485950e6210341d183c11306019c020855d023e1afc2868d6d04e10aa602b82cd154e2aac36b83b90aba14745a74067811e094c1258615262a019c08e862d05525cba117c57d0f522742020c08f07460aa40f68007000a010477440cb8196015c1178ac50aba276a117c0cb045e0f742bf80090f8220c492f9573175d08be02b80cb00120f7455c40cb80ae032c11782b707be015c065822f056e157416542b7940a57bc59042758cf626ea138caad054e4abc56a422f8a3208bc2ab8886845f032c02b800902520f744fc41dd908229ea0a2c3f7032d047e587850b15a5032e08f81450196077428e82bb187107862ae857f05aa065409e815b27c22f820a4c6550ce2156c3a781491d6505160658057023e1474589411f8a32032a087c2cd156103862bf87bd0b31032e07080030196165439894d700ae00240878399023e0c3c33881cf278a2184183925f2ae62bea095ceb71a79032e070800900ae000c2ae80cb13b20e8c35b88c3028e04ac13a8af8825720c4419925f0f863684ad78acf255e2a9a065cae10dae032a08fcb2d11862bfa087caf115d6279c57040e1821604a2065c59f15d1000e065855d000603544f440cb81c2015c2be855d160a166c418925f0195038600181450afe03541d881af0aba57941c7857f0ba500766d080ee8007015c001801d0afa03841178b532bda29c2070cabd160a57bc4fe401d800615740a2810f05a20782001c01d0256047c00180e117a62e841468bd481c315fc25d82bb18510076095811f000603845d0855d003a2f52070c0e10256000c28e82bb184d038621f812b023e000c08582710afe15742cc88330f02002448e8bb11742214cba183bb005a35f4af180e10f1d09c6085811f025315fc2ae8599054e04a2095c12b000614b40ee811e829300b409f814910c10776148855d0afe042c2cd81299062499cb2e88330f0215741cc8be12e6202cc094412b800604ac08f412982520522095c55d0afe166441987811062)))) (q (q (ReplayFast.packedGroup 6 0x53e411541af873a54943e78eb310c200b493381c3035a1d5c0d7465ba17a3ce420c90ac8c9b194c2354045846e0114010464586d65202274c17f09d118f620593051bc5147e21087e51042147a001c0032cf90d16001834488bf000c22f401f8006007a319c0030fc1188e00189b88c3f000c4e1431980060c6230ec003192d186e0018e408c1b000c4d5460180064ea22f5c003130d176e00188b48bab000c53445d38006291a2e8c003175516fe0018adc8b3f000c62e459d8006345a2cdc00314ed16660018a8a8a3f000c28f45978006308a2cac00318d5164e0018cbc8b23000c65a457f800632a22bec00319a115ee0018a968af3000c5954577800633222b9c00319e515c60018c028abb000c685455b800633da2abc003162915560018b1c8aa3000c57e453f80062bba296c003161514760018a088a33000c67d451580063392287c00319b5142e0018bbc8a13000c64544f980062962279c00318f113c60018c9c89cf000c51a44e180062f3226ec003180d13560018ac8899f000c5fc44c380062f6a25ec00317fd12ee0018b968973000c5b144a980062d12253c003156912660018b708917000c5bf448380062e6a23fc003171911ee0018a1e88eb000c661447180062e42237c003152511b60018a9e88d7000c62344678006313a22ec0031861116e0018b2488b3000c648444b80062cc2223c0031a1911060018d00886f000c540442d8006320a215c003187910a60018be6881b0efc2c5850910e61e346af81ad0da2295a201c94925390fdeb70928681cf19e41fe851701cd0fce04e811529a50f9658683af14f2041c67743af800633ec1f283af0a4a33e21d7c00319f60fcc58694db18660f942868cdd0b061b549b5887510ee33bc9778753075d0fce6778cdd07fa0f9428683e9877e19e436a80e687cb33741f28cf90a2e0f941f440e78b021cb443a887725de1d4c07384e687d333bc33c8cf90e661b54916886524650f9666e83e919ea146c0018cfb0e6616d42c685b107ca33721f4c003129633ea0f9c8790f2621dc3a9858901d61a0435c81f309050f960018cfb0b5615ac67a856d19ce0fb48d943e386d251521efc003108d0f76a5396a300064b5a179c00309f1050e0018add15fa2bbc6b18b30824f000c00a8cf7000632a400f8c790772000cb448cfa812f15a41c8801b1be2224409387dd0fbe1934329878126da050c17987d1012e02e43b382c50e7d0e2e42481ac86fb000cb1d434d9882536c58c42f9a6d64aa46a58c1c856f15b422541bb93ba047200ac2d10029058632281bb0019028e1d88569071e006c17c897c802b00540b08003099e5aac69080a329b60b1462d40a387662cbc44280a282c3000c00a83b3056e326c4b28c9d177a1b542c1954702c221cc43c87810f260df4577883b058a064a15bc015056e0e2c57694db06990ade39983b30b060f7c1ee897b1aca0ada1efc38f0766551c43989e110f21e4c93587810b061b540b095251cea0df432583df12f6359464343df95ce2ae424284590c050df61ce856907660df21eecaf10c7e31b21bec9bf1b21028e7638cce802b0df400a8003003e028c3358aed0717221463440a387ea20ec99586e301460d361628c1281471a241d986d52a8e21d43a880a30cf247c41fe82c51815028e63f8c6501330d1c3b74015802a000c00f80a30a4e36641c5834d099e0f7c2c583dd0522042c04c43df869a0e2c9668b2281c3023caab40a3869a133c05180e087bb173c32440a3899e028a070c65b1a09028e1a6810b07ba028c2e786790cf603846d68d0e8147162c1a680a287bb189c1a68b290f5653cc4544099910a36b465d40158006007c41d8099002a0f742b785cf07bd00561a683b30daa160caa3801510ea1d443b782c518710266001883b003e15bc29383f52656366437181a9021602642e783dd07bf0f7c1628c4c87bf189c1a683b307164aa44398877109a0b1434b8c210c960b842b243dd858a30ea1ddc08f1f5102661a6868907660e2c36a85832a8e21d443b87cd0ea21d4c16282d70ede306461a84c7186e0b84ad196d32a4e47c404c860d10710df61be8bbb07661b542c1954710ea4bbc1dd8bb90922144c2738bb707fa2eca1ddc0030766551c43b8753003e15bc2938bb70cf20eec5da8485272a2ae431f8bae87772edc4988bb286fb0eec1ee862106f90f76001801f090a149c262857707160d3426792cb17ed0eee001801f0776536c1d9834d07ba1b54aa388750ea20b143b78ba287bb0b145d443bb87660eec56386d52a8e0d3443a87510ede2afa1ddc10b07760d342678bf7051a36b21ddc4cf17dd0df62678bfc866f0cdc57586b315e10cde35a89b0863b3cd486d90d108d6420a043c30f010e35cc8be86f3247d0c3e35688251ae6487c37c917e83371c5c0cd971315350b5608282d4860f0c1c5ca86b516c10c1e35986b716c90bd6001969e85db000c5238a092b522a4a16ac6890916000c5238a0912662a4a165ccd5184e14d466942b799263234ae78c98833f19e40cf42a78b1e12f2149d49d0e1d08c61a1950481f7000c07d422f800652da098c1312e5108860018cec810319ec110401d85b623f2001c01d0006020437181bf000600742f542218cf230aa101d6c513f9037e50580df15bd0526110814883670ec421440df81be) (ReplayFast.packedGroup 6 0x148417886a72a69125e22188b708d91256258851e880b009432243f5880a39d20d7c39d07ea162c2b38653073a206c0d744938cf219ec5a84461a0ce5c8cb1a8f4a889b125c7db8427083a472a220c5ad21bd10ee86c8f33281642da215c53928bd100626b84d920bd0ffe2b78a9c87eb162cb5c434d8dc63454006421d8c6a087218cc67b0cf2310217fcc3f051a340a17cc0032b190b3e1f093f0858700545be8aa916ee2de45a684310ace1e5215bc38105fd08be47a95c8845715b4b22956c843b0c6486f40a784be02ec053843b0bf105b60418089023604644718970824f144c2488630823f0ecc69a40f9873a15a435a829281e3163429284b681a7007c39840c3a38a078c91e865f084a13b49e88faa817b1464162859e813302642e882c50985026615d82d108b90096012801f013202f4061868910761e9c4b195ab02da05a40c18737045e4b9c104821d0455030e05e80252a96047c06140bd8132009405e87a7011e02240c0818703160d141e1933707a206dc16783e0817b009405e80c30d12087c09340c3804a034c00183c501f2258cb008123023a0a3c061848681a7009400f873721d102f60128019078635ac09580bd090e048c07c80030d12473c7c28419234102f60128099003e034c06180bd051e4cdc1f08d6b07861cc4294846107ad034e00c8025023a03e434480031ad60f0c09580990786007c06981b712d603c44518671274a374a078c78301e2107c20c91b681e3478c2129192816b47a434a91e281330064012801f013235ac10f95f50c821cdc001868901e2128c91689711f56108c8e24099804a02d400f8731013108be07c94cf1aee5af2105c2c1057612a204cd4d7013102d60128127004a007c39b8019016a047c0ca8f1b2831047e3d3808f068902d61ac809986321b8c11786352485009616180b501320fd405a802529b6006433d868904164cac3718895247647c431a808f238610647d440998a4a022a00cc34d05860d3405a801902de3364012867b02b6536c3448f1b19aa1b8c04c8cd70a4e0adc08f4019869a163c0da80d5036e0eac1ba80b5004a0b1417c8cd51aba334c4bd80190e650ef62da93ab0b5d022ea6d83f52bea05bc255864101e2254c251802112e201040ca804306ba022ca4283bb8806141a1a6c34d08560eec41d84288777164400f844708820e6eb139298869b007c223834d088249a4439926b2532220c214434d858a143a161c2c50049082e05a80250c4e18a410582c516e9082e31394db098e1a24874834d07ea023c31294db0b1e0b0c10586e303ba093c292816f08a601040ed874302b10b0e1a680b50e660ea4047955907ea536c31384c70d1200941dd85ad073657ccafa82c306ea045c98783e087374cac162811f99b20e6c66a8cd30b021b544398567086247c408f922a8777189c16295cd241d0d3601280b50c4e0be616282bb17a102d66b58025077a19ec1e180b524b635d406a89a32d460eec1a6872710ea21dc15d87cd0ea60be44b485871796255c5dd43bb8daa0aec405434d877a0aec5f28be92d122eca17ccbf717f65a245db40b59ad6536c3448635004a1b8c33d81bf21b2189c3148b86815b1b543b840998daa073c40f92d2804b536c34480b5004a15b424295c90132307461b8c4d1a961b74439887524d61d44a7c876f18a20d1c4d18c2a813319e437187f3241d009601294db03520d3404c8c451ad657d43418c28813319e4a6d8c1b016a4a5443a92ef29d230d2012c0b529b6157c0128c1d0b0e10c404c8c21092202b447285c8815b3084b3289a302b6205c61240999ad657d447280d50bcd0096a6d80b5004a02b46158099189a14942558c0f067e0b8461b86270f910266a6d8025016a02b461583b90dba0be443a8751013230da056d6651ad6268c0ad8c4d102e3142012c3b9015a00943738d74815b10c42c38679077202d42af8d5d01aa57d46c080b529b602b461d40258cf20ee405a94db0776009461743bb8862161c2af8d80816b536c05a83bb1896536c05a83bb183e0ee40738c530a4a57d415b80d51aba310a1ddc3f529b6149c229932b0dc60eec60e8c211c5a26121ddc6270d120eec62686d70a2e487c31a808f0cfa1dbc0e0833d2512303a1ddc6270dae19e48f8922b247610741dd8634816b0fd4a6d858f183230e41dc86d7105e149c22984850dc630ec61a86892656131c61b91f10b06551c2b3922b0862047c43940ad871e0fb42188567136e20042269555016a02b43278651255219e42c3887310ee1dd44f087530926125423c83ff080220aa341c0d529b6163c0d4819907660d34b30867910e621dc3e187530d063124382856f186a25a4a7f8c45085e154c60d849b18861494255868518191a0e0d4834d2cc221dc3a9867901aa536c3418c4512d230d2341d4db1836149422984ab188636e460641af8ca606ba33ed4f31a9519de0b5814d2b81051608a814481cf1b5407346718b8258ca332c9cb1582195458f4599937a35bc2cc865709cd1986330835b0c6a1d7a330c3c106de0f421eec6b309b90d3e95c86ad0a3a0f74253834f2a421b5c2a84143803e112c1778569028503ae22c853f01d6064a306c6450c1a0d1c1ef85d48c8b03ec2cd422b89160b442544061874a0e1c45f8061018219120e1c87310f236443c0926b0f26)) (q (ReplayFast.packedGroup 6 0xe2c6eb425184a2058c1a3838f2c864b1a128c25100320e3c58886790f620d1c0b1426384d64904131924c84d709ac37486f5246509ae92186eb2441098e377923084a322140b142318b160efc933925f2cba1ca4ab7815b0da204b40e241f1803229b20e3cf152062109481c41c3a656003c008826a834b150c2d8416785e22504a19416382ce327c0e1801902c62bd20b3c1a5195a070c2c8810b00322bd40b38bbf0e5e06bc65b41678b22070c0b38c19034a32b400c81c6834b16440d281c38386327c2c881f1196e1cbc52f82312a6e0b1c60c423194be0b4c5e141f1873a297c0f89497195907c60f88af50ad2070c64f8a5f177e32bc6f6927d0f1a30643c094c12bc22f0a0f8c59103c3163c131815c838f2bd41468cae83870b6c52f41638b22058c65681a58ada12140d0416382c632ba0d0d5c902b9058e1c7816307663eb452f926505ae0354b5e8b6882c716440b18485195e041c52f4163995a0ecc657848924ca4aa406a88730f02316416b80a9299e2da20aed52b0bc9050e1ef805481d74acc430925f0b2e49fc23340138026047a04ac3a110b1004e00f8731012a01541d0801f1ba653b41ec83570026064c2df85972cde167a009c3d906ae007c07580130af903ae1d083d707560f641ab94ed1ba6007ca6b80eb089613c4458848281d7535c0a1853f0ad203aa0a1d66f028503ae36b8d632aba12e422c80eb10ea21dc0f886810f9a1edc15083b4802716540098474812b042c6e98094817302e407d411f80aa03ec04a80b99ad60bca04ac0950aa201541ef853f072a18cc07d80b90efe21544eb855505a60d3c26a40b98dae0ee41a182e124be1f2c11887d10e4e0ce42df82552b89025602a8095020e11d204ad48900aa036c06e846700aa03ec06e83df0782598c22c40558bb6071c28e85d504a20bbc02a8569073a187c0e1955c80ab094408f81a1038e11b4408857b0a3a17541db861f0b161ca46c8887310ea21e43c087fd0ea21e4cb2e815d02c601541cc84e70e4256ac16a40558ac6176c0d281a3005a0254516805508f6363c3b389e50ba610dc31381e12a2a02e4194888a84a3047c0e384f9072a13e42ea851d0c3e171c17641a18e7217540e3851d04e21fd423683a30c3e162c9fe82c11b2a19ec6c8802708f621cc43a93b906b61e043e6825109f20e242bd856305360e640d084e68537158c6ca88750ea221cc3c082c108f6068c0d280a9054610dc273862711160ca4a8a4251876e0e54170834305360942151c355092d09c60e3851d0ba60f04b3195ab09f1071e0e0811f8b360e3c306811e838317540e08d6b004d07060e383b90dae1ca443a87512a9613e40e0843684cb3f6c7f18fdd1fca061424a8fd484c714940fd421d8d860c8a0f2c525031d01860058060823f166c30f811f038f161c23741bb8792005209cc73b043904d653a840e822b529c12e83c12b5604d408a937c826b059c0f195ab078209741f392d1074206eca6d81c70cc203dc46e838702720794131818f026a1a9c6a6817684c7257430294a505090796079825d0b5a168c2d481250aa603143238a1d0879071e12e961d2c5a048cb6085ad031d0456044811512dd06ee1e081bb04ba4b3cade83a12b560f9c293856b03c618d43af838712a252d435180f301ee24320ddc1bb276e0f040e3836d07a2098c1bd95bd29b656ac29392af0856079404184e883cb13ac09182a3151218d422686e3001a4d7c4318b5f1716369455541bb838e098c1328383070215ac0b394db090a16b42d2843d0aa6127c24d8971037618240a9818e837703440dd41c7838e09c40f2436ba5f22502138c16703c616942d694db078256ac11282a9031e065cb1683cf0cc203dc1c385c9026a131c0bb422586b624820f2c1c70ad6149c21584c8838f071c0f28d1b0782540c11e41e5838e121409180f71a3608f20e3c3c1038e079407b9503023907960e383c1029a054c4ee94cf2c39071e1e095bd29b600fcb9780d101e65804b0e946106b6149c04781950eb221bc1c686c70569059e1e0953707b20f5c1b5836d06b6059c0e381e5029a054c4ee961d2e5e09c20f2d537078256f41ec83d706d6059c0e3866f06b618d4adb8f49030a0db4b6087990b9216ec13c8bb317c622045e141c787b20f041eb836d06b656dca9b95bd29b60a440e3962d030605fc07b85c90c6a16ec2f38673204a181c2d8853903ca01f408084110639079606a86090bf20794112460786b618d42c686e317e5179e2b58441a8a253620e3c3d907820f5c1b6835b038e0aa431a818f0a4a2a242dd852707b20d6c31a83c12b6e11043148b8516be22045b441c787b20f042da85270316048c06a852506b62a24adb95bd2a6e179ca6d81c71c5218542dd82250bf1071e54483c12b6e19cc3038d59038e18c4320814716c9190640a90ec8c632ac45c98b611b4a2e52303c6730bf212cc3b5460391ce4d7c2fccb8515562da43698b8682cf121430181670b6a15040c1818902751726993932884331724285420f8ade007a0e3c2191e3a01e60e3820f00f1179e0f286c9007a04922e8d0f324e5172632a84f08b031604ba88b8e8b0319543298b3c8abf009422545298c0e509228fccff0cae2fa2289d1d3240a105c8d244d9a85e16c226bd15522c210647ad40678e3e4bf403388d6898f) (q (ReplayFast.packedGroup 6 0x1b0c05f801911f60a2c143824501760304180826108162a2440794410b9610f42a98015112a0204776426184c2172c20480cb004109861b5932883ef007c0118485041e0ea438286630bf64bf414385a5056d070e00f80610386163410a95f9062e07dc02b4215803218b420583008387083c00f8023090a01140308705056e070c2a985b1003e008c24283a90e2a0a2c14380bb062a508c21e41c3803e008c242820f0e0a0adc1d4801906ee002cb9f80010c960a1c6f39297048a57e4365890308161a7ca594045808a018402b4045808a1a8403080bf2632085436581c306b9085624d84c103ef3c6c0c741c3841e2a7448340458046007c10783a903ee1a842a6854100c2006424287050d860c3418b83150d820a1c1ba825f04c2233c1ac86350602070c20480cb008907de2a08061003e083c071c7150b61018600f80230032121410783a90e0a16b42d092fd0c9619743318001018612fc9a980610d96226c12e8315050a045c53a83591ae1030e14e843d014a0472030c20f0752008c00f85ad25fa192c00084850b420064382806106ea097c3a482b7013e12fc9a984ef023a06dc08480690cb5018610783a90046007c2d692fd0cc6168405f87050a4a0064030828501ea34a42dd40618c96000408b829d00c206d42a984bf26a613ba030c64b000202ec14e8553097e4d4c25286cb00220f1c03040bf803e008c10783a9022a1cbc6b7829f055e56f4331837506ee02fc071829d050603c41ad835700f21684293950880f318d400c8301260a030c03c8492818718d400c83010d12030a0eec6891f3229fc86540e780224caca0c40e38752008c00f829f055e56f41ba80bf022a268c142811d062a0d2c1ad9472817f046c1ed82848047007c01180bf0e5e0abc0c585b4817f038c011808f003e18d410795c927a2006405f82c507660b5c5aa80e716a102fe3448081017d038e011808f003e18d410795c927a20ea400c80830112045407180170dc6144c44a8015029623240ee818b03020c7cb688b830a821c542d941dd811e18d40ebc5e10031071e463894c81ef00341a682d71129038e11b89dd0241019e11b81de8047008c107819b153a34c401180578d7e0062011c12301c6007c107810b075209a438281dd0522045407980f7001609fc011806711560084ae481250dc6006417281c703e22a7431686350bfa17342e58615041a015c365843d002a1c8c10a8553112a0a0c09b805905ba1eec3dc84f70f46075c0fb90f68307135c00c4067804609fc0ee80f701e6038c00f820f0e0a57246a4812505ca03040f882e9153a1fa4316402384fe077407b800b003e0ea4079825d004a035410785410b1a168c97e871f024a198c11b828300ce008c15281830276062416582e50496180a165cd4905a9060e0c182e504960bfa033c3a906e60b9c033427f8a4e007a0eec01f0a4e038c00f820f07521c1401282cb05da0c3c0ee87230e3e192c32e85a3000210f4092855304fe008c35495c9094907761078025061e042403481f1153a3b2416a81f103ba18d2187c0bb02490bfe31a81f085db009400f820f078e1cbc42d86e30d12003436a86f685ab57e431642cb802e004408442af803e1cbc1ec421d81820872151c1db043b4ccc1a5419b833600620abc1570439071e00c81c710863562150c01f0285090e107856f028504be2a484a313260082053c03d00c653349e8940b0b1a149409783a503b20244090956d28ca00840b68823014e152414588f90e2a021a097c40f0b8200f40f582430b9a4f44031940b299a0a8409785c10b9a1b3404342a18ad6126c0968179099104be1d4803d03d60a8438a86cb051604b44ce812f10450a8612180868537006449390ac851f0ff400c428d85a60b6425440eb81d6167a138c6270031094636a8026842b47448d184191f0d07ee17892a3056907c6473801883c30c0400c416387da00620aec0a5117900660ae801904a207c4580816314da143c0f0821f059507c600c825102c629b40838cd482c7058c0ae41c18d660a4a0b1c10b04a200640b181f11601058e00c82510a1e14942c582510032143c2c681630dae52246af80d510ee21e4ab687530f26334cb2e815b19aa0a3433c84311712309a0b3c5210b1a28ac0b341698216047a00cc1692b1e057400c80f102d2535433984b321d900660b48019055e10da00cc1690032155c0b1801f088e563cb37842c803305a41578019038105a60b481a18e5e007c08f416982c606846b582a302d2111c2c796650032056c6a5887525de073c68495d7105d05a60d08d6b0546058c1ce856903f6163cb32815b0772551cb448293102e0a84439926b1cea08540b4951d2a4a20bc3458c7c842b2f8c14d827082d30d5c1cf86ad2cca05a41e180fd1aea163c6b5819903c65a8c7448635051e0c9c18780a5070e16a429382148547006442242a190be551a14dc68b105d07ee6b5816305465a742ae41a1853607ec2238cff0ada1a2c0d041fb85361cc40b1815d0b1a14940fd8b0f2aba103443995d119f90a6e14d82a08547004c214429b8cb20e740b1873105362afc42b8dc913fe218408a925f2b290a860b18447162e1b5c6af88730f02359c5f482a11506045417f42a1a732275c61f95ab19090a6e1df8857035d09c628f86530caa2f7a135c5890762) (ReplayFast.packedGroup 6 0x10e0218357030a01ac0bf9665031618d4022858d01e2028c04080df0272432c1218aeb18ce3264160955d073a304443983c124d6372494c8c87177255b41d08960827301ac0218635008a028c040818b02fe59940c280f106ae037c09c82a1066e1ad42c58ccb2cf2315c16c82cd14b6045460042a180d6010c31a8045014602040788357030a062c06f867321b504e60a38243207d037e2b5926d0936118a051c18b02fe01ac021804501e20d5c0c29665067a037c2c682710272162c6d48b5b01462dca09ccaa501462ada06fc6ad24da0c1a051d2b30d6a219c3a886fd0e061b4436b824327922db2022c2710086062c03580a30dc64f4431a817f008a04e4242920501be218a09cc63527a201142b6808b108a009c333887e81bf121406f920481471b8c138806b0086028c31a817f03160a94006886301bf0b0416687f3022a202a051c0430c6a01ac0c580a3108a1b8c11582710daa487a051c72f2a3d010e035817f0316061402193f1014604e474a40438c6a010c035818b030a09c480f90cb0542037c1158ab305ae2c22150c27105422c1c16b8ab0854312c4851426593fa0b6455441e981622c0a0d4c1c50dc601e2021c6350086062c9e882dc8087062c0bf806b059e0a8c31a858d030a0b740318d89299a50cc98c840f2bce17044d9804301120a8408c816d0e3a231c19681e905cd04d69af8b328087062c31a82dd2632018ca1984d303520cf495a96ed04ca04d402142dd85ba42cc86581c321450bbe84f825f217d0bb686a90ad04be437a021c8c726be010c50742e7a6be09e459942dd85ba07dc12f909c85bb42c40ee90a085ab54a4167c53911ea533469f42cb9fc63f7c0e18fdc856f47448d181c323f90a969e880448547163421586170291069629d81a4854301ac0c5808302fe55b42a0813306a65b441ae429d84e2432a145c271050b090c86542839476290452194fd149104ee09d8a13058228f209dc2d9058e2d3209cc185031605fc03580a30b1e06dc1e2961727e1028e2c781b706e64fc4044811907c210ac09d406b85e605a402a813906ae004ca0f801f0106028c0bf818b030a01ac31a828505062dbc994867e850b19cc30e892f1a4d0a0e24d84cb0a6e262209cc16900aa007c09c427f80264acc28540a3831609fc1ae833d091612641d6862301060a0c25382a109060bbcb6f80a30b1211c2141c2a109561cd417a84bb0dc611c4995828f23e909fe08f801f090615a41ab84b90d6a004c25484992e66218492f827f2cda129a13fcd6b1a9612ea00cc42300310986212801884bf108400c407580ea0062121c51b003108be1f780188457145c00c421d8a22006210ac41f0031083e20e801883ef106c00c41df883200620eec4170031070e20a80188383109c00c40818c560062028c52300a10116040804482cf15840e04161868e590a0a4c525045d04de32585988267121411541278766049a029c0530a5104c663d801e825f090cb9041298252131207bc39d0ae9039e1cb871281c74f44ba4819a81bf15ac24d84c88197052406f40bf890214c423e409f85ae0b441628b32811722340e295bf1089014624d894100a10206200905b09ca487a03cc1611a8901c612e83a107820e1a022d05323aa136c8f240438086269c551404381b603745a840238b1a136200bc45726690056437816680170ea4382801f041e008c242800b0236046400a93d1081e16342e580cb002e16c4053828504be25c200bc01f0016005429293d0802b006431380150046007c2d6800b011e530a00ac01f0046002c10780150b1a16c41d484850232046c382808f0112020c31a812f056e140c145817f15ad0056005808f017e1b8c07b400b8016005400b863d26325d249e6834c802f015c0058015003e008c242820f07521c142d685a125fa1c7c325865d0002030c2a984bf26a613bc25281330319002e00f8525003e163400a8023090a083c1d487050016126caa282b703ee1b0c00b866901c6599a00bc0190a024a74180400b841e007c01184850b1a0064382800b002e0044065890b0b86172c3f6862d0601002e00f858d041e005405f83a90e0a022c0cb8195008a010c0b888cb1af2002c4a2811c808b007c2c6820f0b620ea400a80bf0032022c0cb8195008613ec0ac8d79060222dc31a4015817e007c0118019090a083c1d48705008a1c8c38f864b0cba198c2d285ad0002030c2a9801500c201c4250889b011601e40c784fb02e20c0411b8635023a091415181de80f30064021815906b20c4c31a83010812019a038d6e3042901860998137031d005600f80230752083c022871f0b4a1c8c32580010e0a121432e80c30aa616b405f82b5093e127403084cd04fe192c000801902aa00540a9817b047a0b3c03897491512020431381dc80c3083c1d480450e46007c011871f056a097404f80f50b5a015a022c0bf003e008c00c820f07521c14030804503ee070c35d86c304c216342d292fd00f2097404f80f5283101e62d2858f0b1a0064264804301ce01e2021c043043a1b8203cc58d04fe16942c785470a860084038931901ea5d245448283049e01e2038c17b00320c0431a8071026109fe00c800f01764cac14294910601098602281f70386007c130871529b10986022820f00c207dc0e1801f004612141d48705056e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc7b142138dc600341098d1485830b0479542efa3f247349979054837f3cbc0df8f2c85db0bb42d582ef21810c0e00f80548603097c0e191e085ff42bc84f81dd218107ee6ba89a30b1e0664290933508720cd4bad8adb16de0c940fd42eb86d24fe20e9c1d30a290ba679381c31ef90afe7cf825f1edd0a867b5825f1f3106fe12f8f2682bb18d416e41539e52070c793413fa4b20e7c1b9971b063605541fb411382261bcc3758ffa8227405437c8ffc80e33f0c7e6825f1f95005e00b814300e20d6c089814d0019044e20186e3119a50dc16e407182d2005c1ad83d90e5e050c038800d0dc62524b0993ad0ad6126c0aa84c880e305a400b835b07b21cbc038814302161b4409f811302a60dc41cf830d0ce5054e1ad88cd0b1a0f6439783d106f20c34b7095a70bf61b1425093290a0104fe08582a082270d6c1ec872f119a0fdc99882f0802f01c40b48143002e00340a980f1027e044c04a964b0299044e0b480f10172042c1ab80430ce60ba4089415382d2005c0df82be827f01c409f81690ad60e8400b814302160c042c6812d093605ac0ae83d106ea0ddc1bc855300a2054a0aec169002e0c0424d812d0ad6050c0bd84c8802f01c40b48143021604fc3718949281203c43af801725fe057431b8357079a0ba4876415d827e0e8405c810b24b20f441748043022704144bc40178dc603c42c6856b29aa4edc24d80170a9e26344259414802f1b8c24d93b729aa15ac078858d0aa6044c1b98375079a19dc0a9801708aa0f8a0a9c3a1282a515c14380a1135216f2089c6e301e2252492c93ad056901c60388143022618dc0a684030019053695f90970de64342089c16900e20f04ade925902862dbc97c925d012b00344bf86f30de2432a03ed26d2e2a12b2038c169078256f492c829102860d6c02181130742097404a83010b1a0bac0a6867300e2063c03e8101060e0c748104071874209741e082eb02f61414ad085d90cc201c20a6c113074209740b483c124b256f418082eb02865124181814c822705a41e095bd24b2050c08581530226057429e8b6f25f20bfc186c58d276e014424442ff82d256f4180415da4da0c02089c15306b6010c0b483c12b7a496433982ff028602e40858f3512f2044c8bc938f1f7d054e1ad804302d20f04ade925902160c0c0a686731e6a25e408993af1f7d05360bd835b008605a41e095bd24b2050c0a681530602163409689490bb24eb4707815d12f10c0e0b483c12b7a1ab417f82b50603042c4da42ff86b605a4ade925905d10bce03a8f3885d30b64183414381f60ba4009810b02860bcc29182d30a1612f444084e085eb1b5444642f385e60ba629280fb0cd60afe085888d108a0f6437195bd06b600341e082be857b0af407f42e7a34a474c0ef8f8882e702840b942c1a182098484f428d85820a32167ce2325390af698281f0851b3c9c79781dd1e5104ae16982db098503ee07d852505cd040e08181f7038646e2081d21f03ba46c207cc359008502e605c812b021603e4063819302060a340e241038b1e066429295f302de57d4b0b8e2f06d20dd41bc810306b205740ac818f0bc64dd20aec56b093654d40ae8552820757cc1bc83752bea05bc292858f2d22259c0ca80210206029495582cf08a60ba2146c0f909a60b9a0c9c10b05b604ea07cc0b90256042c6b5954b134621140c982c705a62eb45cf80f91739064e05c810b134635ac422954b02565a8c16382d916922d6407c8b4a81d703ac0c9412b82560b4c16d8405002635acaa5828d057a142c95783a309ba03e4270412b878a57cc17a812b2d460b9a17ac3c52be61b8c00686d5057904ae1e295f305ce042c1e295f32b7a21142c7812b0c6a0bd4968917705b90bd616c82d30c6a2cfc138828f21650b9e0858d5485cb116423a833f04410b0616090a303be42ca160c21504c2427215ec10b038a2234a6b887e82e7115c21e4103813a4e3c0b9810280cb041408180652cc90ae6047863481a7034c24642a5a7a20b9409141d383a60a942c982b9074a0d1c1d6839107961f7c94d8b3b08d6076415e847e85730eb47638508854b074c1e4859d0016245a0e9c1d3071e59d45e2423184621f72150c6d51089074e3ee925f2cc22faa09cc6e3037e138a098c3512a8d043e0ad966481c303845628139160e04c40878b2c826304e458380e1158a04c41d08afb06b64abc9678ad906e615a49408d6310e62bac503808481c3038450282b902722c1c2bc8ad907820a94ade8b2c82632ac407082d91409043e0708a050af21cbca9b82c715b103860708ac5021e074c5758afb05c204c459680e1158a195409c8b0707260cdcacb83430f8a1d4418186ff027a1434112413181c22b1409c8b0702620aec56c40e18af2002c0708b07022a2b64596856903a62bac6b18afa83a7074c1508b2d05822c1ca308afb15b24a04439926b05762b142b4870c85830384150c1d30af20a8409c8b0685431cbc3f541d395620a8458381d3165a04c41608ad883a7074c56282a595f60e6c59042a187d6074e2bc800b03a62b6408a80e1160d074e1608ab082730fac070800b05b62812070cb2d07660b4456282db05ae281455880e11636194c0e98afb1d660cf419f80a908862baa070c579090a038206fc01f0abd028e115828f07d101162b5872f0881) (ReplayFast.packedGroup 6 0x26e08f83f88037062400d404b803608fc12481c30136012c0c48f4c81371e5c00d82490bea17c4106809b1a5606247c7409b84923d0434888711e85012e106805b0386006c3d18d7f27a60a44019c249274e06247c8401b847e09242fa85f10be60834019803500360dd47bd8f551f4634bc9c087970f4635fc9e98291274e3e9a019cf131e223c3c78b805b006e34bc3cb87a31afe4f4c14893a71e31006e01984b5001209242fa85f11e7a3ddc17e8277003617b2019c4b5006a08fc12485f50bbe083408f83f90fce1fc43d1874d0b723cec02d8d7f27a60a449d38f42803710fc00d8488803b016c06c4009847e09242fa85f1041a419c186803301ca34bc3cb87a301360834124823f0bea419c00e8189006617cc1a0830d0be2039469787970f46012c3cf87ef03be40cc25a8309021a05a4004404b9ec6449c8c582f71afe02f48d04033803a06242fa9067049217cc9fb80331ec6468c818905102860a62019c01d07f6062428685f520ce17c42f985c1041a012c90482ef006640ea025c23f003a4fdc09c804b0bea09241869067041a34bc3cf8761028601da004c01b00120152025c04d0096413a09cc01d031217d412490670be217cc7c18f871e2a09dc17e84b50bda047e00d8009023d00762fa8249061a419c11f85f10be617142ef820d0272058c00e81b31f063dfc69784af0f3e1fbc1fc801b001201543488f8529765b1a0d9c1630272006489b91f91a5e1e5c3d182f723f652ec8018d8b0c1628ac8ff41638272467c7b191271a5e1e5c3cf87a30ec20bdc8d094bb04e63ffa09cc13923363d8c107918a827304e400c81df239104e67b881c31efd04362fa9067041a092418685f101ca34bc3cf87ef0bbe00241fc40e5871a467a069d12703be44b2066c34b2341026e7b18f711e96026c6bf80bd85224e9a019c4b5006502ee2d680d280f7521411f8871055900c600f807b091d00767c3801923f9002600d843f047e09242fa85f1041a1224833800904d226342ac82010f2e1e8c00e803110e2026a018c5c30b825d24994858d001e10f427685ae803b092411f801b00120ffc2b5843f003612242f982490b82086c4d49329068208342fa906704d208043cb87a3047e17c404d93a701ca0e941758a5b0062007204dc09b1ee23d2ca2d8f848137077c1a582f7225900262fa843f0912058c2f885f30b82002404d8d6f09be0da41b687590556031a04dc449087e12244de809b019e0e2a04dc3252652033408640099f060e34ba4832526520ad480280cd02220024518401b82c609242f885f30b82006c097809b017604e40d980bd06f506ce2f885c1074a03949d392110d220e5a09cc01b06aa17cc2f8812f0e6502f632b8653087e17042e28c0113920ad416486e508161b6417340bb8136006c1aa85f30be204bc0b180bb088a112439985f10bea17cc09783550ca60cf43128759017a349410d811710ba06ca05ec6570ca610fc60089c9063a0ad433c86d7059d02ee04d843f00360d540f185f30be204bc12487330be238242e185c106463e94ba493290032003c913843d2ee1026e00d835503c617cc2f8812f087e17d439d8487087e482c76286530c3602f46928e008037058c11782490bea17c42f9820d0176419c09c801f003606f430e84cd01360e341a9865309e1026e00f93f70e62026a0ded20906821a441bf920c803717cc2f88249017617d48338139027a06f400f833d071a0d0422284490ca613c417d81a70f021f7c00d835b0a3104e62fa80bb20ce04e40b182490be217cc2c682b503ca0e341a084490ca6195c1c5837106a600fc0ac852502f6389a1b8cc9900162ee21a9c35305fa077c78a41e5817606f612485c106e105d62d585dc8177092421f80bb027217cc2e08487056a4ca4a4596c103c902ee09c8163087e08fc2f885f3037a195c05d801f001635bc26f82b517ae0da41b68759058a0aac5d340bb887e04e40de86570ca611242228163067a17d42f885f3090e0ad46008d250436030405d817506b606ce1f281b31be106f612485f10726121a09cc23f049217c42f985c1041a04e400f871b037a0e5c2d6840b06290e5e124837b95220e320dec5c10b8a1b7c0058163087e112432b864f037a0dec1738fd12e5e210a1bdc5f30be2007c38d85c10b5a102c3ac86912456070c8f841bd8be617c400f871b0bea1704348837b037a419c2d6840b0eb2443c0e19108837b182c00f85c10bbe06f410087970f46089c3b98699072e16b42058759245211dc8f74397a0ae5c9c1a0437b8b82102c3ac837a87270c542d68322871b47340ef8f8287173bfc0ef8fc687073cac0ef90ae862b0c547bb81c31f1d04e612485f12e920cdc329813886f73d4c0ef913486eb442c0ef8f4486e30c94091436b85fe16b416e431d863a344c32b8bfa86a740cc17e91d0869f077c8f3434b83be473a056c6e3015a0032167d23d059e492a1a0d1d11f0e077c8d1433f9e36078219cd1ad2326083c7b542c98cae0b2219bcf31214a077c85a43359e7242b4193c1df21790c8e7d291ed03be470218fc31f1f1e3da412f8f96863f0c7c8d581c123690c7e130801924310c7632a865317d50c6e18d8f771f1e070c7b4431b862a46ac1079190862b00640ef91d686270c048da430f96fa2ddc5bd8b3906822d72186d0672e7a)) (q (ReplayFast.packedGroup 6 0x429486b81dd2169012e20785c127a2046c01e836703d6029ca328525034a05b2024d19f240207748e64047808e0c0418981f72321011e8d5921903ba475a01bd0a5038642d200dd00f0dda4032004c5f100360024120931901ca21c4348802880570e0c84f4029819a3e12004c5f50036419c00485f10be61704106802922da467c904913b006e521c3cb87a30056103c19290050eb2011a015c009003617c4014916d0be648242fa9067041a467c01b94870f2e1e8c89d91cd00b635fc9e9802a808f014c7c2916f0566006490784f523f500c60698f4a805308342ef85f30be2002400d85f520ce09dc01487970f461704125840f0eb2273434891cf1afe44f2014c02903a241d48aa402b85224e9c9034029806e080405b948704ee482200dc01b005221c400fc69121d1006e00d804900aa122400f8241001217d42f885f30b5a012c01580470be617c42fa80090036007c1208049091201542d6804b006200ae02a856d006600ac438804d0b6e01545178a2313ea028cb9a808b04860ad4518404b8036012402a85ad091215b4014801f048200242f885f304d21954025804f053e00cc01588712e6a2922027c2690482011e023805480970154121822b01160ad454c872f008f011c0634049811e007a014c5c1003e103c00d85f10be600a402491eb0662070c91285ad248d01262f880090036007c12085c1081e00a4024808f07b216b4019887107aa488c8f481c3237901262f985f10036007c120802900921c6c1ff8047011e031a024c5f10012006c00f85c1081e00a4024916722b6070c8ba85ad230501262f8801f04821ccc024914905220a5c9d39244809317c42fa801f04821704207820d229247048f6911901b235fa014c08f00a9007e2f8810d26320cdc00d804b00aa17c42fa84872eaa043498c85f3041a012400f91951eda44040278028803f007c2fa806509ba09dc398910280cb00242fa85f30caa1ad435984bd260e142a024c01b009601542f885f5090e5d5421f801f021a4c6400485f30bbe083408880bd0092042c0328f3e821709dc1ee810a817b043405d80bc82174b6c69540bda63202f2025c04b0b5a043498c87ad017b0c9c79c404b821a4c64025406583be4412015c03300c9006e00d802b023e042c2469087263201ec05e411f8056006c1209086822300642868049038612bc79e97531eb1012e0258f2d0ec6077c858404b82a60064107909c8093012c024410d801217044c040658ada019407dc0a5013a11a206cc0371a3d02f679c83270ec5026e01b83f880f70ba410780192331012e0258f6d03863dea03bc1df23bd012e1078019232901268d791db03be3e4a00dc1ef001217d42f8801b009607bc1258fef02161234244856d0091012e2e080090bea092c207810b091a16b402582ca809b35d40dc84df0e65012e00485f50496042c24684890ada17c4024c05d01724e3c9788468808f21c439984df06d24aea019c3c107a221c495d403187fe1cca00dc1ef0036170400485f50496103c01587590bea1a448f991c50f36446a015c009021612342f985ad029a2524006401b8b8207bc00485f50496103c2f882d3214a42d4bba906c8013006c2f88009047e41fa00dc5f30be200248708031041a177c2f985f10bea092400d80092916047c11f8033008e0124015804b07f21f9c3d18d8b0c160132025c20d0be617c42fa8249047e006c01880330012522c08f8047096a012c82e81892031012e01884b5041a177c2f985f10bea092400d80092916047c11f8033008e012403b804b221a062481340778f2e1e8c113804da1c613d4866404b8056177c2ff40499e823c7c7d18f8f006e13d487182270f4a4bec27b85ff07f1011e2e285df00323d047a88f1f1f4600dc25783f90fce1e8c02982271f4228ac8714009806600c400d823f049217d4106804700123c847918d2b250a012a004c047001217d402480bb20e50126019811100920834014404b8b8217146c5860b0f420032023c0310036170c02380190d224e148674047806209242fa85f30bbe08347908f2d1e6a12bc01b8d2b0f3e1fbc04d40338062006ca42803300323f8c00d804b290a08fc7ec8691008d012ea4285f11fcd011e00d948b006600c4a4285f509ea01ec9d38ff31fae404c13b81f8806700c400d9485047e09242fa85f10be617042ef820d1e123c1c7858f0d006e34ac3cb879f0f461fbc994811f008e0fe418493d3095e3c0c03d80328063006c2f885c3214a1a449c290a6805300a45f68d2e803700c400d82491ec217c42fa804b2322083487f80291a5e1e5c3d182f710e2464a018c5f10492006c0188f690d2221c47b54031841e0134004801b0eaa00242f885f300ee00c400f83a3075204ac02a40778e62013600d82491ede46642f8801b2382006c2fa91030be2006c025820d005234bc3cb87a31afe0bdc14893a72389012e11f9129047e1a44438912a803708fc2f8801b03be012c899869110e244d2025c87100360134025802b041a02f43ae835b01f601da05ec04b0036077c2fa85f10be6083427b80bd23d6441c2dc8189206d02f669586912211012e00d81df003208fc12485f50be2083418a912f220a34ac3cb87a305ee21c48ec401b849217d42f885f30bbe08340258f3d1ef63ddc01b8d2b0f3e1fbc00d8f73095e) (q (ReplayFast.packedGroup 6 0x51e2c680028273168400141378a4e000a09ac525000504c62b580028257163c0014129890a000a08fc5b5000504662d88002820316bc00140ef8b56000a075c5a70005039e2d2800281bf15bc00140d38ada000a025c04b011e0572062d0af0386427a025d40b000655b4044808f0106012c17685ae8097000c384811b286a4c64207871d0166012c4638279051204d2061c191031e023c02140b3865a002c13340ab8c86030a054c62527620c7c0e0868f0541029e0ee91ce8133213c1114097a34a3e24130920480d708547c440558c320096994801380c603ba001c1690606000c3a38025000605a402a8013060603141e0809709ba135499084e10a160e7413f86b5076e0b841a188612aa61f44a9f92670f9604f412a84bd133e15c498f8523044a01ac0ad95d52c59025e00180c50132025c16684b8812f05a402a8595004a14fc18184f12532218443487b510ce1d4493383b7002608641cc83c1012e023c1ad80a7255e07f412981ff06da073422c858901521f44138809702d201542e481f107ea09b433a95cb1e023f240ef8fc4815305a402a808f076e025c1b2827b0152533c06a832504e207840d8850d06520ccc38040998732000c0b48055004a004c04b8303013215442f5857d0ad24a6432a82cd0d6a2184433886b0932499c3e29253011e0d6c12981cd08ea162406981a7060a02a405980ab06c60b8ca6780d504e206c40ad8947031a4fbc7cd40d382d2015404b835b011e094c181857d0d6a004c012813d028e08940c685770a46182413895dd2d6648d204cc003012e05a402a82e1068602642b486550d6a039c0e680d3011e0d6c12940d385c20d0c2b486b50caa039c00980252cde117a04cc00302d20314009809706060264069836d255e037a04cc09702d2015418182cd09060264aed40d3800605a400980970606034c06fc4832e82507c08040d3800605a41a180c50782015404b808f06b6029c0fe827122b23d742e481df22c90316001816906060d240b4830301d6004c10540a7812e05a402a808f01fd02660b4830306b6120a04bc635012e535c001409782d20c0c398401f803e4392035c16900aa0644035818e80f7184c548400381be029c1c8802502d20154181873700f602643448003068a0b142df856913c6192c34a864d2eaa0be40ec82450c02461a03dc0a705a20b5c062816901be009402a807b08b6129c26a82b12cfe14fa03dc0a705a20b5c03d80df02d201540698471099e0ac4172809708b1034e1c8927310e621e44f0879302d209aa062c16901be029c03d802500aa154423a927305ae0b4424c84e1056237742ca40a781be00940b480550afe0884296839d0ad2029c2ad81650f0e117433c839b01a617444f181190a2a0354325825d018a048408e94cf07c60aa2053c0df0ad20e74110857f24fe59fc43984f324d653ec38785730d5a148c24d8155281a029a08cc02509aa13849fe857081bf05a418180df00a9029e0b4830300aa029c06fc0df075e22142be40a7804a04640e980a70aa9046603d8169004a5494430925f035e0df203dc07b004b05a401280548223009405c8a72821f070400c91ba821b0afc7ca410ba652047406cc73300165cba069c39d1b9221a4426880510c220243298567086219e42c395550d2e077423c40cd81a628042c580d9114a0334546856914c2539443988790f0249ac3c994f9291203dcb2e40cd94c2036452880cd14de01543978811150e034c50086d71abe21d4977954d01e2009a06cc0d914de042c3108a86821701540698a0101b2019453740d981a6280406c802714c20b841a1819f1509036602a80d3140203c4546966f14c1034e02a80cd14de268c5468569073a35ac530802701a629440b38293150e1ab42938dc681a7015453080cd14de0ee46b5802713465a2454640cd871e29840b08a8481270114514838f145e0584513407d871e1922032c23126750116022802700fa28dc03283a32b76015203ec045004e01f45188d6b13ea289c1a8955c80fb0154022802700fa27d42b58521272a078c0fd848880fb103402a406580aa16341bb837907560f041e18a2313ea289c2c586d700ca1cbc3948a3710e649aca7c8a310ad6148424d8553085e07cc517406580aa535451883c313ea0f04511927710e649ac03294f9146d01960788054808b024c5148045146201f40328a2707820f0c51189f52a9a4bbc43a928080fb01543978a3702620d7c1df8d61021e27d2032c0cd2b6e2892022c09314520334512806513ea55bc439926b00aa0d5c29381550322065c022805f146e4a2c356807c80cb1b540498a2900aa0f0c2c789a3293e03f42938d6500ca04a45174093812628dc2c1825b144d024e51380d3144a0e9c3828055075a0d1c36c863f13ea06642c7958110ea1f3497780d9078a0a9c0db815b0676073c16f8a31070e353c293809302ad03661e480c681a7095c066c0cd072a034c51b85690526289a069c0551346289c6da89f4819b015435686b5053e28da057c0b1015e2faa05ec0d501523bf205bc5fb2759029e28a826f0b25022e08c8b6a80f70efc1d9852c80ef01ec8d980771f2901ae047806a80cb04dc33790e28093011c2d6804880b746ec1a78f9e80a70b5c09d404f80a618d2026c04d009e183c029c0090c59013e31a804da86a) (ReplayFast.packedGroup 6 0x4a010c6932341004e01781a104ce013c0258013081e066a009c489009600bc0d08267009e19bc548840f0042004a025c02f0342099c02781e103ae039c025802f0342099c02780c2805f00bc02780ab0c260262061c48903ad00be061848903ae00bc07140c38166022c061840f03f5030e04580b303c20c940854019803206fa055c08b0911008619293191a760472009c0bb01ce192c31a80c3091202cc062800101564ca4205817500da004c24d8021032a0d5c06c40c38c6a02ec24480b3016f103c16e40b5858a283a04dc1bf0032070413081b28033432c00c90a2811b436486781c11e65022e059804e8113077c7c84063a3b20ce400c8f78808f00241fd813501a6008c24d898f03de06bc0f180628047051c09a804b004606c46b58043008e05e405a8385065621c41fb83210066005c0828a5b07aa0a0c8a582952021010e1ad8042808f008c0a38135036200241fd85072c26012c11c809b00ce022400b804725a20f5413892390df2486a023c6710126011c32a828b15310226044917303864562044c3fb03ba022a011c00907f6051c09a804b016a36fc1c280670806021c027863500be05ac0118539039e183c04684891196003404480fb0e661c540a640b5826a00241fd82dc813708d40f54091828e05bc9a6408991c20ab40634063828e232c27e8088807b02d4349869123c100ee12f869323790026004803b299a04d401e840f012a2fcc07c95f8807b04d40a3849b03ca05e4453403b8192002601d8249001204d431684030c2600f48cb91530de6463201ec03b001218b430984030c1e04d4033817904820924123820d007a0034379908a807b44bc8b19105206a47648ee8769250a07d201dc03b026a017c03183bb05b900ee0218135012200ec0c8803d013640ac814902d2816097c817409b89a6026c31280c309fe02dc8ab86ef22bd02de24a908e813718d4848403d826a010c048803b032200f427f940b012900f601e9065007640740a38135009602dc01c80c9070a42742f7907721623ed410884b10ed2286c3cf80b10fde026a064c13505b902460a3813500960242061d15322c6459424a902a816f051c09a804b0262126c4c5898f0121029606480cf0142074a045d15703ee454a00dc11300363fda044c0d3033a4af2043c147009e100c119406f89360792033c04f080624f2017c16301be034c017815700ce04d408f819b030a05e40a493e3026a18da033c16301a6037c0178087026a047c0ab806700de4f8c04a408780ce01bc09a819102c6034c06f802f010e02240fe86f9056d021e27f808680df058c09a8043049207e2033c13502c6034c06f819b005f17c4133862c804304d40b896c10185003e032831f02f60314b73830b062205440a5831703c604bc0078d2524ae019c1c084091d4a03ca007d35f0b01001e0038065018a030c0ca880f001e0d5c18b812f0e66098a007d6c12655001e03280c5000a030c0ca84d1000e4cac2058a892882203c07a972f0b821814005808b063d001e0968997033d001600380050185001e032819b00ca0314017817b082601b41ac81e326324ca478d824f0b82051c0b584fb01da0794afc800f03da001c3f681f90aa5003e07681db046e008408e80a502ea098a002c0c500ca001430c80f2800b03149948065032a0d64062800f00220014009806f049e102c05b815881e70c7c054869121b102de0a3813109361d140cf93cb001602da062c06503c1022e9d8808b0ca61a2411582711732173c699911081170c6411582710faa48ea044c0c522d10196032808b0106012c0a3932b03ad01960328675011e010c044814500960e141568147038d03168aa81c322c1026606290be80cb0ae404580830096051c9958099011e010c041804b028e0194005875906ce0824428834c80cb023c0218089028a022c08f80830d12019439940898116048404480f30106012c0a3932b0d120ae404c85cf045609c48fb4099a40647ec0fb91ce811304cc02585410106022411e81e48113020c025812b01160484084808f0086022404c9649119235240ae800b074e58f204cc08b0096051c0478043037602640ea800b283e18d41e9830e83ab022c0ae40998116020c02581472656023c0218635055e0454339866f283e0adc833847301320c1a045c08f0c6a023c021804b01ce0f6408d80890e1204a404181470256151c2a28543040202cc98d820b0116081c10c83672d2a0a0413e899303a90866428809f001625641d282c2811704a4059808a841717dc71182628403012c0738083028e4cac023869523ce48840e191ba813f027c59c82bb169907fe0598a9083fb466c8e481dd23ed01969c4820905d5000e032800282eb05d400140498092000a0fdc36b000507e6176800283e70b5400141efaeb2000a0f5cd3f00050796a248002802b005400141d98546000a0e9d44700050746aad8002826704cc00141a5834a000a011c0230005045608a80028293052400140f181e2000a0e7c42b000507361de8002837b54a400141b9881a000a0d9c755000506c625b8002825b04b400141af85e2000a0d3c9770005067e15a8002831b59940014189853e000a0b6d771000505a6ade800282cf35940014165a672000a0b1d5c9000505866b7800282bb4ecc0014157a76e000a0a9d3950005)))) (q (q (ReplayFast.packedGroup 6 0x124173402f805e0004002863500661b8c0228d150102085a022c63504e24812019c0212d4100be0008021002e00140c3817d024a048c0c6809d005e18d47648001279a00ea017c001002e061c09182af026e001415e89cf08060fdc1a081830dda0b9a010c3c102d20082012c13908aa012a010c017004a02eca6b83c12b6e54dc010802f0066062c1ec4033802e04dc002803302ca4c142e081e7042500ce33980bb0066436c02e90b88067296c1798306805f0f04027863510e2185495d92ae804b005c09b80252b5619ca012c0050dc6008442295ab004a1b549094025802e04dc010814314b5008600b800500020454544802f0ce2013c98d80212181006e9e881d6802f006c0028065002e093200dc0050036078498280ff033600042f28d1505b2094200dc05b0c6a00141ad800b000e013c4388615006600f400b825123e23ea4107922a800f1b8c002c135003618d4003801b0c6a0d6c09a8087009e185425180050046092c7718196800f5184003401b81e2006c022800907f604d40988025093607bc0bc8974808b008c00dc1350031001e0058007002e0f52003c0170016006c368800680370d5c005925907560dccaa5810507b20684344839f004a006cb0996cf027a01147fc90110df2402a022c3d90342032c3938873050615a415d80850089006e1ab83d903421a24012922b230a1bec37c923b07ee4922003c357000e0f5404a805f1ad6041413a801b01b6037436b8c1c803703c41ab802507ee006a02fc049000f0d5c1ec82f5004a008c1ab868900be06540b89331000d017e02f868906ae45ec379921a80bf0d5c312809480931b542e7402582aa04dc09881e5099a1504361811900fe03e40128635048e04fc399402582aa04dc09881e50a82046426686c30e6601fc0aa813701f2064402f804900de4f440f28541001601dc0bb8137078603f401240838e66046203fc13702aa01bc0cb818f06b218d419f407b89a602b203bc1c503622112039c0010911009636a802480db0004864406b8a5618ba034c569073a161436a83bf1b4a4b7cab78d9110e621e43c089e10f2603dc0d64025820600948cb825f23c9004e0098fca808304d40204063816e006202cc143049901560e28055001900de09a803680ab2414825404d836a06dc1e29616809304c40a781c8807b19ec4a6401f803e481201dcd150dc6025a01bd749101e025a018c001024604d431a81f100d24c24059802f806200040178473024652ec0f8402f80620004438804f0c2600ba018c1350002020c047863508e64d3c17f4011a656102c00896e2804b040c8ee401f80d6474a005c00b000201940cd40139f8e070c7e1400b800201ec04c40058936021a000c00510e2000409480b3009e0012000c0050002007c05d80050c4a002c039801308761a4485a401380261a4485381c3219d004e01b90cc80170c6c348800680030004a0594850239001600280130016015486c869121ad001616e8013001602ec0248025000a3e5c8da81df23c1009605d8013174a0132009c00b0252004c86f400b825200f401880130166002c012869300c5002e09487d7001601fa018c03b0d2a013418f80bb00aa00c201dc69500b202ec01d93b080b31a4c922404980b248da01ec03d0092437c3498759007a17040128063a38a07748f940598d2a1a4491e40498b82013a01ec7590b8204a405d8013004a013c9d880490d221a5401e81c3236d01560008054807f02ec14d4025804a000600081390236051c01f974901ce01da01fc00101ce04e401f4019837e006413081c12141000600080eb01de046c02c806180ee016e309804e80b303ac077803f8236003e086810f244209848d94001800205cc2e5800f0176013c08d90df00b23ce2007c1730b96046c007804f03c1003e0d281730b96170c094811b01421fb4205806d2bce4a7404d400780c60ce40e180888003000408d804f0c26015c05d8334800b1a5402d4001807e000408d81290116078403080070236078498c812909f6063c0ca8005001e0d72030c11b03c24c64094806101fe027c24d84fb031e065400794a4813f046c0f08129000f3c6c003408b823602ec04585cd02ca00c2045c135026e02ec08d84a500224cac018d0bd006201760ee82151edd00fe01f8129011500fe09480b3023600fc205828c807f04a40098119000215342a5811b02da0a32000c04b0002192c025805d02320ddc0ce81990236045c09480a7001605a4b9780d1007e063c04f80870c11027e07681e126321c74127961f013d029e0ce8129014e0344399836f07020a1c08d811512861a240548d2900021a4476b40a78002066408d8129018200fc332818f02b627ac18e405d809602ec70b405984c242b2025c1750aa6184408c40319f3e077c8dd402f80521a440724013802602ec01781810582427c9fb83828043008434980a6805f00bc00980bb009607c42f8929d10e218e402786350c2a09a4133820d00b21c54173802900620d043768183048a44c418692c920cd012e055802f009607ec02e8639009e18d4123826707e61c649998e1c815700bc00980bb208600ac17f85f1253a21c402786350c2a36fc00688c70c7658dc197908c8097022c017801301760bfa017c013017607fc00984f5017600bc44693d12e921b5404b402f826a) (q (ReplayFast.packedGroup 5 0xcf40188a550bd22992018c0070ac659ec0d189f9027a4a3c4f5402f802e00ac018800101a6040401d8007001e0e3c017888514c500be007867913d61ec40ad833d005d00ee003800f058a0b5c4fb87af13e500c600782d1005b001c049401f8056000400783c901a6020a00bc00700560044000800f0792087c023816f003e0104026874302b20d6400b401f82de00ba008c007007a009c2c18679051e003cb3088770ea611e421a852f003e21cc1e48011006210fc1c789e1005a00ec070402d871e5984439878101d20b444f596d70346057c01681ca807b001c0088027140655bc0038a03004e21e43c98dcf14c500460038027001e00f41d983d50d12160c39588770ea600441628a40802300ac00380270b06078c0cc800101a60a3c23c842f0aa6004411591d8807b00ac0038027001e160c43e81a702b6035400f8a8f043a12444f88a62803f0a3cb30867910ee1d4c05f40158806104c00f400f800e00145388679001e001c000824d02de0244138806721b1003e003800514e2161c52e83b90cf21cac43c879313fa080cb2e81c502b6000400787330e0a0054539827100ce0a1200ac02b0002011c02880150806023201dc583024d00a60028028806f037c474402f800200ba019c0df0ac900c61df8007076627f2015c005005500be00481948057001c0a38d548053001c039802901be00040668153005500a600380cd005200ae46a8b028053339c1ce8ca1077200a4439926b0e6653ec0b3811080534aa466f40178326001c00b80b50275009603585d6803b101c00e400f80120004030800e804300140e2401f85fe00fc16e401b92560ec40d54017841a014a005c17f0011001e0058001800e000409a80588003000400f40078302001a004c01707f600249e84017800e005c002801b0912011c0d4401b800e07640108403003500860028017000e076403c81c4800f005c09a93d1000e02ec17f8403000a04d44cd81c4802f01940478635026a000400382a503f5001e01080070806005a010c00727a200140368054802f4f4414d4007826a07ca002c00707b2005c05d8005003e4f4400b80bb003e06040028029111a0bfc201899a803f00ac02d82c0800f005c00380eb06ae00a409b801f031205840b494232bf217dc1bb82290d420094244401f805200144da400786b618d4021835700420014003801f005e3454102954f007a08b2017c35b0c6a010c0148005003e094468a8075129d007e00b835b0c6a010c01b801e8053008400b8005000200a41ab835b008600c431a81232aae3474ada8461007500a60008021000a00bc04782bd0246273c20189c50052) (ReplayFast.packedGroup 4 0x328c0028007005200ec677802d0ace1b5c9fe8d5f008a21cc43a87810ea2214c0188c73027a0e2445d8ce9145a2de2003c001000e006c14e822b008a011c008401b800e001431a88710806016c027800d0c2a007411582430de601140d7850719d2056c011838f004a015400d401d801a083486790b120f619ec36a801c800f1c840028007003e33ba003c0d300d206f4003402180ae4cc40cd4007800e008202cc0070149000e0f4800280ab02f40014053815e000a028c00704c9013605c80028097041c001404981ae000a022c0071119010e00381c4808314d4001403f93ae000a01ec0072e4900ee42b80028063510c001402f9052000a016c0b1000500ae00380ce804f0b4c001401f85b6000a00cc2c70005005e01581188023015c02d8018800700140018073001f00ac00081cc800700ac000800f0792034c0418003000e004412c824c8007001c008800f0792005c501801f0006294c168802c803f001c5018a950372009c9fe8a62802f004400f8007001e598443d87e310ee213433c801704e21a5c325965b267627e200bc017005e003a016c66d005900be00383c9014607141c488851495005e003800f0792000a008c011002e00bc0238007001e00c4547862114a500c600780072cc221ec3f188730f02161c33c838f00fa))) (q (ReplayFast.packedGroup 3 0x2bcc9698679077221cc43b8019000e49ac4268ad10f5e1a5c571864b25660e541a182e100662c32004c005001d001e000801f004e2af2000c04b000a001c03980010022011c03d8042800f000400480070016119401e805900720082005c02b00a6004c02d80708013001c00080090ce2013c0314009800e000400b80110e2a0024005814d002a003200bc01701a6037c3374007800e007c014802d0ace00144cc801b007633bc01b83a903a2192c32e86ad003a1e04401802f007e00c4228844f06c231cc2998433006a1a74408823b19d217f4651814107e252240248790803b00144398d5f0dae328a00dc01f000a) (q (ReplayFast.packedGroup 1 0x7c57940038002001400f800700062c0c2b38b0500a234b402092d3157a2b444398781100600fcac3892515c5001e00280010012007c1388b0500a2) (ReplayFast.packedGroup 0 0x9a001400080030dae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34485 : (runProg 6 (evenMask 217) (s34485,get4 s34485 0) p34485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R Z7130 u98 98),(R u1 Z3 1)⟩,⟨Z972,Z4775,(R Z7803 u40 40),Z972⟩,⟨Z1772,Z5492,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3983,(R (R Z7419 u16 16) u80 80),(R Z167 u12 12)⟩,⟨Z1139,(R Z4863 u100 100),Z1139,Z1139⟩,⟨(R Z2002 u40 40),(R Z5610 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2807 63),(R Z6554 u98 98),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z348 u103 103),Z4270,(R Z7528 u98 98),(R Z348 u103 103)⟩,⟨Z1329,(R Z5258 u100 100),Z1329,Z1329⟩,⟨Z2236,(R (R Z5763 u100 100) u103 103),Z2236,Z2236⟩,⟨(R (R u60 Z3077 60) u64 64),Z6725,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4490 u91 91),(R Z7722 u64 64),(R u76 Z600 76)⟩,⟨(R u93 Z1496 93),Z5371,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z6090,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3452,(R Z6857 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R (R Z7199 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z999,Z4797,(R Z7822 u64 64),Z999⟩,⟨Z1832,(R Z5526 u91 91),Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u100 100),(R (R (R Z7446 u16 16) u80 80) u98 98),(R u65 Z227 65)⟩,⟨Z1174,Z5193,Z1174,Z1174⟩,⟨(R u109 Z2121 109),(R Z5654 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4332 u100 100),Z7582,(R (R Z403 u80 80) u88 88)⟩,⟨Z1357,(R Z5285 u103 103),Z1357,Z1357⟩,⟨Z2269,Z5855,Z2269,Z2269⟩,⟨Z3208,(R (R Z6779 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4525,(R (R Z7744 u40 40) u98 98),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2466,Z6144,Z2466,Z2466⟩,⟨Z3496,Z6874,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R (R Z7298 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1025,(R Z4818 u103 103),(R Z7841 u64 64),Z1025⟩,⟨Z1931,(R Z5551 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4190,(R (R (R Z7462 u16 16) u40 40) u80 80),Z285⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5213,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2172,(R (R Z5681 u91 91) u103 103),Z2172,Z2172⟩,⟨Z2990,(R Z6622 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z466 14),Z4386,Z7614,(R u14 Z466 14)⟩,⟨Z1415,Z5320,Z1415,Z1415⟩,⟨(R u109 Z2318 109),(R Z5998 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z6801,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4583 u100 100),(R (R Z7762 u64 64) u98 98),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5443 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,(R (R Z6944 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R (R Z7398 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z4840 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u98 98),(R (R Z5588 u91 91) u100 100),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2777,Z6516,Z2777,Z2777⟩⟩,⟨⟨Z314,Z4226,(R (R Z7480 u16 16) u80 80),Z314⟩,⟨(R u29 Z1255 29),(R Z5235 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z5718,Z2205,Z2205⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z6672 u64 64),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z528,Z4442,(R Z7697 u40 40),Z528⟩,⟨(R u29 Z1469 29),Z5345,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6034,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,(R Z6839 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z926,Z4652,Z7782,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5465 u100 100) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7151 u40 40) u64 64),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),Z4779,(R Z7809 u40 40),(R Z986 u91 91)⟩,⟨Z1811,Z5510,Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3990,(R (R (R Z7434 u16 16) u80 80) u98 98),(R u76 Z178 76)⟩,⟨(R Z1144 u88 88),Z4870,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5619,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6562 u98 98),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4294,Z7535,(R Z352 u103 103)⟩,⟨Z1335,Z5262,Z1335,Z1335⟩,⟨Z2240,(R Z5772 u100 100),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6735,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4494 u91 91),Z7730,(R u76 Z607 76)⟩,⟨Z1500,(R Z5377 u100 100),Z1500,Z1500⟩,⟨(R u45 Z2397 45),Z6106,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,(R Z6861 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7238 u98 98),(R u1 Z38 1)⟩,⟨Z1003,Z4802,Z7827,Z1003⟩,⟨(R Z1839 u40 40),Z5533,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6386,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z247,(R Z4019 u103 103),(R (R (R Z7450 u16 16) u80 80) u98 98),Z247⟩,⟨(R Z1195 u88 88),Z5197,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2138,(R Z5658 u91 91),Z2138,Z2138⟩,⟨(R u113 Z2939 113),Z6594,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4339 u103 103),(R Z7592 u98 98),(R u1 Z408 1)⟩,⟨Z1363,Z5292,Z1363,Z1363⟩,⟨(R (R Z2289 u100 100) u124 124),Z5962,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4532,(R Z7748 u98 98),Z724⟩,⟨(R u93 Z1535 93),Z5425,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2473,Z6156,Z2473,Z2473⟩,⟨Z3503,Z6879,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R (R Z7305 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1035,Z4824,Z7849,Z1035⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2731,Z6442,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u78 78),Z4200,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R Z294 u78 78)⟩,⟨(R u24 Z1212 24),Z5217,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2184 u98 98),(R Z5688 u91 91),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2995 u124 124),Z6630,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4392 u103 103),(R Z7626 u64 64),(R Z483 u12 12)⟩,⟨(R u60 Z1422 60),Z5327,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z6809,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4594,(R Z7769 u40 40),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z5447 u91 91),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6242,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3570,Z7003,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R (R Z7404 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1095,(R Z4844 u91 91),Z1095,Z1095⟩,⟨(R Z1975 u98 98),(R Z5592 u91 91),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2781 u120 120),Z6528,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z318,Z4236,(R (R (R Z7485 u16 16) u64 64) u80 80),Z318⟩,⟨(R u93 Z1287 93),(R Z5239 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z5725 u103 103),Z2212,Z2212⟩,⟨(R u60 Z3054 60),Z6690,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4452,(R Z7705 u40 40),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),(R (R Z5353 u91 91) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6050,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3373,(R Z6843 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z932,Z4675,Z7787,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5471 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R (R Z7078 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,Z7167,(R u65 Z25 65)⟩,⟨Z991,(R Z4787 u91 91),(R (R Z7814 u40 40) u64 64),Z991⟩,⟨(R Z1815 u100 100),Z5514,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3998,(R (R Z7438 u16 16) u80 80),(R Z190 u100 100)⟩,⟨Z1148,(R Z4877 u103 103),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5627 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6570 u40 40),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4314,Z7553,(R u24 Z359 24)⟩,⟨Z1345,(R (R Z5269 u100 100) u103 103),Z1345,Z1345⟩,⟨Z2244,(R Z5791 u103 103),Z2244,Z2244⟩,⟨(R (R Z3182 u61 61) u64 64),Z6751,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4508 u91 91),(R Z7736 u98 98),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1504 29),(R Z5392 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z6118,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z6865,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7249 u40 40) u98 98),(R u1 Z42 1)⟩,⟨(R u24 Z1007 24),Z4806,(R Z7831 u64 64),(R u24 Z1007 24)⟩,⟨(R u45 Z1873 45),Z5537,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6412 u98 98),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4025,(R (R Z7454 u16 16) u80 80),(R u14 Z262 14)⟩,⟨(R Z1199 u88 88),Z5201,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R (R Z5665 u91 91) u100 100),Z2151,Z2151⟩,⟨Z2952,(R Z6604 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),Z4352,Z7599,(R u65 Z440 65)⟩,⟨Z1374,Z5305,Z1374,Z1374⟩,⟨(R u45 Z2303 45),Z5974,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6788 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z750 u13 13),Z4546,(R Z7752 u98 98),(R Z750 u13 13)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z6196 u98 98),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R (R Z7354 u40 40) u98 98),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),Z4829,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5564 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2746 56),(R Z6494 u98 98),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4210,(R (R Z7471 u16 16) u80 80),(R Z298 u78 78)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5224,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2188 u98 98),(R Z5700 u91 91),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2999,Z6648,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z499 76),Z4404,(R Z7632 u64 64),(R u76 Z499 76)⟩,⟨(R u60 Z1431 60),(R Z5332 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z6813,Z3333,Z3333⟩⟩,⟨⟨Z905,Z4615,(R Z7773 u40 40),Z905⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5454 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6256 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R Z7014 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R (R Z7409 u16 16) u80 80),Z139⟩,⟨Z1105,(R Z4851 u103 103),Z1105,Z1105⟩,⟨Z1993,Z5599,Z1993,Z1993⟩,⟨Z2785,(R (R Z6538 u40 40) u98 98),Z2785,Z2785⟩⟩,⟨⟨Z328,Z4256,Z7490,Z328⟩,⟨Z1311,Z5245,Z1311,Z1311⟩,⟨Z2220,Z5732,Z2220,Z2220⟩,⟨(R u60 Z3061 60),(R Z6698 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4471 u91 91),(R (R Z7711 u40 40) u64 64),(R u76 Z547 76)⟩,⟨(R u93 Z1488 93),(R Z5358 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z6068,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,(R Z6848 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z941,Z4704,Z7792,Z941⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,Z7088,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z7183,(R u65 Z29 65)⟩,⟨(R u24 Z995 24),(R Z4791 u103 103),Z7818,(R u24 Z995 24)⟩,⟨Z1822,(R (R Z5522 u91 91) u100 100),Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4005,(R (R Z7442 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R u24 Z1158 24),Z4887,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2107,Z5636,Z2107,Z2107⟩,⟨(R u49 Z2895 49),Z6578,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z386,(R Z4321 u91 91),(R Z7560 u64 64),Z386⟩,⟨Z1353,(R Z5277 u103 103),Z1353,Z1353⟩,⟨(R u60 Z2254 60),(R Z5817 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3199,Z6760,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4521 u103 103),(R (R Z7740 u64 64) u98 98),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5406,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6134,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3489,Z6870,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7266 u40 40),(R u65 Z62 65)⟩,⟨Z1018,Z4813,Z7837,Z1018⟩,⟨(R u109 Z1906 109),(R Z5544 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z6420 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z270,Z4032,(R (R Z7458 u16 16) u80 80),Z270⟩,⟨(R u24 Z1204 24),Z5209,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2159,(R Z5673 u91 91),Z2159,Z2159⟩,⟨Z2965,(R Z6612 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4374 u91 91),(R Z7606 u40 40),(R u65 Z452 65)⟩,⟨Z1382,Z5316,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z5990 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4564 u100 100),(R Z7757 u98 98),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5436,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),Z6208,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R (R Z6939 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R (R Z7376 u40 40) u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z4833,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1960,Z5572,Z1960,Z1960⟩,⟨Z2754,(R Z6504 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z305,Z4219,(R (R Z7475 u16 16) u80 80),Z305⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5228,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2198,(R Z5711 u100 100),Z2198,Z2198⟩,⟨(R u60 Z3009 60),Z6660,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4424 u91 91),(R Z7691 u98 98),(R Z510 u78 78)⟩,⟨(R u76 Z1453 76),Z5338,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2331 45),Z6024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3341,Z6830,Z3341,Z3341⟩⟩,⟨⟨Z920,(R Z4627 u103 103),Z7778,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),Z5458,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6264 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R (R Z7069 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,(R (R (R Z7415 u16 16) u40 40) u80 80),(R Z163 u12 12)⟩,⟨(R u24 Z1111 24),Z4857,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1998 u40 40),Z5603,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z6546 u98 98),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z334,Z4262,(R Z7500 u64 64),Z334⟩,⟨Z1323,(R (R Z5250 u91 91) u103 103),Z1323,Z1323⟩,⟨Z2225,Z5741,Z2225,Z2225⟩,⟨(R u60 Z3068 60),(R Z6710 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4478 u91 91),Z7716,(R u76 Z593 76)⟩,⟨(R u93 Z1492 93),(R Z5365 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6078,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,Z6852,Z3417,Z3417⟩⟩,⟨⟨Z960,Z4771,(R Z7798 u40 40),Z960⟩,⟨Z1737,(R Z5483 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3649,Z7124,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7145 u40 40),(R u1 Z18 1)⟩,⟨(R Z983 u91 91),(R Z4776 u103 103),(R Z7804 u40 40),(R Z983 u91 91)⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3984,(R (R Z7420 u16 16) u80 80),(R u76 Z172 76)⟩,⟨Z1140,(R Z4866 u100 100),Z1140,Z1140⟩,⟨Z2003,(R Z5612 u100 100),Z2003,Z2003⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6556 u98 98),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4274 u100 100),(R (R Z7530 u64 64) u98 98),(R Z349 u103 103)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨Z2237,(R (R Z5766 u100 100) u103 103),Z2237,Z2237⟩,⟨(R (R u60 Z3078 60) u64 64),Z6731,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4491 u91 91),(R Z7726 u64 64),(R u76 Z601 76)⟩,⟨(R u93 Z1497 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6092,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3454,(R Z6858 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7200 u16 16) u80 80),Z35⟩,⟨(R u24 Z1000 24),Z4799,Z7823,(R u24 Z1000 24)⟩,⟨Z1833,(R Z5527 u91 91),Z1833,Z1833⟩,⟨Z2626,Z6368,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u100 100),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u65 Z232 65)⟩,⟨Z1186,Z5194,Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R (R Z5655 u91 91) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4334,Z7586,(R (R Z404 u80 80) u88 88)⟩,⟨Z1358,(R Z5286 u103 103),Z1358,Z1358⟩,⟨(R u76 Z2272 76),Z5954,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3209,(R (R Z6780 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4528,(R (R Z7745 u40 40) u98 98),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5421 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2467,Z6146,Z2467,Z2467⟩,⟨Z3498,Z6875,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u65 Z69 65)⟩,⟨Z1029,Z4819,(R Z7842 u64 64),Z1029⟩,⟨Z1934,Z5552,Z1934,Z1934⟩,⟨(R u113 Z2713 113),Z6434,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,Z4194,(R (R (R Z7463 u16 16) u40 40) u80 80),Z286⟩,⟨(R u24 Z1209 24),(R Z5214 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2174,(R (R Z5682 u91 91) u103 103),Z2174,Z2174⟩,⟨Z2991,(R Z6624 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u14 Z476 14),Z4388,Z7620,(R u14 Z476 14)⟩,⟨(R u60 Z1417 60),Z5321,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),(R Z6000 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z6802,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u100 100),(R Z7764 u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5444 u91 91) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R Z6232 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,(R (R Z6993 u40 40) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R (R Z7400 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R (R Z4841 u91 91) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u98 98),(R Z5589 u91 91),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2778,Z6518,Z2778,Z2778⟩⟩,⟨⟨Z315,Z4228,(R (R Z7481 u16 16) u80 80),Z315⟩,⟨(R u29 Z1260 29),Z5236,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2207,Z5719,Z2207,Z2207⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6674,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z529,Z4448,Z7698,Z529⟩,⟨(R u29 Z1473 29),Z5347,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6038,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3359,(R (R Z6840 u40 40) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z927,Z4656,Z7783,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5466 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6280,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R (R Z7075 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,Z7154,(R u65 Z22 65)⟩,⟨(R Z988 u91 91),Z4782,(R (R Z7811 u40 40) u64 64),(R Z988 u91 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5511 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z179,Z3992,(R (R Z7435 u16 16) u80 80),Z179⟩,⟨(R Z1145 u88 88),Z4871,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5620,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6564 u98 98),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z353,Z4296,Z7536,Z353⟩,⟨Z1336,Z5263,Z1336,Z1336⟩,⟨Z2241,(R Z5774 u100 100),Z2241,Z2241⟩,⟨Z3158,Z6743,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z611 76),(R Z4495 u91 91),(R (R Z7733 u40 40) u98 98),(R u76 Z611 76)⟩,⟨(R u29 Z1501 29),(R Z5380 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6110 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3460,(R (R Z6862 u40 40) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7239,(R u1 Z39 1)⟩,⟨Z1004,(R Z4803 u100 100),Z7828,Z1004⟩,⟨(R Z1843 u40 40),(R Z5534 u103 103),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u60 Z2648 60),Z6390,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4020 u103 103),(R (R (R Z7451 u16 16) u80 80) u98 98),(R u14 Z255 14)⟩,⟨(R Z1196 u88 88),(R Z5198 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,(R Z5661 u91 91),Z2145,Z2145⟩,⟨Z2942,Z6596,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z420 1),(R Z4340 u103 103),(R Z7593 u98 98),(R u1 Z420 1)⟩,⟨Z1368,Z5293,Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z5968,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z6785 u16 16) u40 40) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4534,(R Z7749 u98 98),(R (R Z745 u13 13) u16 16)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨Z2475,Z6158,Z2475,Z2475⟩,⟨Z3505,(R Z6880 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),(R Z4826 u91 91),(R Z7851 u64 64),(R Z1036 u88 88)⟩,⟨(R Z1945 u40 40),(R Z5559 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,Z6444,Z2734,Z2734⟩⟩,⟨⟨(R Z295 u78 78),Z4202,(R (R Z7468 u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R u24 Z1213 24),Z5220,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2185,(R Z5691 u91 91),Z2185,Z2185⟩,⟨(R Z2996 u124 124),Z6632,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4394,Z7627,(R u76 Z488 76)⟩,⟨Z1424,(R Z5328 u91 91),Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z6810 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4595,(R Z7770 u40 40),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5448 u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6244,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R Z7009 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R (R Z7405 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1096 24),(R Z4847 u91 91),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1976 u98 98),(R Z5593 u91 91),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2782 u120 120),(R Z6532 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z320,Z4247,(R (R Z7486 u16 16) u80 80),Z320⟩,⟨(R u93 Z1299 93),Z5240,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2214,(R Z5726 u103 103),Z2214,Z2214⟩,⟨(R u60 Z3055 60),Z6692,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4462,(R Z7706 u40 40),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),(R (R Z5355 u91 91) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R Z6062 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,(R Z6844 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z933,Z4676,Z7788,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R (R Z7079 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,Z7168,(R u65 Z26 65)⟩,⟨Z992,Z4788,(R Z7815 u40 40),Z992⟩,⟨(R Z1817 u103 103),Z5515,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,(R Z4001 u91 91),(R (R Z7439 u16 16) u80 80),Z194⟩,⟨(R u24 Z1149 24),(R Z4878 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2089 45),(R Z5630 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6572 u40 40),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u24 Z365 24),Z4316,Z7554,(R u24 Z365 24)⟩,⟨Z1347,(R Z5270 u100 100),Z1347,Z1347⟩,⟨(R u60 Z2245 60),(R Z5794 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3183 u61 61),Z6755,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4514 u100 100),(R Z7737 u98 98),(R u76 Z615 76)⟩,⟨(R u29 Z1505 29),Z5397,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6126,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3465,Z6866,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7257 u40 40),(R u1 Z43 1)⟩,⟨(R u24 Z1008 24),Z4807,(R Z7832 u64 64),(R u24 Z1008 24)⟩,⟨(R u45 Z1879 45),Z5540,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6414,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u14 Z264 14),Z4028,(R (R Z7455 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1200,Z5202,Z1200,Z1200⟩,⟨Z2152,(R (R Z5666 u91 91) u100 100),Z2152,Z2152⟩,⟨(R u60 Z2958 60),(R Z6606 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4362,Z7600,(R u65 Z441 65)⟩,⟨Z1376,Z5313,Z1376,Z1376⟩,⟨(R u45 Z2306 45),Z5978,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6789 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4555 u100 100),(R (R Z7753 u64 64) u98 98),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5433 u100 100),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2485 u80 80),Z6198,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3524,(R (R Z6932 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,Z7364,(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R Z4830 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1950 u40 40),Z5566,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2748 56),(R Z6496 u98 98),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4212,(R (R Z7472 u16 16) u80 80),(R Z299 u78 78)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5225 u100 100),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2189,(R Z5708 u100 100),Z2189,Z2189⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6654,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4414,(R Z7688 u98 98),(R u76 Z500 76)⟩,⟨(R Z1434 u12 12),Z5333,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z6814,Z3335,Z3335⟩⟩,⟨⟨Z906,Z4616,(R Z7774 u40 40),Z906⟩,⟨(R Z1654 u88 88),Z5455,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6258,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R Z7015 u40 40) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R (R Z7410 u16 16) u64 64) u80 80),Z141⟩,⟨(R u24 Z1106 24),Z4852,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1994,(R Z5600 u103 103),Z1994,Z1994⟩,⟨(R Z2786 u120 120),(R (R Z6540 u40 40) u98 98),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z329,Z4257,Z7495,Z329⟩,⟨Z1317,(R Z5247 u91 91),Z1317,Z1317⟩,⟨Z2221,Z5733,Z2221,Z2221⟩,⟨(R u60 Z3062 60),(R Z6700 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z551,(R (R Z4473 u91 91) u100 100),Z7712,Z551⟩,⟨(R u93 Z1489 93),(R Z5361 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z6070 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3388,Z6849,Z3388,Z3388⟩⟩,⟨⟨Z957,Z4768,(R Z7793 u64 64),Z957⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7091,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R (R (R Z7192 u16 16) u80 80) u98 98),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),Z4792,Z7819,(R u24 Z996 24)⟩,⟨Z1826,(R Z5523 u91 91),Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z6350,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z218 u13 13),Z4006,(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z218 u13 13)⟩,⟨Z1160,Z4889,Z1160,Z1160⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2907 49),Z6580,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z392,(R Z4322 u91 91),(R Z7563 u64 64),Z392⟩,⟨Z1354,Z5278,Z1354,Z1354⟩,⟨(R u60 Z2256 60),(R Z5821 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3205,Z6766,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4522 u103 103),(R (R Z7741 u40 40) u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6136,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3491,Z6871,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7267 u40 40),(R u65 Z63 65)⟩,⟨Z1019,(R Z4814 u91 91),Z7838,Z1019⟩,⟨(R u109 Z1917 109),(R Z5545 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),Z6424,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z4042,(R (R Z7459 u16 16) u80 80),Z276⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5210 u91 91),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2160,(R Z5674 u91 91),Z2160,Z2160⟩,⟨Z2978,(R Z6614 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z455,Z4378,(R Z7607 u40 40),Z455⟩,⟨Z1383,(R Z5317 u100 100),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z5992 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6793,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z776,(R Z4567 u100 100),(R (R Z7758 u64 64) u98 98),Z776⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6210,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,(R (R Z6940 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,Z7377,(R u1 Z104 1)⟩,⟨Z1065,Z4836,Z1065,Z1065⟩,⟨Z1964,Z5575,Z1964,Z1964⟩,⟨Z2768,Z6508,Z2768,Z2768⟩⟩,⟨⟨Z308,Z4220,(R (R Z7476 u16 16) u80 80),Z308⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5229,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2199,(R Z5712 u100 100),Z2199,Z2199⟩,⟨(R u63 Z3011 63),Z6664,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z512,Z4425,(R Z7692 u98 98),Z512⟩,⟨(R u76 Z1456 76),(R Z5340 u91 91),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2332 45),(R Z6026 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,(R Z6831 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z921,(R Z4631 u103 103),Z7779,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),Z5459,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6266,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R (R Z7071 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R (R Z7416 u16 16) u80 80),Z164⟩,⟨Z1120,(R (R Z4860 u100 100) u103 103),Z1120,Z1120⟩,⟨(R Z1999 u40 40),Z5606,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6548 u98 98),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z340,(R Z4265 u91 91),Z7516,Z340⟩,⟨Z1325,(R Z5251 u91 91),Z1325,Z1325⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨(R u60 Z3072 60),(R Z6712 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4484 u91 91) u103 103),Z7719,(R u76 Z594 76)⟩,⟨(R u93 Z1493 93),Z5366,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z6080,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3424,Z6853,Z3424,Z3424⟩⟩,⟨⟨Z962,(R Z4772 u91 91),(R Z7799 u40 40),Z962⟩,⟨Z1765,(R Z5486 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,Z7125,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7147 u40 40),(R u65 Z19 65)⟩,⟨(R Z984 u91 91),Z4777,(R Z7806 u40 40),(R Z984 u91 91)⟩,⟨Z1789,Z5497,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z173,Z3986,(R (R Z7421 u16 16) u80 80),Z173⟩,⟨(R Z1142 u88 88),(R Z4868 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2071,(R Z5615 u100 100),Z2071,Z2071⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6558 u98 98),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4276 u100 100),Z7532,(R Z350 u103 103)⟩,⟨Z1332,(R Z5260 u103 103),Z1332,Z1332⟩,⟨Z2238,(R Z5768 u100 100),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4492 u91 91),Z7728,(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),(R Z5375 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z6094,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,(R Z6859 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u24 Z1001 24),Z4800,Z7824,(R u24 Z1001 24)⟩,⟨Z1834,(R Z5530 u91 91),Z1834,Z1834⟩,⟨Z2628,Z6378,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4013,(R (R (R Z7448 u16 16) u80 80) u98 98),(R u65 Z233 65)⟩,⟨Z1191,Z5195,Z1191,Z1191⟩,⟨Z2133,(R Z5656 u91 91),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6590,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4336,(R Z7587 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1359,(R Z5287 u103 103),Z1359,Z1359⟩,⟨(R u76 Z2275 76),Z5958,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4529,(R (R Z7746 u40 40) u98 98),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6148,Z2469,Z2469⟩,⟨Z3500,(R Z6877 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3803,(R (R Z7300 u16 16) u80 80),(R Z87 u98 98)⟩,⟨Z1030,Z4820,(R Z7845 u64 64),Z1030⟩,⟨Z1941,Z5553,Z1941,Z1941⟩,⟨(R u113 Z2714 113),Z6438,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z4196,(R (R (R Z7464 u16 16) u40 40) u80 80),Z289⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5215,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2178,(R (R Z5685 u91 91) u103 103),Z2178,Z2178⟩,⟨(R Z2993 u124 124),(R (R Z6626 u40 40) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4390 u103 103),Z7621,(R u14 Z477 14)⟩,⟨Z1418,Z5322,Z1418,Z1418⟩,⟨(R u109 Z2320 109),Z6004,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,Z6803,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4590 u103 103),(R (R Z7765 u64 64) u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5445 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,(R Z6995 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R (R Z7402 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z4842 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u98 98),(R (R Z5590 u91 91) u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2779,Z6520,Z2779,Z2779⟩⟩,⟨⟨Z316,Z4231,(R (R (R Z7482 u16 16) u64 64) u80 80),Z316⟩,⟨Z1278,(R Z5237 u100 100),Z1278,Z1278⟩,⟨Z2209,Z5720,Z2209,Z2209⟩,⟨(R (R Z3049 u91 91) u124 124),Z6676,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z531,Z4449,Z7699,Z531⟩,⟨(R u29 Z1477 29),Z5350,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3366,(R Z6841 u98 98),Z3366,Z3366⟩⟩,⟨⟨Z930,Z4666,Z7785,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6284,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R Z7076 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7155,(R u65 Z23 65)⟩,⟨Z989,Z4784,(R Z7812 u40 40),Z989⟩,⟨(R (R Z1813 u100 100) u103 103),Z5512,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3994,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u76 Z181 76)⟩,⟨Z1146,Z4874,Z1146,Z1146⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5623,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6566 u64 64) u98 98),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,Z4306,Z7547,Z354⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2242,(R Z5781 u100 100),Z2242,Z2242⟩,⟨(R (R Z3179 u61 61) u64 64),Z6745,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4496 u91 91),(R Z7734 u98 98),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1502 29),Z5385,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,Z6863,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7241,(R u1 Z40 1)⟩,⟨Z1005,Z4804,(R Z7829 u64 64),Z1005⟩,⟨(R Z1844 u40 40),Z5535,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6408,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4022,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),(R u14 Z256 14)⟩,⟨(R Z1197 u88 88),Z5199,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2146,(R (R Z5663 u91 91) u100 100),Z2146,Z2146⟩,⟨Z2946,(R Z6598 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z429 u13 13),Z4342,(R Z7597 u40 40),(R Z429 u13 13)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6786 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4535,(R Z7750 u98 98),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5429,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2478,Z6162,Z2478,Z2478⟩,⟨Z3506,(R Z6883 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,Z7323,(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z4827,(R Z7852 u64 64),(R Z1037 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5560 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2736 56),(R Z6446 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z296,(R Z4206 u91 91),(R (R Z7469 u16 16) u80 80),Z296⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5222,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2186 u98 98),(R Z5693 u91 91),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2997,Z6640,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z489 76),Z4401,Z7628,(R u76 Z489 76)⟩,⟨(R u60 Z1426 60),Z5329,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z6811,Z3328,Z3328⟩⟩,⟨⟨Z883,Z4602,(R Z7771 u40 40),Z883⟩,⟨Z1639,(R Z5449 u91 91),Z1639,Z1639⟩,⟨(R u113 Z2512 113),Z6252,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R Z7010 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R (R Z7406 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z1098 24),(R Z4849 u100 100),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1989,(R Z5596 u91 91),Z1989,Z1989⟩,⟨(R Z2783 u120 120),(R Z6534 u98 98),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z321,Z4248,(R (R (R Z7487 u16 16) u64 64) u80 80),Z321⟩,⟨(R Z1304 u91 91),Z5241,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2217,(R Z5727 u103 103),Z2217,Z2217⟩,⟨(R u60 Z3056 60),Z6694,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4469 u91 91),(R Z7707 u40 40),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),(R Z5356 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6064 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R Z6845 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z934,Z4687,(R Z7790 u64 64),Z934⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,(R (R Z7080 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7170,(R u65 Z27 65)⟩,⟨Z993,(R Z4789 u100 100),(R (R Z7816 u40 40) u64 64),Z993⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4002 u91 91),(R (R Z7440 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),(R Z4881 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2090 45),Z5632,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6574,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z380,Z4317,Z7555,Z380⟩,⟨Z1348,(R Z5272 u100 100),Z1348,Z1348⟩,⟨(R u60 Z2248 60),Z5802,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,(R Z6756 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4516 u100 100),(R Z7738 u98 98),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5401,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,(R Z6130 u98 98),Z2435,Z2435⟩,⟨Z3467,(R Z6868 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7258,(R u1 Z44 1)⟩,⟨Z1009,Z4808,Z7834,Z1009⟩,⟨(R u45 Z1886 45),(R Z5542 u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6416,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4029,(R (R Z7456 u16 16) u80 80),(R u14 Z265 14)⟩,⟨(R u24 Z1202 24),Z5203,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2156,(R (R Z5667 u91 91) u100 100),Z2156,Z2156⟩,⟨(R u60 Z2959 60),(R Z6608 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4364,Z7601,(R u65 Z446 65)⟩,⟨Z1377,Z5314,Z1377,Z1377⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5980,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6790 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4556 u100 100),(R Z7754 u98 98),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2486 u80 80),Z6200,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3531,(R (R Z6937 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3858,(R Z7372 u40 40),(R u1 Z101 1)⟩,⟨Z1042,Z4831,Z1042,Z1042⟩,⟨Z1953,Z5567,Z1953,Z1953⟩,⟨(R u56 Z2749 56),Z6500,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z300,(R Z4216 u100 100),(R (R (R Z7473 u16 16) u64 64) u80 80),Z300⟩,⟨(R u24 Z1218 24),Z5226,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2191,(R (R Z5709 u100 100) u103 103),Z2191,Z2191⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6656,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z501 76),Z4416,(R (R Z7689 u40 40) u98 98),(R u76 Z501 76)⟩,⟨Z1450,Z5334,Z1450,Z1450⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨Z3337,Z6815,Z3337,Z3337⟩⟩,⟨⟨Z907,(R Z4623 u103 103),Z7776,Z907⟩,⟨(R Z1655 u80 80),(R Z5456 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6260,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,(R (R Z7038 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z160,Z3883,(R (R Z7412 u16 16) u80 80),Z160⟩,⟨(R u24 Z1107 24),Z4853,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1995,Z5601,Z1995,Z1995⟩,⟨Z2787,(R Z6542 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z331,Z4258,Z7498,Z331⟩,⟨Z1321,(R (R Z5248 u91 91) u100 100),Z1321,Z1321⟩,⟨Z2223,Z5736,Z2223,Z2223⟩,⟨(R u60 Z3066 60),Z6704,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z556,(R (R Z4475 u91 91) u100 100),Z7713,Z556⟩,⟨(R u93 Z1490 93),(R Z5363 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z6074,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3410,Z6850,Z3410,Z3410⟩⟩,⟨⟨Z958,Z4769,(R Z7796 u64 64),Z958⟩,⟨Z1735,(R Z5481 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3644,Z7100,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7193 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z997,Z4793,Z7820,Z997⟩,⟨Z1827,(R (R Z5524 u91 91) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z6358,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4007,(R (R (R Z7444 u16 16) u80 80) u98 98),(R u65 Z221 65)⟩,⟨Z1161,Z4892,Z1161,Z1161⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2916 u61 61),Z6582,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4325,(R Z7565 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R u60 Z2259 60),(R Z5830 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3206,Z6770,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4523 u103 103),(R (R Z7742 u40 40) u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5418,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6138 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3493,Z6872,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R (R Z7271 u40 40) u64 64),(R u65 Z64 65)⟩,⟨Z1023,Z4815,(R Z7839 u64 64),Z1023⟩,⟨(R Z1920 u103 103),(R Z5546 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2694 49),Z6426,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z277,Z4043,(R (R (R Z7460 u16 16) u64 64) u80 80),Z277⟩,⟨(R u24 Z1206 24),Z5211,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2162,(R Z5675 u91 91),Z2162,Z2162⟩,⟨Z2979,(R Z6616 u40 40),Z2979,Z2979⟩⟩,⟨⟨Z459,Z4380,(R Z7608 u40 40),Z459⟩,⟨Z1413,Z5318,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z5994,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z6797,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4568 u100 100),(R Z7759 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5438,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2498 49),Z6212,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3547,(R (R Z6941 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,Z7378,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4838 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,⟨Z2769,Z6510,Z2769,Z2769⟩⟩,⟨⟨Z309,(R Z4223 u103 103),(R (R Z7477 u16 16) u80 80),Z309⟩,⟨(R u24 Z1222 24),Z5230,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2203,(R Z5715 u100 100),Z2203,Z2203⟩,⟨(R u63 Z3018 63),Z6666,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z524,Z4426,(R Z7693 u98 98),Z524⟩,⟨(R (R Z1461 u91 91) u124 124),Z5341,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6028 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3352,Z6833,Z3352,Z3352⟩⟩,⟨⟨Z922,(R Z4632 u103 103),Z7780,Z922⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6270,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R (R Z7072 u16 16) u80 80) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3934 u100 100),(R (R Z7417 u16 16) u80 80),(R Z165 u12 12)⟩,⟨Z1128,(R Z4861 u100 100),Z1128,Z1128⟩,⟨(R Z2000 u40 40),(R Z5608 u100 100),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u56 Z2797 56),(R Z6550 u98 98),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z343,(R Z4266 u91 91),Z7520,Z343⟩,⟨Z1327,(R Z5253 u91 91),Z1327,Z1327⟩,⟨Z2231,(R Z5754 u100 100),Z2231,Z2231⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6716 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4486 u91 91),Z7720,(R u76 Z595 76)⟩,⟨(R u93 Z1494 93),Z5367,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6082,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3427,(R Z6855 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z968,Z4773,(R Z7800 u40 40),Z968⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨Z2575,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2575,Z2575⟩,⟨Z3654,Z7126,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7148 u40 40),(R u65 Z20 65)⟩,⟨Z985,Z4778,(R Z7808 u40 40),Z985⟩,⟨Z1791,Z5501,Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3988,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u76 Z175 76)⟩,⟨(R Z1143 u88 88),Z4869,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5618,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6560 u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4278,Z7534,(R Z351 u103 103)⟩,⟨Z1333,Z5261,Z1333,Z1333⟩,⟨Z2239,(R Z5769 u100 100),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6734,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4493 u91 91),(R Z7729 u64 64),(R u76 Z606 76)⟩,⟨(R u93 Z1499 93),(R Z5376 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6096,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3456,(R Z6860 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7210,(R u1 Z37 1)⟩,⟨(R u24 Z1002 24),(R Z4801 u91 91),(R Z7826 u64 64),(R u24 Z1002 24)⟩,⟨Z1838,(R Z5532 u100 100),Z1838,Z1838⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6382,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z244,Z4016,(R (R (R Z7449 u16 16) u80 80) u98 98),Z244⟩,⟨Z1193,(R Z5196 u91 91),Z1193,Z1193⟩,⟨Z2136,(R Z5657 u91 91),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,(R Z4338 u103 103),(R (R Z7589 u40 40) u98 98),Z406⟩,⟨Z1362,(R Z5290 u103 103),Z1362,Z1362⟩,⟨(R u76 Z2281 76),Z5960,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z6783 u16 16) u80 80) u98 98),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4531,(R (R (R Z7747 u40 40) u64 64) u98 98),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1533 93),Z5424,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,Z6154,Z2472,Z2472⟩,⟨Z3501,Z6878,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7301 u16 16) u80 80),Z88⟩,⟨Z1031,Z4821,(R Z7847 u64 64),Z1031⟩,⟨Z1942,Z5554,Z1942,Z1942⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z4198,(R (R (R Z7466 u16 16) u40 40) u80 80),Z292⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5216,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z2183 u98 98),(R Z5687 u91 91),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2994 u124 124),(R (R Z6628 u40 40) u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4391 u103 103),(R Z7622 u64 64),(R u14 Z478 14)⟩,⟨(R u60 Z1420 60),Z5325,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R Z6805 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4591 u103 103),(R (R Z7768 u64 64) u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5446 u91 91) u103 103),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3569,(R Z7001 u40 40),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u65 Z126 65)⟩,⟨Z1091,(R Z4843 u91 91),Z1091,Z1091⟩,⟨Z1974,(R Z5591 u91 91),Z1974,Z1974⟩,⟨Z2780,Z6524,Z2780,Z2780⟩⟩,⟨⟨Z317,Z4235,(R (R Z7484 u16 16) u80 80),Z317⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z5723,Z2210,Z2210⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6680,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4450,Z7700,(R Z536 u12 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5352 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6046,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3372,(R Z6842 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z931,Z4667,(R Z7786 u64 64),Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5468 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6286,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R (R Z7077 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,Z7156,(R u65 Z24 65)⟩,⟨(R u24 Z990 24),Z4785,(R Z7813 u40 40),(R u24 Z990 24)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5513 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3996,(R (R Z7437 u16 16) u80 80),(R u76 Z184 76)⟩,⟨(R Z1147 u88 88),(R Z4876 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5626 u103 103),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u56 Z2841 56),(R (R Z6568 u64 64) u98 98),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4313,Z7548,(R u24 Z356 24)⟩,⟨Z1344,(R Z5268 u100 100),Z1344,Z1344⟩,⟨Z2243,(R Z5790 u103 103),Z2243,Z2243⟩,⟨(R (R Z3181 u61 61) u64 64),Z6750,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4506 u91 91),(R Z7735 u98 98),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5388,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2412 109),Z6114,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,Z6864,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7242,(R u1 Z41 1)⟩,⟨(R u24 Z1006 24),(R Z4805 u103 103),Z7830,(R u24 Z1006 24)⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6410 u98 98),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z261 14),Z4023,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u14 Z261 14)⟩,⟨(R Z1198 u88 88),(R Z5200 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R (R (R Z5664 u91 91) u100 100) u103 103),Z2150,Z2150⟩,⟨(R u60 Z2949 60),(R Z6600 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,Z7598,(R u65 Z434 65)⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3306,(R (R Z6787 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4536,(R Z7751 u98 98),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5431 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2483 u80 80),(R Z6194 u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3517,(R (R Z6886 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R Z7324 u40 40),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),(R Z4828 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1947 u40 40),(R Z5561 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2737 56),(R Z6448 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4208 u91 91),(R (R Z7470 u16 16) u80 80),(R Z297 u78 78)⟩,⟨(R u24 Z1215 24),(R Z5223 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2187 u98 98),(R Z5696 u91 91),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2998 u124 124),Z6644,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z495,Z4402,(R Z7631 u64 64),Z495⟩,⟨(R u60 Z1428 60),(R Z5330 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩,⟨⟨Z894,Z4604,(R Z7772 u40 40),Z894⟩,⟨Z1645,(R Z5452 u91 91),Z1645,Z1645⟩,⟨(R u113 Z2513 113),(R Z6254 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,(R Z7011 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R (R Z7408 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u24 Z1099 24),Z4850,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1990,(R Z5598 u100 100),Z1990,Z1990⟩,⟨(R Z2784 u120 120),(R Z6536 u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z323,Z4254,(R (R (R Z7488 u16 16) u64 64) u80 80),Z323⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨Z2219,(R Z5730 u103 103),Z2219,Z2219⟩,⟨(R u60 Z3060 60),Z6696,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4470 u91 91),(R Z7708 u40 40),(R u76 Z545 76)⟩,⟨(R u93 Z1487 93),(R Z5357 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6066,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3384,(R (R Z6847 u64 64) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z936,Z4688,Z7791,Z936⟩,⟨Z1725,Z5475,Z1725,Z1725⟩,⟨(R u49 Z2532 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7172 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z994 24),Z4790,(R (R Z7817 u40 40) u64 64),(R u24 Z994 24)⟩,⟨Z1821,(R Z5521 u91 91),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4004 u91 91),(R (R Z7441 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u24 Z1155 24),Z4884,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2096 45),Z5633,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6576,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z383,Z4318,(R Z7556 u64 64),Z383⟩,⟨Z1349,(R Z5275 u100 100),Z1349,Z1349⟩,⟨(R u60 Z2250 60),Z5809,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3198,Z6759,Z3198,Z3198⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4519,(R Z7739 u98 98),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1507 29),Z5403,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6132 u98 98),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3488,Z6869,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z7260,(R u1 Z45 1)⟩,⟨Z1017,Z4811,(R Z7836 u64 64),Z1017⟩,⟨(R u109 Z1905 109),(R (R Z5543 u100 100) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6418 u40 40),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4030,(R (R Z7457 u16 16) u80 80),(R u14 Z267 14)⟩,⟨(R u24 Z1203 24),Z5206,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2157,(R (R Z5670 u91 91) u100 100),Z2157,Z2157⟩,⟨(R u60 Z2962 60),(R Z6610 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R Z7605 u40 40),(R u65 Z447 65)⟩,⟨Z1380,(R Z5315 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z5986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6791 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4560 u100 100) u103 103),(R Z7755 u98 98),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5435 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2487 u80 80),(R Z6204 u40 40),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3540,(R (R (R Z6938 u16 16) u40 40) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R Z7374 u40 40),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4832,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1954,Z5570,Z1954,Z1954⟩,⟨(R u56 Z2750 56),(R Z6502 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z302,Z4218,(R (R Z7474 u16 16) u80 80),Z302⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5227 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2197,(R Z5710 u100 100),Z2197,Z2197⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6658,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z505,(R Z4422 u91 91),(R Z7690 u98 98),Z505⟩,⟨(R u76 Z1451 76),Z5335,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2330 45),Z6022,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R Z6817 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z908,(R Z4626 u103 103),Z7777,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),Z5457,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z6262 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7064,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R (R Z7414 u16 16) u80 80),(R Z162 u12 12)⟩,⟨(R u24 Z1108 24),Z4854,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1996,Z5602,Z1996,Z1996⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z6544 u98 98),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z332,Z4260,Z7499,Z332⟩,⟨Z1322,(R Z5249 u91 91),Z1322,Z1322⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨(R u60 Z3067 60),(R Z6708 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4476 u91 91) u100 100),Z7715,(R Z564 u91 91)⟩,⟨(R u93 Z1491 93),Z5364,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6076,Z2382,Z2382⟩,⟨Z3412,Z6851,Z3412,Z3412⟩⟩,⟨⟨Z959,Z4770,(R Z7797 u40 40),Z959⟩,⟨Z1736,(R Z5482 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3645,Z7121,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7196 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z998,Z4794,Z7821,Z998⟩,⟨Z1828,(R Z5525 u91 91),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6362 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u98 98),(R u65 Z226 65)⟩,⟨Z1167,Z4896,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R (R Z5653 u91 91) u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4326,(R Z7566 u64 64),(R Z402 u88 88)⟩,⟨Z1356,Z5283,Z1356,Z1356⟩,⟨(R Z2264 u12 12),Z5845,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3207,Z6774,Z3207,Z3207⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4524 u103 103),(R (R Z7743 u40 40) u98 98),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5419 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6142,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3495,(R Z6873 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7272,(R u65 Z66 65)⟩,⟨Z1024,(R Z4816 u100 100),Z7840,Z1024⟩,⟨Z1924,(R Z5549 u100 100),Z1924,Z1924⟩,⟨(R Z2705 u61 61),Z6428,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z283,Z4044,(R (R (R Z7461 u16 16) u40 40) u80 80),Z283⟩,⟨(R u24 Z1207 24),(R Z5212 u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2165,(R (R Z5680 u91 91) u103 103),Z2165,Z2165⟩,⟨Z2989,(R Z6620 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z465 14),(R Z4384 u100 100),(R (R Z7611 u40 40) u64 64),(R u14 Z465 14)⟩,⟨Z1414,(R Z5319 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z5996,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4572 u100 100),(R Z7760 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5441,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2505 49),Z6222,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3555,(R (R Z6943 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7386,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z4839 u91 91) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1966,(R Z5587 u91 91),Z1966,Z1966⟩,⟨Z2770,Z6512,Z2770,Z2770⟩⟩,⟨⟨Z310,(R Z4224 u103 103),(R (R (R Z7478 u16 16) u64 64) u80 80),Z310⟩,⟨Z1254,Z5233,Z1254,Z1254⟩,⟨Z2204,(R Z5717 u103 103),Z2204,Z2204⟩,⟨(R (R Z3046 u124 124) u127 127),Z6668,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z525,(R Z4432 u100 100),(R Z7695 u98 98),Z525⟩,⟨(R u29 Z1468 29),(R Z5342 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6030,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,(R Z6838 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z923,(R Z4643 u103 103),(R Z7781 u64 64),Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5464 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6272,Z2522,Z2522⟩,⟨Z3615,(R (R Z7073 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3982,(R (R Z7418 u16 16) u80 80),(R Z166 u12 12)⟩,⟨Z1131,(R Z4862 u100 100),Z1131,Z1131⟩,⟨(R Z2001 u40 40),(R (R Z5609 u100 100) u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2801 63),(R Z6552 u98 98),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z347,(R Z4268 u91 91),(R Z7522 u98 98),Z347⟩,⟨Z1328,(R Z5256 u91 91),Z1328,Z1328⟩,⟨Z2235,(R Z5759 u100 100),Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6723 u40 40),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4488 u91 91),Z7721,(R u76 Z599 76)⟩,⟨(R u93 Z1495 93),Z5368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6086,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,(R Z6856 u40 40),Z3451,Z3451⟩⟩,⟨⟨Z969,(R Z4774 u100 100),(R Z7801 u40 40),Z969⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R u49 Z2578 49),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3656,(R (R Z7129 u40 40) u98 98),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34485 ok34485)
