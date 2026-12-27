import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 7969876227838769135638) (lf 57349)) (node (lf 88859811120685952352403462) (lf 774698304369164304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 7822284272944942678060) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007269) (lf 14496784472) (lf 2007269) (lf 2007269))) (node (node (lf 40134926016521) (lf 963877532305375248) (lf 127557845188696) (lf 40134926016521)) (node (lf 846771849111306380) (lf 92362600939544) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1008905279020384308) (lf 1728595) (lf 1728595)) (node (lf 16040935598) (lf 140754334285892) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206245908618) (lf 107213658587176) (lf 936857587298123844) (lf 783713206245908618)) (node (lf 6936804533563976614036) (lf 138546787237912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 9298122889031309770816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208915598639164) (lf 118756383326216) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 13745439023113) (lf 963875879145463872) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 8265096195010743402526) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1071941932861472780) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 118756785979406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 101166076067876) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 7527082309176361648144) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535098123534404) (lf 1135001672419491884) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257863) (lf 1071946881670430756) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 98966985670680) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 1071961176664260774) (lf 954857684640038936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 963869282075787316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 127557308735592) (lf 8389566549) (lf 8389566549))) (node (node (lf 114358941221000) (lf 1008913530458210348) (lf 1153049061109858372) (lf 114358941221000)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972287513) (lf 1135024762163740750) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248813248) (lf 7305793433487435923464) (lf 17248813248) (lf 17248813248))) (node (node (lf 1302683) (lf 112161125417036) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 7084360464600666636328) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 1044920335231418382) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408183) (lf 9076870019049658892302) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 135251071254566) (lf 10000375941)) (node (lf 128104447402149) (lf 7896071233846752313360) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 1008901980485500974) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542568) (lf 1107976778201088038) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000834017446539126980612) (lf 123158389325848) (lf 9076626837863919976486) (lf 81000834017446539126980612)) (node (lf 368657) (lf 98960878764056) (lf 368657) (lf 368657)) (node (lf 8117540287063797563540) (lf 116553870278710) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 1099005862830047336) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 1153052359779008582) (lf 46732801155093)) (node (lf 4362543129) (lf 7084360459103108497438) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 882790748243132424) (lf 680011) (lf 680011)) (node (lf 3383707) (lf 1107999866670202888) (lf 3383707) (lf 3383707))) (node (node (lf 999886538786652302) (lf 1008923970718318659) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 7896125290236420390952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1130522263658627092) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 8781478922788425629716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 878288798419763216) (lf 134153572876356) (lf 4764917767)) (node (lf 11745468587) (lf 756691601501437976) (lf 11745468587) (lf 11745468587)) (node (lf 61028197556239) (lf 7896125293534955274286) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980222125) (lf 140754334187576) (lf 16980222125) (lf 16980222125))) (node (node (lf 25840603750411) (lf 86866653634590) (lf 9076870032243798425638) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 954868679756480536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 105558351347776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 78074452492296) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836387863) (lf 10939383862) (lf 8781695132953935151192) (lf 47830836387863)) (node (lf 2056381) (lf 7896071241543333707806) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 140754333794312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 127552744914956) (lf 3375385) (lf 3375385))) (node (node (lf 99517413531813) (lf 1008885487810838544) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 810742495758942252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 13959872534) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1153030366324899862) (lf 1204357)) (node (lf 127005338427527) (lf 7822194185559232315408) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 918828887084433452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 15973179502) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605864921497911300) (lf 1134996725959720976) (lf 17181638744) (lf 79791760605864921497911300)) (node (lf 3154436111) (lf 92364211552280) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 24696963176) (lf 1130522267014070342) (lf 24696963176) (lf 24696963176))) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9076689904751377694788) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 1008923970718318616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 117653516173384) (lf 1777753) (lf 1777753)) (node (lf 16980549853) (lf 7969732104954111623176) (lf 16980549853) (lf 16980549853))) (node (node (lf 48929945346057) (lf 112155286896707) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1130538755796418572) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 17181032462) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 118758262374436) (lf 2483101701)) (node (lf 57727112241161) (lf 864770297587744784) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 810743595270570030) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 882796796832153638) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 105564055535640) (lf 1153012775078117412) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 810743593928343576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 9298113875234985246772) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 134154378502260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 95668450803758) (lf 1044949476047650886) (lf 12013707411)) (node (lf 31339772813337) (lf 7822194193255813709854) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 9298167937122211463254) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 8781532959386884407304) (lf 3195139) (lf 3195139))) (node (node (lf 156136825323532) (lf 1008918479804039244) (lf 156136825323532) (lf 156136825323532)) (node (lf 4228243487) (lf 92364211666984) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 1098963530759962638) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391803) (lf 91269397528596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13960151096) (lf 13221666949)) (node (lf 101716168319113) (lf 954842291477479440) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 864786791201767470) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 882806692436803640) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 756694358199435294) (lf 8560181054193896308774) (lf 112709673787525)) (node (lf 11215908652483279650832) (lf 1008905279020367896) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9003002018649834291348) (lf 112155421147190) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 140754334580840) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 1135014320159031342) (lf 1071975472529522776) (lf 117110136283283)) (node (lf 12416614568) (lf 8264952079822667284510) (lf 12416614568) (lf 12416614568)) (node (lf 1810635) (lf 114359612276744) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 1153040260990173192) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 711647907975200784) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 8265096200508301541416) (lf 140750441906360) (lf 140750441906360)) (node (lf 843843) (lf 1130538756333289492) (lf 843843) (lf 843843)) (node (lf 3211591) (lf 936857584076898324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 118760544075846) (lf 11208302727)) (node (lf 15772016811) (lf 86865042718744) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339946054) (lf 1008901980485697582) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 138554170245292) (lf 138002669535300) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 81604190059559036492267526) (lf 963859941058854942) (lf 936857586492817464) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 5235081240) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1135012667535720512) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 82472499068936) (lf 7852466233) (lf 7852466233))) (node (node (lf 47830836371475) (lf 117658683621430) (lf 9076870059731589120088) (lf 47830836371475)) (node (lf 2056383) (lf 86866653675550) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 10403020812) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 936838891842076684) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 6641539514444890226704) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 8264952087519248678956) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 11007123492) (lf 1990819) (lf 1990819)) (node (lf 3342675) (lf 135249997512726) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8560262110191096102934) (lf 1204359)) (node (lf 1035920284480454790) (lf 783705503623921680) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 1135001672419442732) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 16846340214) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 107212987154456) (lf 17181769832) (lf 92918464454791)) (node (lf 61026049810471) (lf 1134999473395925016) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 918833285130944564) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 94562832375852) (lf 1071971073677705284) (lf 79724190736521)) (node (lf 30239992635415) (lf 6420223629252828135454) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 1135024762163740744) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640521278) (lf 1153011673687425032) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48932092846101) (lf 116561319460936) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123837) (lf 774711499716657192) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 10403037198) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 7969885230639977381902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 17181212708) (lf 4630618117)) (node (lf 31338833158153) (lf 954842291477331984) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 8264952088618760306734) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 114360350629926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 13086818328) (lf 9076689887159191650340) (lf 1155085)) (node (lf 3154452497) (lf 918829986595848216) (lf 3154452497) (lf 3154452497)) (node (lf 134705007239381) (lf 105557948629046) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461493) (lf 17181573275) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 107214061240366) (lf 140751448621126) (lf 14161436819)) (node (lf 4362543159) (lf 783713200205316126) (lf 4362543159) (lf 4362543159)) (node (lf 14564376788) (lf 698139315229851656) (lf 14564376788) (lf 14564376788)) (node (lf 3293443) (lf 7969885227341442498568) (lf 3293443) (lf 3293443))) (node (node (lf 1288063580368977934) (lf 117653516173379) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575583) (lf 864783492264230952) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 1130485979774369812) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 13959856148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 134152767569976) (lf 1006706695)) (node (lf 828755251310133384) (lf 918813494055895056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 9298023799943902789678) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925291) (lf 138002669436984) (lf 1925291) (lf 1925291))) (node (node (lf 918813498284261508) (lf 810737553727979550) (lf 140751448358950) (lf 918813498284261508)) (node (lf 16308936883) (lf 112155286749208) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 117653516173366) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577872102) (lf 1130538762373087342) (lf 16577872102) (lf 16577872102))) (node (node (lf 116560313360530) (lf 954862087988478004) (lf 1071984268622545000) (lf 116560313360530)) (node (lf 499763) (lf 918821190502891550) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130531058946473992) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1153052355618258952) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 810727101253746704) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 783720896786710572) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 747682760361295894) (lf 1925349) (lf 1925349)) (node (lf 3375433) (lf 140751448211476) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 864770297789153296) (lf 135253218738246) (lf 13355835527)) (node (lf 3020251149) (lf 86866653331480) (lf 3020251149) (lf 3020251149)) (node (lf 12322920488879339913230) (lf 9298113871936450363438) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 909391) (lf 1130531062973005892) (lf 909391) (lf 909391))) (node (node (lf 87420906365063) (lf 1134993975838007326) (lf 140751448506424) (lf 87420906365063)) (node (lf 103916265447589) (lf 138546787188760) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 9298077853035035983936) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 7969669054559328321544) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171532435) (lf 138549404860470) (lf 1153052362060709992) (lf 118208171532435)) (node (lf 1400987) (lf 1134993975838048286) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 882790748511567884) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 1153040261258608652) (lf 3522845) (lf 3522845))) (node (node (lf 8412490009117514285188) (lf 711647911196475408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 918828887084285996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 12349300792) (lf 7047258149) (lf 7047258149)) (node (lf 3473749) (lf 8560027923010472411158) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 9076870023447705403414) (lf 1335435)) (node (lf 31338833174565) (lf 783705505234534416) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 9298077842039919706156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 882795697320525860) (lf 7986798631) (lf 7986798631))) (node (node (lf 756683911430455428) (lf 107213926793240) (lf 17181868148) (lf 756683911430455428)) (node (lf 131403384971407) (lf 864785690750451736) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1008905279020531764) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 140750777180230) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 954857684640227372) (lf 8560262135479863541828) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 756691604051656734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 1008918473160114252) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249042656) (lf 8560036922513145774088) (lf 17249042656) (lf 17249042656))) (node (node (lf 10330573028832560988180) (lf 123158389325896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 783718698971414568) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 1071971070053826574) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 13960003622) (lf 9463472261)) (node (lf 7046766601) (lf 864770298124697616) (lf 7046766601) (lf 7046766601)) (node (lf 51132458639373) (lf 918829986595913774) (lf 51132458639373) (lf 51132458639373)) (node (lf 860233) (lf 1130531060959739942) (lf 860233) (lf 860233))) (node (node (lf 5167521805) (lf 116559171977240) (lf 9003056033251550101540) (lf 5167521805)) (node (lf 385041) (lf 1008901980485435416) (lf 385041) (lf 385041)) (node (lf 134704738771093) (lf 1008911876090232886) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 1130537661385048152) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941843) (lf 107214061289518) (lf 1153040265150922822) (lf 3556941843)) (node (lf 4362543157) (lf 7822203200455068467230) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 972891877848842248) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777367054) (lf 138546787237955) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 92364211814440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 1130511268542185492) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522881) (lf 134150351650836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543626759) (lf 89619861536784) (lf 13960249412) (lf 1543626759)) (node (lf 1044936279962452104) (lf 963849490866487312) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793800333) (lf 1008901980485648430) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772262573) (lf 1071957876786708536) (lf 15772262573) (lf 15772262573))) (node (node (lf 1171471) (lf 86866250981406) (lf 8781695105466144456742) (lf 1171471)) (node (lf 31339638464533) (lf 138546787041304) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1008923970718318646) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913385) (lf 140754334679156) (lf 7986913385) (lf 7986913385))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1108016364176457838) (lf 1237015)) (node (lf 1564861) (lf 1134993975837900830) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130537656016338952) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 107761535320076) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 918813493921251344) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 9003083046053221351444) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 15973613678) (lf 7305658333200028598407)) (node (lf 11611234445) (lf 1134993975837704216) (lf 11611234445) (lf 11611234445)) (node (lf 14027423888) (lf 864790088797044788) (lf 14027423888) (lf 14027423888)) (node (lf 7449731119) (lf 1130537660042870852) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938911367) (lf 878297596123529256) (lf 9003056044246666379320) (lf 96217938911367)) (node (lf 134702591025317) (lf 1135019264605519896) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 1135012667535769664) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056427) (lf 101164197019656) (lf 2056427) (lf 2056427))) (node (node (lf 117658348609682) (lf 107215269199936) (lf 1153056760509939822) (lf 117658348609682)) (node (lf 1548349) (lf 954849988058923038) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 114359612309516) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 91268994875406) (lf 3473695) (lf 3473695))) (node (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 1008900880973873196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 13288824902) (lf 1908965) (lf 1908965)) (node (lf 3424599) (lf 8560036930209727168534) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 9076680872263355498518) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 7084324422609508073488) (lf 96218610196615) (lf 96218610196615)) (node (lf 126458200121538) (lf 7896071249239915102252) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876165) (lf 16846094424) (lf 1876165) (lf 1876165))) (node (node (lf 40134926082057) (lf 1008895936393117712) (lf 130856380121176) (lf 40134926082057)) (node (lf 1433647) (lf 864783491727163416) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1135006070465806388) (lf 5839167571) (lf 5839167571)) (node (lf 16040902830) (lf 114362498113606) (lf 16040902830) (lf 16040902830))) (node (node (lf 783713206245908614) (lf 1008898686447255592) (lf 7969885260326791331908) (lf 783713206245908614)) (node (lf 9002857885867424759972) (lf 963886874261880856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 9298167925027583557696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249050869) (lf 127552476479496) (lf 17249050869) (lf 17249050869))) (node (node (lf 31337759301653) (lf 1008911880586788928) (lf 31337759301653) (lf 31337759301653)) (node (lf 499765) (lf 9298113863140357341214) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 1098963530625744908) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 127552879132686) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3285391) (lf 107763145932836) (lf 1089541)) (node (lf 7046766631) (lf 810727102998806544) (lf 7046766631) (lf 7046766631)) (node (lf 12101460469257547055112) (lf 9298167914032467279916) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257831) (lf 1098968479434702884) (lf 15638257831) (lf 15638257831))) (node (node (lf 9814001136676590682123) (lf 10939187224) (lf 8781397866791225835556) (lf 9814001136676590682123)) (node (lf 1071952929991475342) (lf 963864884028997656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 1008905279020580916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566517) (lf 138004280246376) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1153052359644790852) (lf 1204243)) (node (lf 1515577) (lf 774706000950558750) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1135030259721961550) (lf 5973385241) (lf 5973385241)) (node (lf 141304157438144) (lf 936856483759947784) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269907) (lf 112155421147203) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 8264952085320225423400) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1130531059349127182) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424567) (lf 1153056754067488782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 17181229094) (lf 11074117765)) (node (lf 101716168335497) (lf 9298023783451228373008) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432139) (lf 1135002771930923054) (lf 14027432139) (lf 14027432139)) (node (lf 128108541542568) (lf 1130538757541249062) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743115) (lf 138549404860440) (lf 936856485773213734) (lf 95117487743115)) (node (lf 532521) (lf 918833285130780696) (lf 532521) (lf 532521)) (node (lf 9003002018649834406036) (lf 117653516124214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 1008901980485607470) (lf 1153055658313941062) (lf 3556941829)) (node (lf 3825541145) (lf 810734799177547806) (lf 3825541145) (lf 3825541145)) (node (lf 1558297154291384394) (lf 1130511267736879112) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3178761) (lf 140751448113160) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 1135024762163740739) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 8265060171711282511912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 1044920335634071572) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293509) (lf 9002839851673342902292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 774708755769425936) (lf 135253084520516) (lf 4765048839)) (node (lf 11611234443) (lf 774706000279355416) (lf 11611234443) (lf 11611234443)) (node (lf 61029271330887) (lf 9298077843139431333934) (lf 61029271330887) (lf 61029271330887)) (node (lf 138554170441932) (lf 891820488761327684) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 43432789794827) (lf 107212987547678) (lf 1153052357631524902) (lf 43432789794827)) (node (lf 93091568025198314593337380) (lf 963875879145439256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 954868679756546112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986683961) (lf 81372987424776) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238247673863) (lf 13086867510) (lf 9003056061838852423768) (lf 30238247673863)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 698136016963354636) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 130851279847436) (lf 3408153) (lf 3408153))) (node (node (lf 95119098552453) (lf 1134986279256260624) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 810742496161595436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1071941933532561430) (lf 1925315) (lf 1925315)) (node (lf 3408207) (lf 118757322850326) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 972891878788366358) (lf 1335429)) (node (lf 783718705347707014) (lf 8264916043329066860560) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1035945575395639430) (lf 954857684640268332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 16846274670) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869319544422404) (lf 1134986279256612880) (lf 130857453863016) (lf 79791760605869319544422404)) (node (lf 7449468967) (lf 954855485616750616) (lf 7449468967) (lf 7449468967)) (node (lf 16309199059) (lf 7896071253637961613364) (lf 16309199059) (lf 16309199059)) (node (lf 7986896979) (lf 1044943975603830854) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973581) (lf 878300894926897196) (lf 1153030369411907652) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 1135024762163740696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 123151745400904) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 8560027915313891016712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48932092846103) (lf 112163272884296) (lf 48932092846103) (lf 48932092846103)) (node (lf 1024061) (lf 6420241649148895789096) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 140747891376140) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 7969732108252646506510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 127554355527716) (lf 4630585349)) (node (lf 3825541157) (lf 79169669480464) (lf 3825541157) (lf 3825541157)) (node (lf 5302214667) (lf 810743595673223214) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 1130511269750145062) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 105557613084696) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 3154485289) (lf 95661135872024) (lf 3154485289) (lf 3154485289)) (node (lf 134704738771155) (lf 8265105214304626065460) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 138005085552756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 107214061092910) (lf 1071971073811923014) (lf 14161191059)) (node (lf 3825655861) (lf 7895981169550786134046) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 698134917183275016) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 9076680864566774104072) (lf 3219847) (lf 3219847))) (node (node (lf 156136825651220) (lf 116559171977294) (lf 156136825651220) (lf 156136825651220)) (node (lf 516143) (lf 954855485616865320) (lf 516143) (lf 516143)) (node (lf 193520556802136) (lf 1107970730014720014) (lf 193520556802136) (lf 193520556802136)) (node (lf 3473723) (lf 101165002326036) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 118759604551736) (lf 13221798021)) (node (lf 128105521160357) (lf 963849490866438160) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980237) (lf 7822284274044454305838) (lf 13758980237) (lf 13758980237)) (node (lf 1630363545428901930) (lf 1130511270958104632) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 774708756708950046) (lf 1153030367398641702) (lf 112711552868493)) (node (lf 1466419) (lf 1135006070465789976) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 963882476215304246) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 1099009161364930670) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136283269) (lf 98966985687092) (lf 1098997070293794904) (lf 117110136283269)) (node (lf 12886417576) (lf 9297969747952281223198) (lf 12886417576) (lf 12886417576)) (node (lf 2056413) (lf 138002669043720) (lf 2056413) (lf 2056413)) (node (lf 3457291) (lf 9003056017858387312648) (lf 3457291) (lf 3457291))) (node (node (lf 319523) (lf 756683904919994384) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 8265105207707556298792) (lf 1597507) (lf 1597507)) (node (lf 843811) (lf 140754333892628) (lf 843811) (lf 843811)) (node (lf 3227975) (lf 9076689878363098628116) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 89619861782544) (lf 127556637229126) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 864777994168942616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423038629232654) (lf 1135002771931119662) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135035764260307116) (lf 972885282054144068) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 81605370723237347941498886) (lf 963857187447791646) (lf 7969885253729721565240) (lf 81605370723237347941498886)) (node (lf 134702591025331) (lf 116553870278680) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881991) (lf 918839882334961728) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 6124994647185017716744) (lf 7047159865) (lf 7047159865))) (node (node (lf 47832446984211) (lf 117653516083254) (lf 1153052360986968152) (lf 47832446984211)) (node (lf 1466539) (lf 954849988058873886) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 738675560435449868) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 9076689873965052117004) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 711647909585862672) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 16845668388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375445) (lf 17181098006) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1153040261929697302) (lf 1335431)) (node (lf 1035923583015338118) (lf 7084333429808762830864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 918828887218683948) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 2097307) (lf 7449927751) (lf 7449927751))) (node (node (lf 92918464454789) (lf 92369915805720) (lf 135255903092846) (lf 92918464454789)) (node (lf 61026049777679) (lf 783720896249823256) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 98961281581108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1098987171132375110) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 107213927022636) (lf 1098992671441977412) (lf 114908697059469)) (node (lf 65424633258007) (lf 756691602441043998) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401673) (lf 1135030259721961544) (lf 5973401673) (lf 5973401673)) (node (lf 210014103650366) (lf 7305658325498614562824) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48932092846089) (lf 117653516124227) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 7895981175048344272936) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 738675560569667598) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 9076689875064563744782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 101166210285606) (lf 2483200005)) (node (lf 57727112224777) (lf 963849490866290704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 9297969756748374245422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 138002669289510) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 112155286855704) (lf 1153030367264423972) (lf 1140957195)) (node (lf 385065) (lf 95662746484760) (lf 385065) (lf 385065)) (node (lf 121510599237781) (lf 105558351282230) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 17181925584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 8560262136579375169606) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 7084333437505344225310) (lf 3825655849) (lf 3825655849)) (node (lf 15034163414) (lf 1130485978969063432) (lf 15034163414) (lf 15034163414)) (node (lf 3326211) (lf 8560181037701221892104) (lf 3326211) (lf 3326211))) (node (node (lf 1288081172555022350) (lf 123151745400899) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 7822284270745919422504) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 10403086356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408193) (lf 118757188632596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 135252279214136) (lf 1543577607)) (node (lf 1044936279962468516) (lf 7822338300747308433424) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832771277) (lf 918829986596061230) (lf 14832771277) (lf 14832771277)) (node (lf 16040943819) (lf 1130522266074546232) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401546) (lf 89620801306654) (lf 8560262118987189125158) (lf 918828891648401546)) (node (lf 16308920467) (lf 5234933784) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 123151745400886) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577872086) (lf 140753461534830) (lf 16577872086) (lf 16577872086))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 1099005866386817128) (lf 954862087049461892)) (node (lf 516147) (lf 954849988058726430) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1071941932593037320) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 1153056753664835592) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 79168461275152) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 882790749182656534) (lf 1990885) (lf 1990885)) (node (lf 3408201) (lf 8781623037976501747732) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 89619861930000) (lf 17181491270) (lf 11208417415)) (node (lf 4094009381) (lf 954849988058529816) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644899552838074382) (lf 8265105211006091182126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909359) (lf 1071964473856475204) (lf 909359) (lf 909359))) (node (node (lf 96216999387271) (lf 1135014319085289502) (lf 8560262128882793775160) (lf 96216999387271)) (node (lf 103916265447573) (lf 112155421147160) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 954868679756595264) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 8559964864919107715080) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532423) (lf 138551552344118) (lf 9076897090125446414440) (lf 118208171532423)) (node (lf 2056363) (lf 918821190637289502) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1130511268005314572) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 7305586271203111387150) (lf 3359007) (lf 3359007))) (node (node (lf 8412526037914533249156) (lf 7822131135164449013776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 94563234922540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 16845832248) (lf 7852564549) (lf 7852564549)) (node (lf 3539285) (lf 9076536757075279380502) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1153052356557783062) (lf 1597579)) (node (lf 22542605918217) (lf 810727101388193808) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 954857684640317484) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368171745412) (lf 95660598911000) (lf 17181884534) (lf 92368171745412)) (node (lf 105015105872015) (lf 94562832187416) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1135006070465953844) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 140754334302278) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 1008900880973791267) (lf 8781623064364780814404) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 7822176178857304195102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 8265105227498765598796) (lf 6510288981) (lf 6510288981)) (node (lf 17249042624) (lf 9002758780282980319240) (lf 17249042624) (lf 17249042624))) (node (node (lf 84628054252196339615170568) (lf 138549404860488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592311) (lf 783718699374067752) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1130512367651176462) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 140751448162318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 118758396592166) (lf 10000343173)) (node (lf 57728185999369) (lf 7527136352371890192400) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495245658989871172) (lf 95662746550318) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 860201) (lf 1071947981182058534) (lf 860201) (lf 860201))) (node (node (lf 3020005381) (lf 116553870237720) (lf 9076843009546522525732) (lf 3020005381)) (node (lf 368681) (lf 1135002771930857496) (lf 368681) (lf 368681)) (node (lf 134705007206597) (lf 1135012667535654966) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 1130538760896692312) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677893637) (lf 954858789453594670) (lf 9076843028238220197958) (lf 1677893637)) (node (lf 31339638497305) (lf 7895990176750040891422) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 1044949471886901256) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 1008922877850550356) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 954855485617012776) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 891797948303196180) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 135249863294996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 79169333690384) (lf 118760409858116) (lf 2617368583)) (node (lf 1400875) (lf 1008885487811280912) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 1135002771931070510) (lf 13758931085) (lf 13758931085)) (node (lf 16980418765) (lf 1130534360702631992) (lf 16980418765) (lf 16980418765))) (node (node (lf 25840603766799) (lf 107212987498526) (lf 9003056034351061729318) (lf 25840603766799)) (node (lf 64325255864357) (lf 105557948629016) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1135024762163740726) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 140753998405750) (lf 7986913369) (lf 7986913369))) (node (node (lf 17044108140563) (lf 105564055535670) (lf 140753461969006) (lf 17044108140563)) (node (lf 1548467) (lf 864777994706092062) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1107970729612066824) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 108861046964236) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 79170071887888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 114359612391446) (lf 1990887) (lf 1990887)) (node (lf 3440973) (lf 1153052356423565332) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 79170072240144) (lf 16376266868) (lf 1122313)) (node (lf 12684992677) (lf 774711497837576216) (lf 12684992677) (lf 12684992677)) (node (lf 123159329734800) (lf 98960878780468) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040935654) (lf 1107993270875504708) (lf 16040935654) (lf 16040935654))) (node (node (lf 6420178585566483398790) (lf 92362600939555) (lf 9076843020541638803512) (lf 6420178585566483398790)) (node (lf 134702591025301) (lf 116553870327832) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 7896161332227578953792) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 107761266884616) (lf 2072701) (lf 2072701))) (node (node (lf 117657878806662) (lf 105564055650368) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575925) (lf 963857187447881758) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 972862741059141644) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 107761669537806) (lf 3490079) (lf 3490079))) (node (node (lf 88858040197222780681601030) (lf 756683907067609104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1135001672419295276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 16845946950) (lf 16443580645) (lf 16443580645)) (node (lf 3490135) (lf 9076545764274534137878) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 936857584211116054) (lf 1106053)) (node (lf 127005338443943) (lf 774698305577123856) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661100425350) (lf 8265006130714777223212) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876133) (lf 15570526312) (lf 1876133) (lf 1876133))) (node (node (lf 79790579942186610048679940) (lf 1008885487811190800) (lf 134154915053656) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 92363808899096) (lf 3154468903) (lf 3154468903)) (node (lf 7718232147) (lf 864790089333997620) (lf 7718232147) (lf 7718232147)) (node (lf 131407344877742) (lf 138002669551686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 1008913530189774888) (lf 8560181070686570725444) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1008922871206674456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 954875276826345544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050845) (lf 135249057988616) (lf 17249050845) (lf 17249050845))) (node (node (lf 48929945346069) (lf 1008913531800387648) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107765) (lf 8265105202209998159902) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130537656284774412) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 130851414065166) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3375473) (lf 108862657576996) (lf 872488965)) (node (lf 31338833174537) (lf 7822230214356251344912) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 810743594062610478) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1107975678689460260) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 13086670872) (lf 9002758795676143108132) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1008900880973791256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1135006070466002996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 130855843618926) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 1153056757691367492) (lf 1543675923)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 8265105231896812109908) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 954875276826345539) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 864783491727278120) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 1071941932995690510) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506487) (lf 82473304375316) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 107764488110136) (lf 13221601413)) (node (lf 128105521160359) (lf 918813493921644560) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 864786790799114286) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638249640) (lf 140748629696550) (lf 15638249640) (lf 15638249640))) (node (node (lf 112709673787531) (lf 138546787147800) (lf 936857585284857894) (lf 112709673787531)) (node (lf 335889) (lf 98961281417240) (lf 335889) (lf 335889)) (node (lf 9002984002601856041108) (lf 123151745351734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974935) (lf 1108013062084804712) (lf 974935) (lf 974935))) (node (node (lf 5704687637) (lf 1008913530592428078) (lf 1153056757825585222) (lf 5704687637)) (node (lf 106115288703145) (lf 810734799580200990) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 891797947497889800) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 8560262102494514708488) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 1135024766928781398) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 1008898681950814248) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214430691536) (lf 1130531059751780372) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3342661) (lf 9076626827968315326484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 774698305241579536) (lf 17181474884) (lf 9597689991)) (node (lf 15772000427) (lf 783713199668314136) (lf 15772000427) (lf 15772000427)) (node (lf 52232104501263) (lf 954858784151945262) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554170441900) (lf 1130512371275055172) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 43432789794823) (lf 954852741804097566) (lf 1153056755678101542) (lf 43432789794823)) (node (lf 93091568025198314593337364) (lf 1008911876090232856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 963875879145504832) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597337) (lf 936830095480487944) (lf 7852597337) (lf 7852597337))) (node (node (lf 47832447000599) (lf 116559171977270) (lf 9076843038133824847960) (lf 47832447000599)) (node (lf 1564843) (lf 9298023791147809767454) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 698139315498287116) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 135249326424076) (lf 3424537) (lf 3424537))) (node (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1098963531296833558) (lf 1925283) (lf 1925283)) (node (lf 3440975) (lf 127553416003606) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1044949472826425366) (lf 1597573)) (node (lf 1035923583082487970) (lf 9297933711458680799248) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933166964805) (lf 963864884029227052) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 16846323828) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869320014209030) (lf 1135014318145765392) (lf 134155988795496) (lf 79791760605869320014209030)) (node (lf 7449468943) (lf 963862685005709336) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1130531063107223622) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973577) (lf 94568939175980) (lf 972891881875374148) (lf 1140973577)) (node (lf 31339772698647) (lf 1135030259721961496) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 138546787237960) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640652382) (lf 9002749773083725561864) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759285257) (lf 13086867528) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 6641602578033813061672) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 698139315632504846) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 7969741115451901263886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 130852890460196) (lf 1409392645)) (node (lf 2751766537) (lf 918813493921497104) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 7822230230848925761582) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 891803996086911014) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 4832124952) (lf 9076626836764408348708) (lf 13624270987)) (node (lf 3154485265) (lf 864786790262095896) (lf 3154485265) (lf 3154485265)) (node (lf 119311307530389) (lf 9298122882434240004148) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706483601589) (lf 135253890130038) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 1098992671576195142) (lf 12013723795)) (node (lf 35737953558569) (lf 8264916051025648255006) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 698136016694919176) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227907) (lf 1153029265873731592) (lf 3227907) (lf 3227907))) (node (node (lf 156136825651212) (lf 116553870327875) (lf 156136825651212) (lf 156136825651212)) (node (lf 516127) (lf 963862685005824040) (lf 516127) (lf 516127)) (node (lf 123710025179345) (lf 1130538755930636302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 107762072190996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 127555697705016) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1008885487811231760) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 7896071250339426730030) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958123) (lf 1130512370469748792) (lf 1958123) (lf 1958123))) (node (node (lf 112711552835717) (lf 783715955963707422) (lf 972891879862108198) (lf 112711552835717)) (node (lf 3691421747) (lf 105557411676184) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1008918473160097846) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 1130537662861443182) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966046916740) (lf 864790095440904244) (lf 1108004269548552280) (lf 98966046916740)) (node (lf 105565532881064) (lf 864777994169139230) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810587) (lf 1130522262853320712) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 9076842994153359736840) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 774698303697911824) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9298167911833444024360) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 10403102742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293511) (lf 1153030366190682132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 79169333936144) (lf 130855172161606) (lf 10134610055)) (node (lf 1417261) (lf 86866250678296) (lf 1417261) (lf 1417261)) (node (lf 12322920480632667160590) (lf 7896161322331974303790) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 138553767592108) (lf 1130522266879852612) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 87420906365067) (lf 1008893184392585246) (lf 972891881070067768) (lf 87420906365067)) (node (lf 99517816152213) (lf 117653516124184) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 7822338327135587500096) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862825528) (lf 7231799291609604079624) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47832447049751) (lf 117660831105078) (lf 9076897081329353392216) (lf 47832447049751)) (node (lf 1466523) (lf 963857187447832606) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 1044949472155336716) (lf 3473693) (lf 3473693))) (node (node (lf 6641602578041397330052) (lf 711647910793822224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839618) (lf 864785690750533676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852597349) (lf 11141341222) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 7305649325995941199894) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 9076843001849941131286) (lf 1597575)) (node (lf 1384489) (lf 783705504831881232) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 7822338316140471222316) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 2097403) (lf 7449927719) (lf 7449927719))) (node (node (lf 756683911430455428) (lf 94560953065496) (lf 17181818990) (lf 756683911430455428)) (node (lf 96218744414351) (lf 810742494416699416) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 954862082686779444) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1130537660177088582) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 107213927071788) (lf 1107999870696734788) (lf 114908697059465)) (node (lf 34638307581975) (lf 7084306415907579953182) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 954875276826361932) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720439936224313406) (lf 936839991085285384) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10330428896601853558792) (lf 117660831105096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091061) (lf 8264916056523206393896) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 747682759824424974) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 1153030365788028942) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 107763280150566) (lf 4630683653)) (node (lf 3825541129) (lf 1008885487811084304) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 864786790262161454) (lf 1679437) (lf 1679437)) (node (lf 860263) (lf 1130522264866586662) (lf 860263) (lf 860263))) (node (node (lf 1140957189) (lf 5235040280) (lf 8560262117887677497380) (lf 1140957189)) (node (lf 4362461201) (lf 954858784151683096) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771141) (lf 954868679756480566) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 1130531064315183192) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1220629) (lf 95668451000366) (lf 8781623065464292442182) (lf 1220629)) (node (lf 3825655833) (lf 783713201413275678) (lf 3825655833) (lf 3825655833)) (node (lf 15034163412) (lf 10402988040) (lf 15034163412) (lf 15034163412)) (node (lf 3350935) (lf 8781541966586139164680) (lf 3350935) (lf 3350935))) (node (node (lf 1288081174635470870) (lf 123158389325902) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 105565935485086) (lf 8265006128515753967656) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345474265) (lf 747682760227078164) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440961) (lf 127553281785876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 17181376568) (lf 2617319431)) (node (lf 1044928033423917192) (lf 9298077826646756917264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027432077) (lf 95662746697774) (lf 14027432077) (lf 14027432077)) (node (lf 16980467917) (lf 1044936279022436408) (lf 16980467917) (lf 16980467917))) (node (node (lf 918828891447050372) (lf 864780749256523806) (lf 8781623047872106397734) (lf 918828891447050372)) (node (lf 1089970077883973778) (lf 117653515976728) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 47834326425623) (lf 138546787237942) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928259798) (lf 140754334629998) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 954862087049461892) (lf 1008905279020490804) (lf 1108013065641574504) (lf 954862087049461892)) (node (lf 417835) (lf 963857187447685150) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1130534357481406472) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 78074720927756) (lf 3211535) (lf 3211535))) (node (node (lf 1400995) (lf 864770297587499024) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 783720897994670124) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 9003056024455457079316) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 107212047974416) (lf 14497218648) (lf 13355901063)) (node (lf 3020201997) (lf 963857187447488536) (lf 3020201997) (lf 3020201997)) (node (lf 123709085556881) (lf 9298122879135705120814) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 1130534361507938372) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938927759) (lf 774711505823563816) (lf 9002983986652628320312) (lf 96217938927759)) (node (lf 134702859493557) (lf 963882476215304216) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 963875879145553984) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 90169080578056) (lf 2072827) (lf 2072827))) (node (node (lf 86871553228934) (lf 105564055601216) (lf 1153055660595642472) (lf 86871553228934)) (node (lf 2056347) (lf 7896125284738862252062) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 891797947766325260) (lf 761933) (lf 761933)) (node (lf 3408159) (lf 7969669057857863204878) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 7895918111459421437968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 954857684640120876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 13154607172) (lf 7852564517) (lf 7852564517)) (node (lf 3359063) (lf 7305658333195195957270) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1153056754604359702) (lf 1335443)) (node (lf 57727112241189) (lf 7084360451406527102992) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 963864884029276204) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1130512369127571492) (lf 16040927463) (lf 16040927463))) (node (node (lf 92368641532038) (lf 95668450738200) (lf 6789149506826970382372) (lf 92368641532038)) (node (lf 131403384938639) (lf 918828887084204056) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 7896125296833490157620) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 118761215713368) (lf 7852679253) (lf 7852679253))) (node (node (lf 114358941237388) (lf 1008900885470511148) (lf 9076770969544670511172) (lf 114358941237388)) (node (lf 93696104730989123407855638) (lf 8264898036627138740254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 1135023662652096590) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304157438144) (lf 1153012773199069192) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330573028832560988168) (lf 138546787188803) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 7822203205952626606120) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 114359612325902) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 9076770939857856561166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 127554489745446) (lf 11074084997)) (node (lf 101716168335525) (lf 864770298527350800) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052438445024641036) (lf 954858784151748654) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638249700) (lf 1098969578946330662) (lf 15638249700) (lf 15638249700))) (node (node (lf 5167489029) (lf 116561319460888) (lf 1153049058962374692) (lf 5167489029)) (node (lf 4362444817) (lf 98959670804504) (lf 4362444817) (lf 4362444817)) (node (lf 134704470204565) (lf 112155286896694) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 1071984265065775208) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3556974613) (lf 954858784151855150) (lf 1153049061244076102) (lf 3556974613)) (node (lf 3825639449) (lf 8264925058224903012382) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 1130494775062216712) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 1071971069651173384) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 1135023665269669972) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728441) (lf 963862685005971496) (lf 141300197728441) (lf 141300197728441)) (node (lf 1013431976714764496) (lf 1130512368053829652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178821) (lf 17181081620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 734173610343907344) (lf 127556503011396) (lf 4764852231)) (node (lf 3154485291) (lf 8265105194513416765456) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 918829986730311726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980418733) (lf 1130537659237564472) (lf 16980418733) (lf 16980418733))) (node (node (lf 43432789811215) (lf 918823944785068062) (lf 9076843010646034153510) (lf 43432789811215)) (node (lf 64325255864341) (lf 918839882200645656) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 1135030259721961526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 140754334695542) (lf 7986913337) (lf 7986913337))) (node (node (lf 30238247673875) (lf 105557613084726) (lf 140753864622196) (lf 30238247673875)) (node (lf 1548459) (lf 864777995108745246) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130538755527983112) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 13959790604) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 954842291477086224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 138002669158422) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 101165136543766) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666230281) (lf 107212048023568) (lf 16510484598) (lf 22541666230281)) (node (lf 11611185293) (lf 783718697226534936) (lf 11611185293) (lf 11611185293)) (node (lf 15034097808) (lf 98961281433652) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 1130538759554515012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 92369915920424) (lf 9076897063737167347768) (lf 711647915559436422)) (node (lf 103915996881045) (lf 117653516173336) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 8265096213702441074752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208915598835804) (lf 108860778528776) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 117658348609670) (lf 105558351306816) (lf 117658348609670) (lf 117658348609670)) (node (lf 532541) (lf 1008893184392675358) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 1044920335097200652) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 108861181181966) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 6420241635954756255760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 864785691287486508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1704091) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 7305793441184017317910) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 8560181045397803286550) (lf 1138821)) (node (lf 127004935774343) (lf 774698305979777040) (lf 127004935774343) (lf 127004935774343)) (node (lf 126457193447558) (lf 9298023798844391161900) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443547845) (lf 16846225512) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760533807327459983364) (lf 1008913528579162128) (lf 135254426697816) (lf 79791760533807327459983364)) (node (lf 3154468879) (lf 918826688060915736) (lf 3154468879) (lf 3154468879)) (node (lf 102158438002440724053245970) (lf 864790089736650804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 909417) (lf 972886381565771846) (lf 909417) (lf 909417))) (node (node (lf 1187857) (lf 783720904101576748) (lf 8781541999571487998020) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1135023662652096536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1135019264605519944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050813) (lf 17180983304) (lf 17249050813) (lf 17249050813))) (node (node (lf 31337759301641) (lf 1135012670153392192) (lf 31337759301641) (lf 31337759301641)) (node (lf 499757) (lf 9298122870339612098590) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 1107970729880502284) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 135249460641806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 13959987236) (lf 1409359877)) (node (lf 57728185999399) (lf 9297969740255699828752) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 7084360467899201519662) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 140748495478820) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 105557411520536) (lf 9076545771971115532324) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1135001672419213336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400518164) (lf 8265096207105371308084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 138004682899566) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 878300895061114926) (lf 972891882009591878) (lf 10134659219)) (node (lf 31339772813353) (lf 774706002158518302) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287234073) (lf 9298167936022699835476) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))) (node (node (lf 156134677839884) (lf 1008918477656555596) (lf 156134677839884) (lf 156134677839884)) (node (lf 516151) (lf 92363809013800) (lf 516151) (lf 516151)) (node (lf 193520556818524) (lf 1130534357884059662) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359035) (lf 90169885884436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 108863999754296) (lf 11074183301)) (node (lf 128104447402121) (lf 79170072281104) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980293) (lf 7527136368864564609070) (lf 13758980293) (lf 13758980293)) (node (lf 15638233256) (lf 140754334040102) (lf 15638233256) (lf 15638233256))) (node (node (lf 95117487743109) (lf 138551552344088) (lf 7969885243834116915238) (lf 95117487743109)) (node (lf 532497) (lf 963869282075574296) (lf 532497) (lf 532497)) (node (lf 9003002017000365523092) (lf 138546787188790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974903) (lf 1130538761970434152) (lf 974903) (lf 974903))) (node (node (lf 83418980840614172431630340) (lf 1135002774548742190) (lf 1044953874765250648) (lf 83418980840614172431630340)) (node (lf 12886417588) (lf 7822230222052832739358) (lf 12886417588) (lf 12886417588)) (node (lf 1810643) (lf 1130512367248523272) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 8781623031379431981064) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922744) (lf 7896161319033439420456) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 936856484565254164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 13960265798) (lf 10134560903)) (node (lf 11745452171) (lf 810734797835190296) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 963865983540903982) (lf 61028197523471) (lf 61028197523471)) (node (lf 128658162942124) (lf 114362363895876) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 43433863667727) (lf 954849988058832926) (lf 936856486981173304) (lf 43433863667727)) (node (lf 101716973740197) (lf 1135012667535654936) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 1008911876090298432) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852597305) (lf 8781316786604770230280) (lf 7852597305) (lf 7852597305))) (node (node (lf 30238650327059) (lf 116553870237750) (lf 1153049062452035672) (lf 30238650327059)) (node (lf 1564827) (lf 918821190503039006) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 698140415009931276) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 17181016076) (lf 3375389) (lf 3375389))) (node (node (lf 99517145063557) (lf 6420178585559972954128) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 7896017206044386557996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851)) (node (lf 3457359) (lf 130851950936086) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 140751448227862) (lf 1138823)) (node (lf 8486285992611741450374) (lf 6641611572038928285712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 1008900880974020652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 16510050422) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869320014209028) (lf 89620801110040) (lf 135255500439656) (lf 79791760605869320014209028)) (node (lf 25841409253391) (lf 1008898681950502936) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 864785697394393132) (lf 1044949475913433156) (lf 1140957193)) (node (lf 65424767508503) (lf 6346436652957855711262) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 1135023662652096584) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652350) (lf 9076536749378697986056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48929945329673) (lf 116553870278723) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 774711498508697640) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 698140415144149006) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 7969876223440722624526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 135250937036836) (lf 2483134469)) (node (lf 7046766629) (lf 79170072133648) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 4832387096) (lf 7969885242734605287460) (lf 7453250302387237781643)) (node (lf 385069) (lf 95662343831576) (lf 385069) (lf 385069)) (node (lf 134704470319301) (lf 9298167918430513791028) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 138005219770486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 864786790463569966) (lf 1107999870830952518) (lf 14161207443)) (node (lf 35737953558553) (lf 9297933719155262193694) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687700) (lf 1130481580922486792) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260675) (lf 936857583271591944) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 117658683621454) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1008898681950617640) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 698140415546802196) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 108861583835156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3441023) (lf 130854232637496) (lf 1105927)) (node (lf 128105521160329) (lf 1134986279256653840) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432133) (lf 8265006131814288850990) (lf 14027432133) (lf 14027432133)) (node (lf 1925323) (lf 114361558589496) (lf 1925323) (lf 1925323))) (node (node (lf 774698310208405636) (lf 878297595452440606) (lf 1044949473900167206) (lf 774698310208405636)) (node (lf 12148170899) (lf 4832280600) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 116553870327862) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259798) (lf 1108016360619688046) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 116558232961156) (lf 107214463893556) (lf 140751985573976) (lf 116558232961156)) (node (lf 516157) (lf 86866250874910) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1044920334828765192) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 1153049057083326472) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 783705503086870544) (lf 417827) (lf 417827)) (node (lf 581699) (lf 6641611587432091074604) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 1044949472692207636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 134153707094086) (lf 11208351879)) (node (lf 3020251173) (lf 918821190502694936) (lf 3020251173) (lf 3020251173)) (node (lf 12322920488879339945998) (lf 8265096203806836424750) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 1044949475108126776) (lf 96216999387275)) (node (lf 134702322573461) (lf 123151745351704) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 8265060184905422045248) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 7305586267904576503816) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84023517546404981246148614) (lf 123158389325878) (lf 1153056759033544792) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 1008893184392626206) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 828747552983023628) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 140751448145932) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855906) (lf 7526983229984559317008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954875284410613892) (lf 94562832269356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258181) (lf 16845684774) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 7969732112650693017622) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1153049058022850582) (lf 1204363)) (node (lf 2751782949) (lf 7527055287578597376016) (lf 2751782949) (lf 2751782949)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663))) (node (node (lf 79174032212100) (lf 94568939094040) (lf 135256305746036) (lf 79174032212100)) (node (lf 131403384971431) (lf 94561624227864) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 963869282075738164) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 1107994370387132486) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697043081) (lf 954857689941966892) (lf 140751448604740) (lf 114908697043081)) (node (lf 65424633159703) (lf 756691603649003550) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 963882476215320652) (lf 5973401625) (lf 5973401625)) (node (lf 141304224555201) (lf 7969741112153366380552) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10330573011789929414664) (lf 123151745351747) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980091053) (lf 783718697763455016) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 882790748645785614) (lf 778271) (lf 778271)) (node (lf 3211569) (lf 972891878251495438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 108862791794726) (lf 4630814725)) (node (lf 7046897705) (lf 1134986279256506384) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 95662343897134) (lf 42336231399437) (lf 42336231399437)) (node (lf 860261) (lf 1044926383417786406) (lf 860261) (lf 860261))) (node (node (lf 3020038157) (lf 13086867480) (lf 9076770951952484466724) (lf 3020038157)) (node (lf 532527) (lf 963865983540641816) (lf 532527) (lf 532527)) (node (lf 119311307415701) (lf 963875879145439286) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 1130534362850115672) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893651) (lf 95662746656814) (lf 9076770970644182138950) (lf 1677893651)) (node (lf 35737953542169) (lf 783713201815928862) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 16845438984) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 1153030365385375752) (lf 3416479) (lf 3416479))) (node (node (lf 1288081174635470862) (lf 138549404860494) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 918826688061177896) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 882790749048438804) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506497) (lf 130851816718356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 123158389325859) (lf 108864805060676) (lf 4764803079)) (node (lf 1044936279962468488) (lf 954842291477528592) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738501) (lf 954858784151896110) (lf 14832738501) (lf 14832738501)) (node (lf 16980467885) (lf 1130531062167699512) (lf 16980467885) (lf 16980467885))) (node (node (lf 918828891648401540) (lf 864777994370547742) (lf 9076770953051996094502) (lf 918828891648401540)) (node (lf 1482805) (lf 123151745204248) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1008922871206674486) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577773782) (lf 1130538762775740532) (lf 16577773782) (lf 16577773782))) (node (node (lf 116560313360516) (lf 1008913530995081268) (lf 140753059315816) (lf 116560313360516)) (node (lf 1414164371881738282) (lf 1008893184392478750) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 1098963530357309448) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 7969633027961332547596) (lf 3244303) (lf 3244303))) (node (node (lf 1466531) (lf 79169669234704) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 783720898397323308) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 891797948437413910) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 1153049057888632852) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 918813493921603600) (lf 15570960488) (lf 13356032135)) (node (lf 11611234469) (lf 1008893184392282136) (lf 11611234469) (lf 11611234469)) (node (lf 15034097868) (lf 9298167915131978907694) (lf 15034097868) (lf 15034097868)) (node (lf 7449960527) (lf 1098986071620747332) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911371) (lf 783718705078321192) (lf 9076770962947600744504) (lf 96217938911371)) (node (lf 101716973625493) (lf 1008918473160097816) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1008911876090347584) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 91268592222216) (lf 2056435) (lf 2056435))) (node (node (lf 963857191810515078) (lf 105557948653632) (lf 1153056760107286632) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 8265060166213724373022) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1024093) (lf 1130512367516958732) (lf 1024093) (lf 1024093)) (node (lf 3440927) (lf 9076473702282449567758) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 6346436645261274316816) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 963864884029079596) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 16845930564) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 7969741119849947774998) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 91270471270436) (lf 1597587)) (node (lf 3825541159) (lf 810727102596153360) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745161) (lf 1008900880974069804) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1044925283906158628) (lf 16577798375) (lf 16577798375))) (node (node (lf 92368641532036) (lf 107214061027352) (lf 7969741127546529169444) (lf 92368641532036)) (node (lf 855780147877691534) (lf 94563234840600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 138003206504536) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114358941237384) (lf 1008900880973979692) (lf 1153040265016705092) (lf 114358941237384)) (node (lf 93696104703966975552176150) (lf 9297915704756752678942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 1008923970718318670) (lf 5973385289) (lf 5973385289)) (node (lf 141304157438144) (lf 936849886690082824) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330573028832560971784) (lf 138551552344136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 8264925063722461151272) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 138002669092878) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 1153049057485979662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 130853024677926) (lf 13221568645)) (node (lf 92919941079177) (lf 7822284257551779889168) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495245658989871116) (lf 963865983540707374) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 128108541542568) (lf 1130537658029604902) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5167751181) (lf 123151745310744) (lf 8560118003799113007142) (lf 5167751181)) (node (lf 532525) (lf 864790088797028376) (lf 532525) (lf 532525)) (node (lf 9003002018649834406084) (lf 5235081270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1130534363923857512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704458261) (lf 954870335063883822) (lf 9076870049835984470086) (lf 5704458261)) (node (lf 4362543145) (lf 810734797969588254) (lf 4362543145) (lf 4362543145)) (node (lf 778315) (lf 828747552714588168) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 1098992667415445512) (lf 3547567) (lf 3547567))) (node (node (lf 855771350710796430) (lf 1135023662652096579) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 1134999473396187176) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 114359612375060) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 7969822183543728963604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 711647910458277904) (lf 130855037943876) (lf 2617434119)) (node (lf 3154468875) (lf 9298122862643030704144) (lf 3154468875) (lf 3154468875)) (node (lf 43435743043599) (lf 7822338317239982850094) (lf 43435743043599) (lf 43435743043599)) (node (lf 15369609389) (lf 1130538758749208632) (lf 15369609389) (lf 15369609389))) (node (node (lf 43433863553039) (lf 918841536971112478) (lf 1153049059096592422) (lf 43433863553039)) (node (lf 64324987297813) (lf 105558351282200) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 918839882200711232) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 76974940848136) (lf 7986815065) (lf 7986815065))) (node (node (lf 30238650343447) (lf 4832387126) (lf 140753998839926) (lf 30238650343447)) (node (lf 1548443) (lf 7822284265248361283614) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 140747891343368) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 118756651761676) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 963849490866044944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 810742494550982700) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515)) (node (lf 3490125) (lf 108861718052886) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852274697) (lf 954842291477438480) (lf 2097360) (lf 40133852274697)) (node (lf 12684992653) (lf 810740295393411096) (lf 12684992653) (lf 12684992653)) (node (lf 123159329734800) (lf 963869282075590708) (lf 123159329734800) (lf 123159329734800)) (node (lf 131407344877742) (lf 140750642962500) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 92369916067880) (lf 1153056756886061112) (lf 783705509597364358)) (node (lf 134702322458773) (lf 123151745400856) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 9298113881832055013440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585662906428) (lf 13959757832) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 963857191810515078) (lf 954868679756505152) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 1134993975838097438) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130531059214909452) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 13959806990) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 6641602564839673528336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 864785691690139692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 2056400) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 936856484699471894) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce441843e3879a0f8a941c8370f8d4a06940903d042e40aa940c22f0446407a0eec1c903b949fe0338096a4fb0a7c33f527b840619fa93cc61d0c791a3e37b868ea4ef1d443c1468f8d1e158293ac261015603ea939cf5d02163dfa938c6b30e15035e093814e81a7034c00380d6a4df0e940af81b4a4db0ea407381b6a4d71abc35485eaa4d31b14386481387121c023dbc813102a1eda0e1c1a103850f268f7877682af1bd4385868d0c0217aa0a8c1510012055a1e3c1d1007a182417c824903e5027e1e48359078d027604f80050139499e02483ee8e57124400f80110a0213fc31584068e53000c3958728881701d420552658b4e498e3898765a30a202a27dc8330ec9102e1eb84fb0c56102a930c5fd07d9497e1208640a4bb074c1228210a4b717c40ee524587ae491225dc4f1081112be25784bb0ac149663118210a4af005c0bb5255824e05ea202c3d70809494e1ea81d100960082928c4890ac1493e13082808eb320e43ac524d9b4e36942b0524b8c16012c1f847c390121f0a924c8390f011b5634686d4880b13cc20252478c4248e2922c4f30811490e24d8aeaa483049c91fc04705fe054a3c4c4f10da91cd639a8788815f0694057523d815a03f291dc3d7080948e61eb8406a46f189c918c62f054148a61eb92308e7f1df42d3873f102d1dce9148772a33f19bc15247798e761de23f3d19f0fcd48d6326867aa4671f8441d52318c5e101a917c62d0421084e0e98212a45b04b40ba522b824e05d2914c84b1015489e2f086b8a44b098415252238afe1302910c3d70815487e90785a6a43b0f5c317840aa437074c3178212a43312242634751905a1d423f0c84b0fc11d6e411875aa42f15ec22e521590721efa909c62f042148463b4880c8e771cec3f3520fa32220323fdc8150ff547be39c87f88f4b1fec40a87a493f71f0c404878690331e74419876a8e8309848e646838342069407e41c588ea1a0c0e288190e2e20644fd8a1518aa0b145cc91810e8230a24fdc3ab0ce60ae41598a47149e27ec2c9918123dd206690788191471483e16382b71429483635183850dfd482e3268664a41318948ff86d0a40f189433d48499092212c3cc520584c20a82901c61f0c794236363909298f717ec35c85db0c7928162e786d08c8f191c37286e72095191e82686e92101191632285cf0c8d1cf682890850dd642320e2ca050e2e11d40e2873d18f547fe2ed85e10cf51dbe2e785d10cf50b8e16582e28e7b0e0c3a08d0d0aee475c4228ae90e7a04f43b781aaa3fb164c8cc51e5a2fa21123a0c3830b2619c48f28a4f15e2331c09e83a70e26212442887410e761d9c3f381ab034e14ec085846ea3cb0e0c2bb91d7107621143a0873d10921dbc0d5813d23c931ee6498c9b0b2619c42bb838b18f60e9c38991e390921d048e7c83b0e0146ee31286d0838b11d45028717038a0e2c1c38c11239e46ea0e2ca05071a1a0c0e283bea37321244258824838b15ec2d885b908ea1a0c5028717068a46e48fe91bb235a20ec3a08849038a47ea8ddd1ff149d071633885930342071406c91e323fe0b148d68ba710760e9c3a088490e2546e634d91b90342070c0e280f7239603648f191ff0d4247f42c98671058a23fc4808ba717760e9c8fb87130042213409787372375480630e8644a3ff0b145df51b9a3fe293c6868b712372462a8ffd1fd236e47c48fd51fd948e0b145dc51fb8ce2164c8f487130d8e47e61d68b4ea3ef052c1f584c890531cec41451f5870e46da8f9c71123e3461441d51ef8e26287c8f6c84d23d746448eb51e5a3ca47a62c986710e19479e1c783bea3af0e0c8eb51e58d8e2b3a8f1ca47149e164c33891e30e1a1b1c51551e38716460a8e9c1d503ae0dda502c71b08ea281451c82c10cc22ff2502c37d08ea478450282c3058e474c19c8593074219c48efd1df077147861638a46a3bf45fc38951dd885e15828edc35d054147663a0879f0639475e2bb86a30dfd47568d883b8a3a711d450f91cf13f547463d98769907e1da28e7c26108aa47360f083930501472e07c81c4a39304bc0e1479b907e1e6a8e3c3d907b615828e2c87510e600828e1c2cd05c9470624184e0a37f0fac01051bd85ce46d28ddc5770ed220f40d586ff026a1a6c26151b99a1a03745b851b78aee1c028dac26107260dda8d9c5770355281615f82c7140946c68c887b2a35f291c07389ec8feb1d043fa84e0a35b15dc37f51ab8bf618f28d4c60707e5469e3bf878b906e1e2a341c4750d06291c1cc86710b261c4c42487410f62469c1d78a3914560cc41be83b8a34f291c50a82b714720ec44f691a181ce462a341c2c723411a0634085d90d0546868d091a7075e46a28d0c1af076246828d4d1a905722cd28d4c103057231528d3cce116b6040e06e918a8203040400781028f731cfc3dc51a58ce61b1c38751a38ce2164c363870ca3432d6c1d9881985723112393c727103217328cfc82b10a14676339919b8b2e1c4a8ccc6710e25465e0938020a32b06840e251938912130a8c8c83f1079463e3d8918d90961dca8c5c5950ce20eb43899189836e461e429877b902a1dea8c2c84b1091460e42488510e821cec41d87e70e0214ec2375181868a0e341df517f9092212c3d8517d8e7a1dba8bdc5870b4d16ae2b5837d035516a62d585370b51) (ReplayFast.packedGroup 6 0xf821f3c3cd07cd08060e5820083f7072c0fd43fd879e0ff20fec1cb03f91f7e1d991ca87ff0f3c1ff47bb88324bc23bec7bb0ef91dc63dd87708f5320543d447af902a1f7a399c7af0e651d263d787488e63202439847cd90121f32325c82b0c95028e41580a28fbb20ac3ee47d590561f523cec8330f391ffe41f87fe8e9720fc3a5472f907e1cba3ecc83f0fb11eae42587aa8f3f212c3cf474f90721d3a392c8370e49192e410864a8fff207c32545cd903a17323fec81b0b99150e40385428fd3200c2a147ab8ffa150a3d4c8050a851d2e3ff8542890f1fa424343578f560d5a397c7a906ad028e3a580a280071cbc001472d8e5a000a392c72500051cc639880028e671ccc00152f98e06180497c534180ba4d0296ec52d25b94c46031931086170f5c18552b78dee4ada950c3db254143f603190fca4db1654936526787aa499a8f3c3af23cd101603a8404a4c30f54930524580ea4912099c1a302651a6637b869884d70754135420f83a6083a219c3d9086507d60e881f483e707440f941ef83a207ba0f8c1d103e1082e0e9820a87df0f541f743f587aa0fd2385c6f50e150b560eb82d489270f6c24941ed83a207b20e0c1a10381071e0d081c6837f06840df51ad871646b21f8c3d507e10fb61ea83eca4bb01cc92e521b80ee486a925c3d524954df622883f0a6f70d241c6834aa6f3122427e52f1806a4bc29bbc06b26eb189c91c440987ae13c420453738c9a198a22cc60308b14dc6121936f80d208460e9862904214db616b81528f2b1ebc3ca536b8c4a1b3a9b4c03f25d549962c492648ff3150c3fc84e0a6cf001c07f420d83a618b4106522f83a648ba3f6c83f0fd94d9616b8146a5e30f342f792f0a6c70f3c9b1521d80ee48721f2c3cd07c907fe0e581fe8213042404453198c024c629b1c4cf07f94bf60e592fca6c312dc29848018a861fe63fc883310014d7e308930ca6bb01c4910535b821e02229acc62d0d9d4d5e3278560a6ab19343818662a6a71efc0455351a54602129a7c7950b9a1ebc40e532d80ea4cb29a6c4ad0ac1208e02f8822a69715fc26153498c42101e1eb806b080d1d4e41b87528ebf015c0c08125062e136c3af9310a68f00ec04d53138bfa12dc98947a790961e9c1ab53458c424b62986c1cb04424c329a1c5f901194d06309846707f54cfe1869310a67b00ec04b52598d1a1b42909c1d3242513260e99258898b13142a384c887e70f541f9533b81d61d5c3e553398c3e18fa99bc35d053d4cd632185d30d9d4cce3118247011d11661ea8458a6630bec25c86bc85d30bcc1748376a65f0bec0a8532d8c424912995c5dd0bbe0082994c28301fd4c9e1e7831725da4c44980d3010f994c961eb85f908b3011422d83f088931164224856089770f5c30f84baa6471a441bb532183a6084298fc621011f17f4321408d8c9a199a000c08d0002023a98ec3cd00560f9298dc61d0cfd4bee97d870304c24734336531387aa4c4a97bd2f70cc54c6634687030d6d4c5e3b48774a53309a41bb47bfa5321efa98ac02b0a094c4e02483f2a623072c30d81fea4bb188c92e530f87aa17f41f9530d851207f2985c3cf0c2e13341fe5309800a005430384b507e51f1e3e38187106e1d0c0455307896e053a982d2150f914c0e25c82fb02a54c064048792a5ff13bc2748560a5fb0a2c0fe52fb8e064be633292f78bc21ada282c3cd0be612641f245038a06153c282522980ee48a297ac4890a014bce34686070bd54bc624d83e4a5df181c25a9288a3530f548d452e3862e4b8a7b4c029004a3da2976c61709b60ff23a3c8090e8d4bae033809a881318ac03584088bf717ec32152e383964b8a974c1cb051207f4074882d8f1e1d5e4168756a5cf00240028174a5cb00140bb52e38c22017c0ff440387ae100a411c1cb024a060c18681ff0ebf05bc3c888230ebd4b86127809c861701c4203430786160d6c18352dfa30e06d296ec57925b716642de521380ee484a96cc5fd0c7905f60be8fab031e412a0bec18d03263eca0bcc17d002205e296bc343067e2afa360c6c11f66412c0c18fe28d831b047d5818b1f491b060c881851fb91aee093814c8cdb1b042e986ba8cd319b42e88668a5ab1a8c3538cfea5a71c6c2e152d18c9a19f2967ca6b14ce0c9453452cd8bd20082965c12702ed4b262e785d10cf93e6606f86751f314b1e05280fa8daf1bd438e46d38da6176c36b52c58cc21c628e4c1a1239215822e2c3af2449170e2e285450b851eb642a83570f761eb2961c31d109e1e8e41987a2a583173c33e52bf875e19f295ec59b0b794aee05280d0a573069406852b789161a6295ac0a501f94ace0ea826300414a5e02b9296a56346040a652af875e0efa8b6c2830cfd43f630d83fb879e0fea87bd0fd0dce1b9487b50fda1fa1bac8b652ad8c4e19ea955c3cf00c60ff2879c6dd0db643ca954c35f06e20a02953c049029d4a960e986290bd5432602a805721914a8e3c58742a54304bc2748492a53f18a433d529d85061a0294dc0890f031e0494cc8390e894a5e1e783fb252b0224949c7c7106e1d0a948c011002e03f2947c6d91d5d4a36130829ea517128442087ef90661fba944c3d5007e0fca943c5eb0dee1a4c2b052858c3a18fa41ec335068232c2418c0030efe20dc3924737907a1cdc40685a48e73)) (q (ReplayFast.packedGroup 6 0x531e2c4942ca98b1b1c37754c38b224614a60c3ad292d47ce2c883ad0d8a47cca2454bf88ea15ec2de54b7818e52daa5ed185233316541d69198a977188c31e54b98ce61c4aa5bc0c3004152d60f08250a967180c1f954b190764614a57c5972859507e2b786ef283e1bfa3d7c7af087552b623a94ab81960482a54c427087546e68dc8688a94f109c338846ea94b0b34a4854a383ee0c6aa48c3852921528630383f0a93f20ec3f0846ea93b01bc152549b891a04caa4cc0f3053d20d63dc8834a92f1b14388549590764832a49c59501ce06e2a48c2e50f3a210437f548f871646daa46c703291707841815489871e50d2a43c48909fd521616686c703f20c6c3d1884f2859520e3628cc38d8e330aa40c42708dd51fe2b9838b0e0151f60378020a8f709e41bb82d528f3174c777547788f2170aa3ac6a10d463252a39c285063551c619a86c7285a1a842919440a8df0474090828100ca51b6124941aa8d715bc90654698d8e0c72a33c7d9087d50de36682cd286d51961d583ad1669518e1c89434a84f0ecca1354618a1e16a2a2fc3ad23121c42a2ec62b0805516e3f38468a8b3164c213944ea8af19e43895447a88e11a2a2ac13d0355514e2ec863ca8a321348c8920ca89f1c4c3f3846ea89b1b1c3508593074e1c448f891aca89715bc35086fea8931a848d654478fce1c52a22c6c722f1510e8f886fea8831bbca1fc739109d50f6240874aa8771ea442954398fde1282a1bc7ad0e2950d61d783c4a8670ebc15244ab89561582a18c6cd0e2150be8c2942d874e1b1c388542b8a9e12faa12c599284950a6a0e843ca84f03d48fb54258a5a16faa11c0f5054950860fb82a0a83f1ce44204195a81e0652a0ec7dd0ed9506e01e809a8ff71fec42954198c56101a3d7c7af1089505e30481eea82b210439c86f2a8270e14906813d108a45f40d5541188661582a07c7690ec5503614082650cc5501e26184bf1feb01249344f13808e501a777c5e10cc53bae2ff81ee80c301d491d405f9fea017c03180611dd5017e7fa8f1300be3bba7fac05300aa015c7fa442b8bee4ef21abc9db139e039c4e44315807a07c2188c22b277909ce028810d0109028e0e483cf0e8a1d0c924878b2506077498883fb07fa09cc1378315062205ac1ab87290856028a8cbc06d232d502e30d81fca8134ef4087929aa47f12e491f540782560532a02c029021e4a6c9f64001821e0002a01c07126e94d4e9a98504a717127c9c55401a42a01540e5802b0bde1ca41f283e3085615b49ffc46f0fd31cec3f453fd8bc21af29fdc7430f1620ca16cc2d903b54f9630593e4a7ab011c9ea536d8bee4db29fcc59d23294fde34882d4a7eb01cc99053f3808e182417f81f2a7e301141f753ef8b72046423d53ed8be24ef29f5c60b00960fd29f4c7b307714f9e015808a821300940288108a7cb012c1f944eb89d613942b053e3888215823c2c78503bd4f862f793daa7bf12dc93353dd8bfa20da8d4c049235120de0228836a7b70f941f1856d09064f6621f87dd0fd14f5e2fa93bc8993090426452fd8c2a4bf29eac24b0bfe4f4e17b81f2a7a301dc92353cf8c2a20aa9e4c2db27914f3603a9246a79717dc1f153c98bea077a3c8c62106151e163c281468eb71d6c3c853c781124a8c0fe53c5842a19129e1c6210c854a4e3118642810f4a4c04353c180d2026a3a6c7250e9a03029dfc05b234e4e12994c0650222029499453bd805e09d40ee53bb806a0b640ef53b980be0c340ff53b78c1207ca5ccc22305122e629dac3af23014ece2a785bca76300dc2fb93ad05b21f1439a81dea75f018c30d92fca75b126c1f253ab845e10649d4c5f703ba27ec1f253a78c1607ca0adc15b0e494e9630581f0a747019c04a47858eb61e129b6c03707ca077c24a936ca743184411481fca73f4ca49cec01702f54ca630d80630f164ca40fe534d853a42de31482129fdf3fbc26790b6896712cc9a6536380c24d8a36ac62d0da9029e13c8651014d4e6e26985a50e96203299dc05d26820a3499d539984d217aa7f6c6c515f909ae2ec8662814f029c135477d8efa3fb29cbc3b107894e562a784c0a72717e431f5391875e0f0a410c64d10414e3e01c811ca71b0524099538b8be60f929c4d38916da057c661538982ca05845a7538782ca0ff29c2c28903f94e0e123809a8e5b1cb40755381807e4dfe2fe83f0a6fb15442e0482d851220b299ac3b1037d42de26d90b69fdf3fbc2668ff2a5db0c3497650ab8c3e4cd2850cc6702da30ea84ed0a12156088c84e472d8eae1cb29b5d30507f942c62ab845c8efb133c26890b08a871df42a1535f8b36070299fc0a10e5146a625e91a8a64f01ac91d484b80d6212a70ece1b1c3a1582986c7310f254bee287852915d94bce02d82890c2207f2978c62724414bb687e92e9a6024c42938c5f90c7943ce02e861b051243cc87e52698c060fc292dd1ff26d547de2cd9194a397187491a482d81d620b40fe50f38f9e1e540fe50a1846e087c85040038eb6000a425c621244120fe30092fa907318b4368473d80b64ba2323c6470e7920de1ea937c906701449af482b80aa4c32410c3d525e5207e0319326903b0f3c976481b80c64cfa40ac6d921e520260e4925a900f1bd493848058b1e49a2401c57f23ed076e0e481da83bf07240ef43e1879a) (q (ReplayFast.packedGroup 6 0x56c13951bf9a921074733516daabe36fa769c6871ce53b2e1b88367034a0684082923106150f761ee8e418d0e3822713c6871d1d0f7671383dd1a6a3904087802504724dd491a860d0c5238b402a953f01124fec6cc4e7fa6ea398a1eecd351c4e39040878025034a068c92982390c1e015c04487432506379426583dd0346068492d8e7b103a05dc6e943dd9a6a0f746fe8e271c82043c11c80250c1e4a5c02b80890e864a0c6f2858d0e8a48542f783e507c615b42418435086e39fc70093ef1c2539fe33780d927fd39060d281a324a608e46b8802b0d0e36049ba8e411cfe35d43078057252a379273fc02b26ea390473f8d749c4f37f469a823906e20d7c14086871c4e35ac6c0802926ea35d430780571c8202243a192831bca39fc74ccd711b17180c6c54e7f80ae183c11c9297011216343a29555242a358c22f93e09c4f1a1c69a82391cfe389c02b94051bd139fe9ba8e089c93113c722c4b507d9390608386831b6938f6ab48dd29c4f08e42af85550a9a156c70e94050d0e01540288e8f1c5a4d346cc4e25821e35e2711c10f1ad136d6086810f1ac536be09086829b57028408584672675141611793ec87bb0dc40d1835f034a0f742828d410c06494c14086871aa619343728d571abe1c0c3324da98c4e48d26c5c44f0119141611c850906e2068c1af81a50dd61b9436f850524a60a046d58d8b1b06388ca02868700aa01447658e3d269a36a26d5c2391b0e3894a02868700aa01447678e412a9236aa6c5c1a50346494c1ea82391b5e4c646c58e27280a1a1c02a8e449b5f06940d19253047212f46da8d8b1c4e36bcaa993ec9b6b1c0c6da4daf834606840c4818f02ea36ba6dac60307aa068c0d286650cd217948df45058a9a156c7248e771cfe36d473d43dd8a120f7437586e50dbe3a6411c85049d3315342ad8d3f1aae357c6ad8db58c024c64346870329ce1302282c6df0dca1bac0158ed30a0a1ef43c592830d0e3a6498a8db522da015c6f28517011545b68b68e92a65f4cbc31486251c814cbe767862d1c7536d66da86270c563b3a98ac05503fa0ae40444e999da61a1c36f86e507ba14242a6855b0c1a183c3088e99097e36d48b6ce971c5a1a3441c4e999b6a3a62769c02b0dbe1b942f78745242a0f94343850b1da618343078611005617bc1f284951d320f5c98a4ed38d0e00ac2f78745242a0f9424a8ed30e864a0c6f2916d1d313b4e7678ed326323b2a8b6c6270c9a0f5c34387430f161d1490a85ef262a01548b681fc9bcb015c1fe4db59b6a39047678d87269a04246d54db5881648d46c0956b1bc5141611c802b0bde0f743dd83e50a0a12546f89571021e02246f280551c7a4cbc6da4de5aae2043c0448057000206240d181a503a6539411e8de51b760134ab74de583423792ab8cd65265e360aa72c1a1021e0004044818900ae55c46f2d4e502a20bec6f25571a42636eaab7c3d700414c56015931507c60f9421a849526ab4d5491a8ecaa6ab18047228ecf26aa3b6a722c6010d1a4c647698e452adb19349524e999d2e3a6498c8e92aad706240004087903a06040435569834606842798176aacf07a414052cd834606942f392ccaacb180cab1c44f07e15586112819301154cae0d181a5265505fe0d181a102fd4a4e2fe9292810b1e04042555f80a60604042555d8142042c060555b8b720f12aacc24f0c89555e6fc840f1c09555602b81a50342041414e8d6d0442186ca9f55538f0e1d1c00055518b7211daaa7ce83082a3a72aa6c61d25b1552e3df8088aa9306940d0829d0209551e1b6855b245e07bc34c4797a4921e5aaa2d541023154b60d281a12a591cc609b8730aa87550c14682891c75550e2af85550a9a156c6ca828b249955060d281a1020954ee0d181a52a7554fe0d281a1020a1a0c1418107278d54f69518088aa7707c40e885d5004154ae2ee952aaa73177c2f2867aaa6f0e7c1dc5535aa6a085c1168d3aaa6b385c1108d38aa6754cc11782231c2d54ce70f82171c6d54c608a8682aa5f177c2eb863caa5b045407d552b8bc619eaa94c1610365201e2c08395100d07be17c81eeaa4f02fc0d655258c06180425f55238df2194c2b0552183aa074c14f551f8ad65152a8ec17102e60082358c5890ad61d2a355c6ab0d6217aaa8dc589298e54663b285a4aa2f176c2e786bcaa2b15aca8492110b49544e2c395118ad65424a87d2110b4d54362ab85510a01542e3b985a4aa130e1c05b81acaa0f443c79d8411225154163278432a933024408f42a786ba0d64101949885470a9c1b282a2a9831644a605503838a11e2a80c6c529ad53fe3fb9191289153f63638cb0a8431e9c18d825b284153ee35186a71a1d53e633781f729ef0ebc15054f5872253ce38b83c4a9c3165c1d686cd29c153c6037820aa9df18ec8b8519b875a466aa76c719013d46761d4919ca9d718140f853fd8c024ff433354e98ae61c02a73c2fb0d711eb636382cd0f5a1c42a72c07324550f0e1c683c2a9c71bbca1f8710a9c305b40dcc715230e06e28cfc0d9233d50962bc9424a9bf213c420942d0a6e1c02a32c6c7166a5194339870ea9bb189433e54dba30a47f2409c57310255366213843ea9af120c28584e0a9ab14c4a69c5990b8153461d094978b1e525aa67c3a10e2153364239448a9971fec27054c9a30a) (ReplayFast.packedGroup 6 0x25e415e89128d3f0f5c48081a3034a1a7c71191c48d3f0dc41b381151b220a7c8c08e231bda0a2434f4783810e37f44808df5010e37f448088ff042a056c6b48435006237a413a842b0f061d44aae8e249ab700dc2fb8d5b08553896a988d909b5f0efc393415b810e056c6fe890111fe024c23c415b834606940ad85d50bae00820adc0871bfa240447f837103460d7c0d28daf0042178c712824d02b538960d281a31b5e00842f18667034a068c6d7802107ae4cac0438dfd120223fc1b8835f06ce0a0411f8e251c9e398c7148e41054239cca96828b1caa365a712c37106ce38941eb8e8b1c6e0dc41b382a11d7a54b41458da11cab119c49c4e4f87ae0dc41b38e4f054254b4aa18931081e389a727d32b1c830dc41b38e25aa620a7c9684daf86e20d7c0e885e502b52406301803f2ac523fe6d786451bfa021c1b8835f120207440e982812a6623d40bf88ff04ea54c40e98d6d06ce54846b1828911ed23fe2ef81d12472393c47f49019c4a0d7c1b88087120200f41408daf0c8a39546b48df504ea2e44aab93751c81395601e8de89c4b021c480803d1b5e08bc6f449019b5e06940d180211202088c7124e4f881e386a712d32b264237b2480c3d70c8a2404711d5571be936be3228e049ab727ec1f14d458d0e36026a0c03d2a752e4e6be82751c3d05fe0bf8d70971b37a41158df08c93157c2aa854d0ab635d413a8e1c8c2b36841448e368bf7385c1448d9285b7193498d42d9a65648e211ac37106ce18520bfc2751c31056e1408666810f0dc41b381a5034205fc6ad8d491d06389472a8ea5010e0a8471881050516046c6ce84671431021e0bf8d491ab63a0c02b8e231c4a35e40ad8ea106e2068c1af81a503a6021c11a8281204e09d416d82451c9e0b642fd802107aa399c20886488bf7015c6a280490822399a16cce4f1b7e3504042c08505b10b6e81382751d06021c31185550ab60b6c92e922f0a0e376c75684db17250b6e813827506be0db472785fb1d520c0c16d8b8c9a8b09d404494090e8a17dc9248e6705b2351211ac17f02b63a843118e5506e20d9c120820f1b5e0a92043c0570346069410a822d046a409c727925327aa49749178e671b7e376c7568411010d39560bf815b23963a82711c1a3034a353c92981ee9abf1efc1f04d5b82b6491c7024d57850219a26a9c08925464bf26a2c0491b7d35066df818d1c9d34fe02a935125f934ee08c89f882ff056c0bf8e049a73068c02382f7029934b611a8e5482ff0dc41af85f902fe0a0431e932b03c619125eccd6d1c7638b46d58d948c2b0a84aa041ef804a00ac6b8417f8c2a07bc711817f0bf20dc41b38bd929760a82616cdf5082237e25ecc17f0c2a07bc2fc8c2d2a8a55041af836717b228546968d318c4218f2696c35f06ce3a1caad847c9a57092c3224c2daa820464393c727056e0abc5014bd9aa86188c1078245077d284e9138664907f15ac416d17b297a202a393c9fd057e284a34fcbd5057e3112324c5f7281119062fc94530ccd18562fc844f0cce176496c41ef82fe354c69585f906e2068c1b381a517b2199433486490bc617942ec80210d3e190469d82a10c2a550469680a10216016c393882d042a087ca9a81ef1a7d1c9e23392471a8919060bf85f91a562f6433486650c9217640d281a30bca178c010869f1a821c9c32081a5034617e433285e50bc600842f08241009a357c41f814b0d711c9e21a8031041e550412082451a5a34e469f80a1021609d42fb8311018349dc060469f9a82354c1b88367185a1a7c69682a5051a34c234fc4350f223514309869f048a190234fc69f04823baa34fcd3f1aae17cc01883cd06be0db469c8303039209d416d831117d61dfc3c387270f861a7c1f34d319aae0d7c1b6820f0482091469c8d3f060609d416d8bce985b35046ab85f31aa60dc41af83670a9a0db42ad8d3b05420a2caa08d2d00b6497c0238d5b1a62131c1828c2d1a7d497e69d8d392a6a4ef4864d1a725f9356e125864097b335046a985f906e20d9c2a6855b219248c469d82a10516356c12581ef27aa355c69884c7093e2f6415d8b9c9ab734fc6af87031aae49c430f86dd1ab530b624f82dd18593bae1af836d1dd654ec0238304a463188c92f50c99aa649c469c860d0c46188469d95351a8a0a2c031842b234e07f20bfd1cb02fd3a1e7438415082239aa743ce6308363a1a6a7c029004a35aa1eec22d085505fe0bf8d8b02b635f46a78e6f004a043c91883dd1c3e10ac2fb87870e8e4324a04810900aa3684aa48e36a19310449ba8e8a87bb353c918860507ba48d430686270c52432471b80890e8654fc3c5882b1b4148c63268215044208b411a8e371c3e39540e986290c0a54ecaa3800d0bd505fe0ad837106be0a0491891cb1afa18141ee810f004a4dd47458057246a183499586250c52011c7628e371b8608843af80891bbe1d0c0bf928309963792918c15b2396353a1eec1a50346494c9ba83dd24f2353a1eec3dd082249e474543dda4f239ba0adc37103460d7c0d283dd1c82056c7b492530502362a7b4d3751ed2107420b8e7e9ed335142078d4082b735241af8371034a068c1ee91bf24a60a0472081a1083e08e420b8e251d3a35e47b490271d06072413a93ed28064bc43bf878702363674279874710ca279405080511bb6)))) (q (q (ReplayFast.packedGroup 6 0x5fc043806d009e00140ad820d0e4a1e4c3a387cd011207bc01280271aea359c6b28e250c1e4d8c6bd4725841a059c074817f07f61934043806d00de53743928e2d1bae4b8c74b4725810e03a4036806f041a38c46ed881f1d590fee043806f009e0a0c1fd8e8b1c5a1c949d043fb810e013c0ad83fb1afa38dc012861b278d0fee043804f02b60fea392c087009e056c3c98747011200946b443fb9af238c4012953d274105fe75084171d0504266be8d671ada361c20b881e81d3059c074817f1d1636641068d7506da04243a1878b25e638b42e58e2686db3a0c20e87551cc505fe0748167010e013c002815b041a05fc20b860f0e4a0fec0128089252e1d143a1921525061ca41b686871b490db60398d8f0cde0db2394c08700e6119c1b685cb1bc50db6307804f07fa132c40e836d0e521b4c756472983ee4cbc0029565246a39ca1b6c1f7265e1814002801506da156c2f783e307ca10d424a874f0e5208f40f982f90ea61a64ab68ece8ea7496c6f8474fa65e1b9c9aa4729a46a39621fdc60f082e08346b187cb0e8a1d0c90a928307f60ff422f84651af255940f793e11ae11c9604380050e4a07bc01295651af11c9603d808700f2183c20b804f02b608340d080890e864a0c1fe84cb02f119262f783e282ff021c027800502b608346be8da1004a34b404487430f1605fc6ef80731c6e072630d882a82ff36846be808702ce01ec0ac8079000a34b46d5874e81d3059c043804f02b608341b8836703424aa46a78b9301121d143a19249250619241e7817f05060a7c1528073040603a470f8d7d1b42377c0e4940904ea028439485c7161e05a41fe40e9879e056c043804f041a353c04487430ea64a0c954860f07fa20846c98d6b1b9e0284074816902da23ec392482182b6021c02785f1041a183ca028d63260e3a646bc46499d1619244048e1a82ff021c0bf807b04aa081c0ad804f041a353c0b38b9301121d0c941882125a21854a028d449043021c03d8255040e01cc0ad804f041a353c0b38b9301121d0c94187452492004c70f8d7d1b42377c21594091b56207473785f51d7a3b144108ec097274aa404380051726105c696cb8b1d412e4e745841d1d06398c6c58e269717105c20895651cdd18566c993411c41087e233929682ff01ec0ad820d1a764aa40ad807b0232087a0b3c15b010e01ec106837106ce01dc038829f02ce4aa412a817f023627e410fc2af13ed05fe03d808700ee059c12a836700e20dc414f804f000a083434f956502fe38dc70b8d6d043e38a20bfc087009e05fc75e8e211b0239cc10fc41d280905fe6a792a9010e013c0ad92fd0f261d1c0448d2d05262e2c0bf841d1725059e1b3808700e20dc403b829f00ea013c0ad807b043e095c0b3869f041a18546df8da50d0e36826dfc7cb0e861e2c69c8833279e3af269cce370d0e38ea30ac20d0eaa07bc6968615083a38a46e98d39106636dc3c987472abd185669681ef1afa377c71b86150142370a696cda1083a365a0b3c08700ee01c403a804f000a056c6968d9d00f6083475091bf083e376c6bc8e3129663a7401280a1051212dc0b38dbf0e86557a6e1c1670e8634e4aaf8dc29a5b0834027807711ff01d40388d9d1bb635e471887cb004a0284144929a8f9704246b4421f810e0d9c038837100ee0a7c0ad807b041a087caa18d3a8eaf487c3804755889e492a10fc367010e01c41b88077053e1a7a106c215278a083447f821f171a021c03b80eb842a4f14106821f171a021c47f806f00e60dc42aa83670ab608e47458ddf1b421d540758df1054a3af42838ec5051a4c623aace8b08ce1d3e75e85cb8c5248d210fc239045a387a106c21f1a6903ae32693c5042a0db42ad88ff0c5234b49fa8239045a3a2c6d08ddf1c3e0f3c02b810d0c0a2e340438d7d002a001401280a1254a07cc0f882f705f209b46e18699024a083414180eb0eaa1d5c3a787290f9655742e5925f086a492c7374d2d847234b25c6c043171937c61b88367041a52749174d41809238925c6c60504fa07c210fc21f1bda01a47208215010e35045c6421f9c82087c6f853c388aa4ae2850c29308ce428459b53518072026a6a0c27d1a813906720934d800a00e4043533b834606942f185e5004139067208215263601a43229532a637085404d531989b6319a720ce41042a18140f8827d042a0dc41af946f0139390698a8117010e01a410a86451c814c5610a809ca59b0a0c966530780ae00ac04492970e8a1d0c232845f242a4a0c9ed8de48f0b17d416f8784a59b1e2c0fe529b82ce1d0a94ac24b278507ee1108289030e0c3413992a303f539163038e44a4ef469c0ee525f88220fea929c1a3034a074c03b8020a44f17dc01b929b03b947162ff93c28b93086c044416783961d4c3c581fd03f603a42e481670e493bae2cb81b69d5300140824e6b9d4a4bf47184e55a31e0ee2727c41d083e39aa720ce05044637b2712c1a3260d23fe11082391c6d1e0e2cb94af230e49ba001c003028d1a7e31392d082b7021c6b4810b021e36440328d34810f021c6fe890111fe0dc41af836702b61a7c14081e503c6078432c81d1049a092499592cd0bd60f5c1df8e23129e25e46f8833711611a7e0438dfd120223fc0d18367034a1e0c0e88605007a08fc12681f500420f5c34f91811c46) (ReplayFast.packedGroup 6 0x188496844bd8f02399c735802b2a79118e70b8e290052552c9e541ef82aa008c106808702b607ba1b6c06f1c5a4bf48e58e8e83df013c00a8e8324a623fa0aac02300ee068c2318025004e0db40f78d4f1aca4c4c9ea8d7b1ade12f40aa82ff0c2512f603b836d08c600940138d6503de4c4c6bd8d4f27aa35bc25e86138dd2360a1b6c463005237a401184630056069413e836d01a90426014802b034a55940f78e1908aa0422231c057004608340d288211066118cab284552786044c06a810704da09f40448743250618549138d97268239ca231c8331042015c0118077041a1d4c231878101121d0c9418d9d26823a92231c81f03a602c40d181a5034201bc95a8021020e0f5402b820d01121d0c9418745242a3a9473390270c264f2c2fb929707fa109c23193da903f09045c6475380ae0dc41b381a10542207c080810701121d0c3c58752903f367440f8e309067472c03b482b8c3a19341b8836724fa480430e864d24f6021a410c0772396015c106815b01121d0c3c585f9104252ec1fb8bd92a86502a410c05702b602243a1878b010e01bc3a9ce0925fa37b23a7c3e313f6077211ac4350e9d087e309821e804701dc01180e98c4649c2011c75301d201dc10691cb000a021c0228e291c5a10440118e3b046a184c6ca821f821a087a3a9c0e900ee08343a98729239607dc0118005046a367440fc05503ee043404487430f971e2c7354729800a021c2fc87288ea7001404380450bf21cd4394c45524e2176433380c70e511cd673384111d051ca622a84788bf7063c92143fb8bee4eea0bfc145027e27420b5c005248d059e310927081d30014923807780f608341b8836701d201dc22c8e05082e10748df8e4f06da398c0b38005004601047b48db71ce63b2c1528d97021a05ac69f921b1c5105ae0c08e3c82cf0f5c10681a524a64f0c06a8e29022609b413e86111b2e38644158029234e202203bce0501d201ec0d2816707ae01dc011802b0052009c929836d02fe03543a983fa80ef059c07485fb00ee1ca40b5807707ae0fdc92980451cfd1ca607481670bf60f5c3949253008a3b4a394c0e902ce17ec03b820d0e521d4c3438ea48e5338a439a80551b2e043439480888ea7180c41b4729aa861f2a03bc36d041a0014027807700e24ae440f81072aca022471493fb1b2d17ee0b380e9041a0dc41b381a50ea61ca4002804f00e20a7c40f84550d3e4f0c06a810704da09f404492270bf61f2a40fc8211c611ca63a9816701d21ca40b5c16b1c62015440f416b86e20d9c34f816b053d207e308881e90433674086953d1065207e106837106ce1a7ca9f829e8e531d4c074820d0e6a550c39480510f96207608680888f971d0c3c593a11a711e060868d9c8ea7059c074807726ea01dc1b883670e6a0a9490d473581b21ca6343855f0aaa15342ad924d02d63a92392c0551bd905fe70c8db70c0a2e3413e81f505ee095a0b3c0e902ce05fc011802b00520db40d280d504fa116470c417f841a06943948725020e03449e180cf0ea609b413e87c502fe409a392c729041a1cd402b80890e8a48543928753886a1f2a392c20d00ae02243a29249242a02c40d280d504da09f44048725204e559470c4735841a069474184552786044c06a8d9904da09f40288e1b01121e0440447298c9a083400280410ea61ca421a80c90e6a48543e5c64906d91d4e0218041000a083413680c70e6a49244048de88e6b1cd40d181a10e8a1f24044808b021a37e430783fd09961a0c0bb8d8d0302363a39ac1a50342015c02a80511c5a366414e80fa8e53010c0208045016208340d080d3020e1ca43a2808900ae014c9738dd68e53083492487291b6e38642f881df0cce0b7c3008e768e5348543928dbb27163a4c30086668e4b083402b860f01124a5c3a192830e4a0ff20bfc7351011059e0748167020e157c2aa854d0ab60434343924d1d4a4f0c002868282cf03a40bf8e27016208340d280570c1e4a5c04487450e864854924928307fa1a1c39487251ce6059c22d88090e9f09b406a47258b1a17bc39283e28e5316340588045008639cc71085ef27961c9621393da87f709f4813436d88aa116c733417f804600ac014868702cf069473981671c4105ae089868282cf116c084c27d01a903a604380e900de042469c820d010e03a4037810902ce05fc1b6816b004a35120b5c087009e056c10680890e861e2c9d0828b010e013c106861102b602243a1878b03fe4a0c3a2837106ce01bc150806d01b2001403d81a11d1e378c1e7929707fa163426a816b02020484ab294011ce50db6043804f02b635f471b8ebd004a354a0bfc087000a2e4c0bf8d2d1d1505fe20b836c8213059c043800502fe04245c98b8b06da3a2a084c0e90c9a021c036806f02ce013c0ad820d07f604246ba8e2d1bae009404487430f164e84971828329ba3a5a084c20d02b6021c027816701d201bc036864d02fe0fec002872524120422392c60f01b208340128089252e1d143a1878b25061c946e8929d27411c9630783fd0b1a0f3c326866f041a207426a872527424c44141816b29ba5004ab28e7a8e4b19bc997923487f73a2c6be8e371bbe009430d881f01123b143a192cd29b905fe326808701d201b40378167041a05fc1fd87251d1638dc6ef881f29ba3b12392c16701d2)) (q (ReplayFast.packedGroup 6 0x33743638d8101ba348a90fc2c71a060ec48c050b780d242da8fcc6731ba2461e8c3919aa383163c6c651b5876646d2286c50d238146fe0af831ca37b01fc295819ea36f165c93751af800a082a788cf11043a3d3a8cfc39b065e0ee28b6c34b20a943de0b286cd063d43d6167812706013dd61b583089ed30dfc37f4ed38dae3852767c6c317310a46148870e9d8b164c6344ec1978a1b1c2c987109d7b0e54a464eada62e36ba752c72120a93a661be867e9d2f164ca2b4e93975e468c5e24e8f9b422152745d2130a053a1e0eb8e049cdf0e847374e83a336467c7754e7f8aee1c0473dd1e50e6939de8c891b69ce71be413283769ba3165c6e84e6f9076211c47f8da08133019404c429186aa0a4418d4e6b83460b3c8da4e678aee0e2c72481aa9c3b03e470e4e63a1a2403c18690f09cb31a84291941e9c9f037467b4e49a3ca46b2720c67f199938f68ca80a51b7d37a65ab8cd30b2a37a271dc6b7060d37a65ab8de9036d38de1a0833115ad38c61cf83411caa2082716c33f06822a3a714c01b01f9389e1ce839f16793896a8e81c29bdb0dac1ae83711bd93886584816d14ed387e1b5835d0605387607b80209c37070c8e4817a9c332b5c66c816116ad1a6616886989c2f247449085ea9c0b0b3c010483380d220ca700c7dd29b233da6fccb8d0611376e1508ddb054937c683b9027043a40e26f6d1d327320dda6f4ccd301ba2d5a6f1c39f07362d5a6ebc39d1bad377e037922e9bb701bc9904dd7873631026e9c2d106ed374606d81b69b9f19fc5e14dc384c603fa6dfc1c3232a01b407f4dbb80d2082a6dbc2610726008c8de82809b5f03742ca81b69b570b9c1bb4da5891612fa6d0c7b9077136760af81b09b3315dca844d97a3ea15dc8f295089b2b08b4a044321881e0c822fdc41b0bf534fe1108d3e83f701540fd4d9380aa55826c8c22f2809363e01b93aa9b1b0eaca5c436d8bea0db26c5c0f32931361e2c895289b07009caaf4d818b2e517a6bec38328a935ee1c9948a9af300dc9d44035806a4eb26bac12d02f535c629292fa80b7016c9c2448787a6121a6a7c3871a9d2e662cb8b9897170e9c5c5473587161cd26b7c037279535b6031940a9ad700d49c54d6980ce4b2a36ac4f50da9359e11192f29acb0ec48fb47dfa1ee1b6437086df21e9115e0d087de85df181422b412985de04a26b1c04b2749354e2b385a69a9f15d4a934d458aea0ee48e895269a7715ac69cc3830a521694908951e9a5b492c616c45905012f662cb883b231a46140db828d23352e661d68710972715bc09f838b03552e2e2c7943093f715c4a8448ff8b2e46348c281b5061e1c4233fc5750cfd23ee2c485a490670194151482b8ad61692001c0a1005a000a410c59102c206d240fc58b0b4e4994405866f231a171406c81b68f970e9c8fc47818b4a1d4e3b287108e9f0a8415280a528f91cd62bb81ac8e5313347ba47258172337a33fc0b90359134e269874a84b3078412c4457808609f40fa4353888e115c2b04321805617bc307832101161d143a1921525060f942858de48643183c01585ef0a46145c9b583e4863f0c841a9831e825304a49fb461580aa4e82309d21524924db22e3c0370bee0f922afc06724a9155627886d2897b180497b44638e060f762dc871886db0b7c0ef435f8c06392216cc005247108d69849238841b01b408241ef9bea38042068df8823717dc0f740238236008c035934d05b101de06586628047008c69a80771bf905568d78a1480ef4d34106807706e20d9c4808155046a021c0348065053e0d7c0328d9086bf01a47118ded17320a240488a14841b01dc70241ef806e1d3a03bc5f9297617e493c820d06e20d9c150807702360194aa181ef07ba0db40ad837106be27f44fc824d05010f760ad835f06ce09b43228091049e36ba0f7c077000a046c0d281ef04da0db406741ef80ee0014027811b02aa11640f7836d812219120f7c20d034a033c13e90271cce04243e5877e82ab045c9e1411b804634d2084c0370bee077203bc023010e01dc01c87291a9101de2fc932b0c79008e03b80e900ee472c011810902aa0db41ee81ef0516046a1eece2d082238a4ab28e3086db3a1cab2954e8237008c084815503de0dc41b382a100ee01ec106836d0e6a1164989808702b6013c1ee811b00da39ac3c9874708c600940138d6488c745b46ed43dd8342040450c8d9d08ce3a0a1b6c02302120554ab28c2c846b041c9e1815a83df3a3c2088e732aca3a920aac16700ed042603b85f91a6201dc01181ef021255940aa820d1cc608d4043815b009e02243a1878b06da15540aa854d0abe156c03b802303de559473182351aea04240ad820d010e013c044874524920f7470e87430f1617e44158e8f25fa48c47164235841a069422a93c3022603540838d9904fa014411a8e1a83df05540f78df8846b00a40448745242a06949138235279507be0f7802300ee08341eb9253264a184c25e8683020e1c946fa83d724a606940d1802103a2118c01580890e8a4854a9f85c707c610d406a826d244e37a2231c4631c5112f61eb802324a612f402a80511b2912f61b383d70046494c1b8829f0c264cec0f78077264a1884106867f0979118e0d28e1708c608d4913461383de01dc99283d70046494c106837106ce013c038829f097a) (q (ReplayFast.packedGroup 6 0xad6ac281632b1e0ac4ac88ec5056a30c2762c37b056a310419286c72a861ec48c28ec5299d0a461668290ab230ac46278c8d19720e0c166832b05221d9c33f866119dd563eac282b12b1e564cac88c30ab27561415a958ea89f164c0d5853b289d564663b837d2add563e1588c8d1a06475c2bb884522fa35f45725549870a53a2a35d54523ca51aa6d0c38b1b410cde19b91d11af9368642688552a923682ac6c1d103a6094aac2d5852b1a041c340847b2b1641e2ac6c66102c554b60a2952cab1719cc3388c68ab1300e406855858e325612ac3c1652ac1504e2bb941315fd56160b1958387620e3c1e242918d8e0a42ab5ccdd15ae528e2bb9412a7870e84ab5491f8f62246e8c294968d4b1b1ca51416385822fe41d382b117d20b341c1891f12362a9409e83290d8e4f0c426884f2a821da43cd87a30d4a069c170831d277a02cc05a816286330f3c18c5581868e3a92abfc47b1eb955f619c8b62a9470e9c19582cd0b2e2e646c087ad109e036412d87a329460a7aabdcb490206328aabccccd19a655de2ba94d8aaeb19fc0d3813d15ed55ce31085eaaae30cc4640530d8d1a545c368431980c64c346b641b1874a1e7c8c68319036207dc06c829ea7df4fbc3b5556f874247ae8f587b32ad70ce41dc554987165522a1bc48d09160b521d1c3a30ce6163ca1b55698542558e1ae83beaac30e9c36692c31715557e19e832b15ad284e3008a12aab718cc03d831b03ee0952aabc5ff03e555568eb8b48aaa7098473b884d0eea3a0aaa7d1d723e2525aaa5c771108e475aaa4c769232246cc16e91acaa8f4cec8eb5545870615c40a281aaaa870e6c1dc4e83875a3a0aaa0c2cd109a213c3cd87a30e720b9418e81850ddd54fe01d814caa7b4bcc8f294e8aa77173c35c51cf871615dc8e754518aee5144a575535a5760a02a99c12d05a954c63b481aaa74f012c9d3552d90320b92a94c00900220252a48c5772921010e02193b6a9730ecc1df53418d8e4d029f5c6710b261b148c2870c85630ac49f594b8a7b74f6c3d853eb85624fac1a2940eaa4f52bc5be5521874247f2a73c52303315396002814ea54b0a7c152952b2549537615282a100de4ad247fc3a711fe1d9aa6dc597075a06d2775c3ad1dd5488e1f5814b244552f633889b4a4a7494ca5e54cda5ce025a929ce3724a552f671b8cb8a31f0ee48c791b6a7d74faca5dc38d255d52e616382c1180952761d08593077245fca164b8582ca057c5c254998cde0364151548d8c021992a45c1d503a60a828c4d19b075a165c8c4547d954a2cb43c18bf8a8df47f45be54678c0a1992a2fc2050545515e3668714a5331be494c54558bb21992189d185062619bc8cd4313874a46348c28eeb062603643d3825b0549514e41c82a2a8630844039829e86270e9c2cb8b99062606d299dd33b1075507e244817a9ba71bdc6e9540f858a0b045ca4211854a084414f52518afe4942a05c007012d349600280fe9063148c692416382c6057441854098912116426354058d8e414aa00c7fb09b94ffe2488560a7f71ddc9f7c4fb0331269e4d389a900414fb61d68daea7d70ae415882c117b94dae9b58b3ca7c3214c3bd8820a7b746145cc53cf80da05d29e5c84d234901f61a1807d033d0a461d191850f3e0a443d353c3a3fa307a9ddc59d038d4eb68d891ac894f15c409f8523094d4e961d89194a03f04fc80f508d8ce64232270c6c90906142c0b684e09e3b45f44294e499c923662700c5590a961302113c2271df240cc114904c85630b1c78e8661056233bc2ba80b91c02487c9d293ab8e42201a700ce010ed947468e883b8a74b4e9457253a9a81e067a9c5c57127154e9609f8cfca743164ca2753998ae20df49c5c13f03554e160328069053d3b0616382c5176938b67168bb506862b92158c3931e3a0ac41a283bf068a0e4c1b1948d013d0ac678e86f505624dbc1d786611b6e02c41628baf17860e9c5e28ec1084e21342ba9466a6df0b1415c8b9ea60f46148d2c3a323490b9e1c982e7260d4db61fa93eb008a0a02158d1e70561490e1c981e9248548d6006801f029d0ac61c9923505614dae0818c68a6ab003c105521f817206a278ec2c7243e3c741d783b31c9f2d8c65c86c71c9e3602979c38b0cfd3c7616392f31e394c661c591b2a5e7487c1d894ed068a0ac698c82b118822cf43c18ab8a43f0b1c979921f26aa0e9c65c535599ee4d3699291fca5bf0eb42cb92df23354d063628cd8a6770e9ca6d532f881e3cba8c3c3ad230d4c9673b884ca62f4c5c5b15319963a2a3c3c18baea62f2b943c18cb89cff0e2c73f530784ee0dda97dc1c300da46526e1cdc305014bde41d918517154bce1c992e38e320f12966c03901294b2e0338174a5731b1c6c052a986d60a0294dc67921254a5e01c80969e3b0ae46274f119e223c7280fc38b23661dc4a664ef5800e03ea11dc591075a2e2c0b692de843308641188225203d086677b82191de9089e11d8227044a3c0a11dd03d04763bda0cac38b032a46ca93dc6c7213547e61d491f8a4bf019c0bd4e77871639da929c33515c949363d1831ea43f0b1c681921f068a0b145e6524380720a0290fd21f058e340c8f39242a30f098414f920501b219bc8c38eeaa4872f341588c76a46b0ec41df5231854a4dbc14f522780d24c8290fd21f1712) (ReplayFast.packedGroup 6 0x3bfa798d1191e4a3cc47a2559bab36131aadac5570a92130a3a9c7530b4d56ce2c494ceab630d8c1ac8302ab5f04ac0a755ad87424992055c0ab06ed56aea8d89eaab531494ad4538d891a4e32ad4c52913ad1ab616886acab4f10748864d45870e3512a96d52d13ad568e1be81aca233568c88c841122655696ad18f251e63103c79855a3882e107488145198a4e14644ee55a1aa3628b2acfc15909fd1e062c48780ab3b0df4a9b559ba4960c1a0d9c58b0e7e06ca0f3c1e700992c966a78b24ab330324010538d859e4e32acbc605062956560bc8132a56f043477f46ad8d5a4ada258cd6309820bfc25f40fb800e001407d44ab896212aaac9c7691a9d56468939147082e3ce2ac7c60307d9542e1678308a1a700ec1844b15962a0cfc1988b129dbf04340858ede960714a458150b58ee606d284fc58b2a1606d2581c50f0a362c0a6d5c03d01310bc61788daa9e2f2a041988a829e1342d4784821d04663c5a784cf090452427a85ad0b51e8a086c86955858a521494542557d9eba043c77f557b86d60d7418455798bb6124a702d1d31c0a0ddaabac06b023d55c61468289207d4356146828921a955be2ed85cf0d6d55ae294851b14e555861118d6caabf14a4aaf4b15962a0ccc5a6555f8a362b82aaac50f1545554e19889d2aa5b14745245527866a28a29cec00f273952160f090f4864f0c9ca425495855e2e7a5d1c6a717454fee28b816127f62082a48cd8d23e253a2a3dc6a32921515e2ba8d7c9c331d9c6be4b85970a3862a27c5f92415477e30486b89033477c40c8caea3bf1a8c8ef53f7868a0b5277ac0651dea025a0fac60503e938869fb93ce970b2e147104d25800e3492a1fc007000a03f2a07d52924bd025601e8094a7ef005c00880faa7d318f412953e1825a1a5416a4e838b26037c7414385870a52529b7d1a5259350fc37843a384ba0e8a952c16d2ac10f0e1a283c2a50f0c9c1d594849c4b167471241b182be06c293dc645212146fe1d795529d8346fc0b1c1631d8146fe8df816329124dba352c3830d4947ae10e8f3a9d8b0e9c7624dd1875637423bcc7792901477e3508ca6a37f503c0b1c21502c546de1bf87008beb17d40ee4385870a0a42346d2590d1a54ea8d8c62b250d3a4e8db87770f463a4a8c7c25d07021cba749c6c7059a0ca48df4e838cf25202731c3ad27c2525a727d2c92415390611e828083ef078c0fb4de9872e0dda6e7c38323d5349e140864d1a3318143314ba3870654b4aa2498386520c7240cc6a71a4d10fe40c8d7c856b0e2ca9e41f7819a0a020f2c69709220b520b1c1e503ee0ac45d1838302c619846e78767230a3a4a0fbc1e5179a0ac45d1838303ee55bc5da41f782c64dac15a41e582c60ac40fb81e5087e34647278983169232041be8e412a85260e1d0837b07721ec43d98769230a463433f89831b5e549c6f449838cc22dda21fc1f703ca0ac44c183ad1a3210fc6578c8d19020e2c1dc8e41a2fe52ba21fc2b11a32260c1d68e4106f60ee43d887b3231a46143b48b990d8e10fa720cd0328a232e268ccd192ae2323268cc339065632e24c1cb4916c655f45c4838307420ee48d89554887f2d5c21f810b1dd51a461d6918e8cbf0e848ef46598172346a21fc73519b907960b181f703ca0e5c38f810705bf11f483f41e582c60ad413082df076606840fb87210cb21bd4330865706ee4fa4158843f04c20a040f181d1076606840838e1d289e11ec68c812d1ede07940878e6304923d0a32cc163056a09841d993f70562058c15a81f70e42098416f828103c6074495283b30342387468c81e528ae48120f2c1e503a2041c11f8e4108f63dbc0878f4285bf0ad41d9816304c219640fb82b10e42198432b865d05de4fa40d083b30dea0ddc08392bb08f61a440228041204e3f4488b870b22ba127c2c082de8cb307dc15a83b302c609849fb82b1254a06841d9871d13060984741944f0cbe033432c8e1d1a3239042f592050c4a49eaa2bd1bb03ee1c7493d944f858e32e2a09d1570dce45729f4d22527d20a7a16fc2df194d4fde912829f0c9a4fa6102867aa54b255c4c289c712de46ce1c183a11cee0c949f44983858e260a741c3b30342041c95d847b00123acca3d4e41840a19642f54d198dee0b4c1bb443f8bce007c16a41f7856a058c21f838f286a0ebc15887192af609841c1866103ee21243b386a51c8121268c691851d0507de1c18b5716ee0e9c166832b0d8e19fc3b391850f3e1c3c18d866f03ee481221fc2b502c60e3c0d083af04c20ac48d986f506ee0b2c330884919022b2464f83350aea02e4ac38cab0b3a34643b387d7243e04fc653858109121584212843e9a3346148d18ca29093058c15a91b3071e06841d782610dea0ddc33082cb0706557c68c867f2aea390457b86c701620e9c09e8d7d050214dc0ec871110920b8268cc163236619843b687dd0ece461495291a31a3202e41d38d190aea1b1c21f853f0e214a963b687dd199a02e4abc46918d224fdc95280092575473e2c785931a3d46ce15891b3195e473c8c28ca3234632028d9d413236655ac1d395850706164c33891a30216460ca2b944ea3670e0c57f813d2366348aac2c3830e6a069ca2bc13d1619504e3b391852826164ca16956aa827504c691536b8e32522215ac2b505724daa762c58f28ad))))) (q (q (q (ReplayFast.packedGroup 6 0x85437b86f50c120bbc17f86d51c861d1490a86b7092a1ff236ac321031a061c6e08db10daa1b846e442ef8dee1bd48ef40019b1239e40008193031a061c7368db91baa12e492040019b1239e420b860f00ae08540008da91bc900063e78749011600040138d731b720bfc1774da989960a146c292069b130a1411e87889b0b1bdc9ac47898dce3a6a214c6f70d390a161428dee8783103c6b5428588120a1475983c11ab21b642148d5c8d3b18ac3c444298dee1a1c8dd8d548783584c1e042858782584c75982850852105c3c9874700aa009437c86f51b121b6434e8d849b133acc1428429082e01543c98747004a1f3495584cb0da61be437a8d890d3b09f4a334429850a1e4c3a3878d242a3acc1e082150dee1bd42148e751b52582c30583d503a21a7273ac7551b53584c2f680550ffe00ac20e83e51c861a1c2918eb71b523a223ffce790dca39b23fec5ef083a4c72214ceb307820744b09842907aa012c30595650d3b1be42ae83750aa6152c7428eab23624a3a214ceb308523a143438da91d4d10a61e09613050a1e3490a8eb30bda10a420e931d092a14d42dc8e148853399473c86d90aaa39f2142c0551d660854142841d082e359c97e84290eaa399493e8e7488533a9c74294031b3d0a161e086f70dea582c75996070bda085402a92fd0c2a0a0c34e86d90ffa00ac1e6861505720a1410a805525fa18440ff81cb2bce1d143a392150c9210a498e47fd8dee39f48dd8e748d3b1a0476644298d3a1ff421487ff2795584e37b86f52c15581e02a821525fa1d5475396071d65583671e957cac170be48ef5607a53a185293ec6f906e60da4313940324f93ace1e0824b1c0d36f63aa8ea287830f04204825687833a6c204836106d236f441183c1107b20f4567833115b536f60e885ff2ae636f4411804b2aca3acab02c6c525d34ba495556018dee1b42ab9c6f90dee0f5cab94e4d8c161bdc37a8e4cabff188412b53e78dea1b64b038e5d096a55ba74dc8231cc10f7637a83dd2c0d3a5636e86e31d863ad4726c4b50d6d390e20e93e69c57105c20e8e649be71b1461f4dd9862e136cb064dbd90463a6c74084111ac125b6362896c90470d841b486f5077e1c6a204c215047e0924721960b2c0237cca0c84090aa6156427f86d2881310246de93e5081236f425b92ef2c0a1b4c26595ff0dce38fc6e388231bcd36f6b028dbd081e37547158e4b0dee1bd437386d10da639e42e784cb0d6e208c25c8db89b7b581437b86f51c9a38bc6ec86d30996208c6de86e70da23a542e784b90d6d58361458c3eac073abc3708e509be7582c1248df30dc2384276ece610dc23b72b00d60d080a0924b06840b2c165804b0682490816580cb05560d8492390cb05960d2c23584c6fd560dac1a585427a9610ac2b37dc2078dfaac1b00f4b06927f02f25844b0a96179d0a103c73456158aa60da408a9194ac23240475786e12bfd5806b008e52ac1b5834b0896138826380ab08ce4d0dd63a22b06cdfb0dee103c36786250a665834b07c6871d4d583601e927f08ea492c6fb560b849a381a37ec69b0df9582637c92acac0f1b8436f8e529c87093411f82491c86381a76ac6f90dee07441ea860b0bd5390e7218e5b8df23b5434392ad1cb53b561eb86f90aba1bdc1ba85530a96074430291b10bd6189c76a52078dc239f276ac6870dc23b42721c6f91daa1a0414196072c12481c72156098dce582474a86eb1d123a6c2318e84ac1355843c987cd2556132c37386eb0dc2496c75d8eaf1dba118c76b56078df21bd43b78e511cc21c640e28662ac0b183c3088e2e9c871b8472156038dd61b7c72f56018dc23aea76ac6871cb61b9c76686eb1d6e3a9c2318ed4abff240472855fd9d1a39c42088d508bdb17bc2f68e78abf7186c10b805b234e0422aeac3912ba957e62d984eaabef18743148254a16315fc85884c6abeb04fc9f7938aab9f0e842b495ceabe719cc93255f187121d5aaf7c3312a8557b62cd83b10385010e17c8042abd7019c9a355e9abd257ac79b478f80b655743a8878eabd7442c20d9138abd357a47a48411223d57a620684151e594d6e0328096804b0094110935a8b9300a42e455e780aa088404452ab8c364aaa819d0212066086c77c55e58af212faaf1c671160157862ab8549097d577e2cc9486abbb153c2dd47538b121d4aaedc57f097d083e034820ea9cb0044a7255d98a5216a2712c3b11c49575e0af83a5213d575638b870aa32715e42969192aba715dc2d0920f2359549673b880ca6af549433186f926ad57461669586ab9f0dfc47d8781101a205c8c887b91ed21b741dc55cd8c42100aae5c5850a1e1692ae4c3830355138e36284e289c31644270521f8aea487a190c05706413b2ea018ecaa39f16248e74e9787563a5a1b6c03306d9547e1c1951ea91700a481340a380c6028a40fc3ad103d4e7e036939e8e9f522c3a747ad874e1eb23abc5690ead571e1d38c34a3cb0df48f24bd98756233a1cec39d17b157162c49263a4c61692aaac5292aa9570e1c381acab830e641bb55bf801e001406a55bd9a9e2fb28f2d1d103590c1625a83049027479440955bb873e2082a96c00f000a033a85ad0b50b4d3d5631785ea9dc320342d34edf9dbe3b840878f548a331464a9652b7a56e3dfaadcc2330436433aadbd0770472) (ReplayFast.packedGroup 6 0x26642dc8d2e9a7b54942d44d3787b20f5422e8d33816239fa697c3d520c934668c8876907aa46b498c869b026a12742628990971b193432882a48fff173c2ec86668f7f01a49a3405380a61efa3e3c78b25064e1c0ff47bf8052061c118808a8daf0e242b487008d3b1a747ef84d120e11a7626784cd1fd1126633b8fad09323ee233bc49d09364182335c4c12942130a305c6e720dd10a692580cb1ac50f8683a90770826419a182c5790b790bfe04f83bf07221c62177c22f04564132149c64d2582198a01ac57d2ba9000614982ef1d3e00d476a8001274e0c1472882f91d561b9436d82fe860b1b8c37582ff9d5e187c75142ef8eaa00d20e2c1c50b7d0a4e0008035274e0d841b782ef006a00043aa82930c8a3a8a149c293000200d43aa8eaf274e0be436c8eaa852700d476a86250c3e1d54b078ea284030e2c8ea948e806b10a401a82931cca00041828d472b2e09b45c68d770062182c746820105fe10d432487c10ea255746cd81151b550c160008b8d1aee00c43058e8d04021be408786871d220bfc94f84351c5e19243df95e68527080400086f90dee07441eb83e1052639c45c686051afe0c142f580311c7218343138ebf051618241548d508c1308840878055278d0a4e37c92ad05250dd61118dee85270f5c37c855d06ea154c2a581d10d0e18148d88e5b1da2584c1494429806a3a141f08ea3085200d474283e11d460f5c37c855d06ea154c2a581d10c1246c4b09960288533aac36c86e51d5e10a474f45ed807a1dbc0f843c18df20dcc1b4867b0d0218a414f42ff8df21bd468c40359bfe0bfc284866b0f8e0bfc28487ff05fe14242ac854b097e00d4100800107822eec24c849b0dae371a1e0cd2f0f8d00d630580351ce20bfc28482010a961bd42ac866b097e3b0ca7d86e909321b6c64a8e571d8e0bdc34e4035806a0bfc28486f70dca1b7c3358d591dae08a441c8e3e806b0bfc284866b0c16381c17f803d040200041b983690c1e17b433b8e79006a4d8c6f383c1044638fa697c6771a5e0bfa01ac2010f92485401a8dc70dae34be3758e5c8cef1b9417f43c180d24e8c08a82111b750bfe1e086770f8e0bfc3738e529047132c2af42ff8f8e19dc1e0882307820bfa411c6e71cc11f1e3058e068d97015c013818d011519de33b83dd881238521e0c6cb2c260f042048ed887830f741e08e108f131bdc41c43c18dee1b4436584090c5a391c36596130402182c20486d70d3a1b4c26592ab0f9248541e0469d9ce237146b587bd25065804316869d1c711b5e00082f706911b2e1ee820100021bdc7368ebb2c263ae43658dc1140a1b52365c6f7107238d46b587bd25061a7695584cb0da519de75c866b8c1219aa1eec69d0cee0f7436c84090d950f761ee869c8cef182c76486c30cee584c76e43c19db23a041e08dca8dab011c9e946cbac263ae234ec60b1d6a102476443dd8d860f7476e46779d921b6476c466b80021bdc37a93f31c021ada30bc6f90dea198a100c2010c17000432244098b720c6637a87188403080470342859c56351c2078d42840308041428dfb082e34da142c201050a3a1430b8201050a1024b0b806700d201940008ea30bfe0c62204c0010402185c142860b00ca01a40338e8506330da41b9829f0d02583c6ee836906e60a7c719855306d2071c6cf86811d4e0a242a9855908ce2cdc559816118ce3a8c99c8506850b08046fd8285081e24046fb42858402185c032806900ce000400a82850c8a3782142cdef1bf60da41b9829f0df21bdc2a9855903a20a146d185ff0bd6187c30e85071b5a37646d342859bf60da41b9829f06d2154c0e386f90dee15640e88e070bfe17ac30f861d0a0e428470541cb83960c62100c201050a0004154c03d00d6026a100c20107c20aa473883e11b790aa6100841f05523b5420486e10db24f9cb0987551d5510262a983d703a2152c37c855d06ea182c8d887551d5d0aa637b8e6d05521a7473e42a98dc21b6472596131cf10a4e36c8ecc850b08046a187551a9508061eb86f906e6157437b83750aa60da42a581d1079a10242f7841d0c0a0c148d885eb0c1a189c142804f00ea01c403584011a660aa46978d3d1aba355418b8293039630fc61d82010cee1b2c9a74285881210740e88605060a106430b8d3d0dee1be41eb85eb0c4e154c2a5855d06ea46c46ae8d4d0002101469983171aaa34f41b983690542088c14246178002506a204ce0707c307442ff9572850b0a2c5cb400180020a1411e824103a20c143048e070f123832000c0011bf50c1637c86f707ae3d52000c00108120a1411e88231ac10bbe9f284b7060900061fb82850482102400082ef1b7a57f217fc36106d216e41df86d685df0a1412080010dee0bbc30686170da23b1a177c285048208f40008e5700ae085417786090c163b0c73886dd0dd200ac7638eb51b0a132c27a8de50f8e3782177c285048208f40008e5700ae1bdc1778e7105fe3b0c36e88391d8d0bfe0158285048208f472b82150df21bdc37a91df0d6e078417f84951b8a06340458745242a0f8421a866a85df0a14120823d1cae1bdc37a8ed50c5a3a547634001850a000476a862d05de1b9c37586e11d76393476b42ef850a000476a862d047a4f9c72f4001850a08f474d8d89050a08f400082ef10463b62177c057050a)) (q (ReplayFast.packedGroup 6 0x4c8436886c70c7e18ec86e8217217537264b783af1b4e177400f800d0bce1b4436392b11f75190e1c68dc9120a0d149578dc9120a371c6e489050c860e341a283bf06c6251475e82af1241372610a85dd0baa18fc31d85e30bba52f433d908a9b8f0d1404f491f8742247a6d3c8c11b4e04f44ab4da7826a369c3218dc587aa0f6c3598dc18b02131a6dec4111e05247e1bd891f278536e6166832b254936c6363833303f243026d6c6c523da2e626d5c581098136a61bf919e9ab30f5c8398d59081e42426d3c9bb027e23026d1c3ab2b89367ea4087e10ecd086610c90329b37218443e926d10d136268c291e8938b01744e286c520f9361612681f29aff20ec4c6d1852a410f2e22985e30bba35fc37a898d0cf619c46c290951c120f2a6c2c453131a19c42f185dd0cf641e26bfc4531aef01744cf4d738d3a3f8a6b0c59909fd34661d28e92936b0ec49fc49a78dea1c6a42bc4550ccd1f0633d82a2859309d4164842a8f2f0ebc9464677802a38a2229c4530f2e104c33b85dd0baa0f5431e905c8f2f0f5433b83d720ad19de229840d08320f5c6ac906a8c8701744e34453934e0f542298d590f81185e14e80fe88a719dc0118453022e115430b445388a6215c2f185dd1ab219ec8b0445390ae269c32182150cee0f543378453022a4204126824705461e5c7c78f571f163e34215806321911e5e337846721aa24e2229c3d90f2e114c1ed80231a3215844da847c9a33178c2ea86f506c20dcc00082810cc926d67af801b002a166c07e89a71f02042c233887c90af269c20783d520b51e5e42b80230c2f175430b879690af269c321867707aa215c82d9029081e09348404857934e0f5442b86770bc6175433381150c8609b44d383d52102416c7c082472bf640ea3cbc47f079651da164c7970591269e1eb90688c870f5c83485dd0baa190c1ea8999a102215e207905a8f83443420791468cef0f541eb86771ab21d4688c8415083e106c8824731881a104c793467787aa0f5c2ee85d50cee569431e8f448cef17542ee83d70e62103433b47318baa17741ea8f2507ae3c84209863d1e4d1b8620c8f328cef106431e8f328c17416c83484111e0115362c583a521690f9e38c907e85bb0ecc8ca405d87ae0f542a6805d1a320f9c16e899503dd0f9e1eb8dfb081e356470342dd85ba0f641ed83cb07ce13b62d785b50ac10f9e1eb8d5907c10f2e1ec83db0b6216dc2b042dd9a320f5c839840d132a422202ec54d07ae0f546ac82dd20ae41742098d3d07ce0b741ea83d720ae15346ac905d082e3bec82c83cb002a003442b84ed0cee04547bd805d0142026c460860b0dc23eb401687308dc3003400a854d07aa0b741eb90571ab2417420b8efb0826416c276809b12ae0f9c05892350972269a305c7930f0e359c2829035047e408a276c2dd07aa0b5c24f8fad027a230224fc01f001a05321f3c2dd07aa0f5c82b854d1ab2417420b8efb20b200540068f59022e025a16ec54d1ab200542768411081a103c83b8f030c1641341f380b1022e1cd499e87690ee23ed440688470b5246b416e867687cf1534276840f1ab210447818015001a025c37d85e30baa0f9c136866487cf1534276840f1ab210447819077022a3e0c37d8f610dc200c4206955d0ea21f041f3880d104e16a44da84670d110f9e8c8849f235a17cc1f346e18bc6175421a86628c17005400680970136045c08a824904863d847c1902b207a09d4afd44ed8a9a35641eb8015001a419c835841d0bde3bf42769047012e026c08b8115042a09241218f5b1efa409481b8d67234e4ef2276c54d07ae3564835841920d237ec1ea8e230df617541ec85e70c161adc25586e120e213b44cc460b87ae3564305906a9abb04fc7d94d598bba175431e4d51883a4cba4d3c5e30bba175400f8015001a179c00d8d51134e523c422917d2632353c09a8e171aab0e4c0f08f75239935461ea83db0afe131c09a893192624c62409c8131a9d1cbe0e681cf0e5d1ebe2bb87af291d35364148688932b34dc6fe8dff132a41fa6a3c3b3038534be05c94289a33346469783d50b6216dc6fb8df5238d34661ea9058933317742f386ce932b16d42d791c693171dac3f784a2910f0e341e2487587420ee233bc8870562255a2a6c677133215342bb88751a3220346a185a690eb549433b85a91331127e3b491912632127c8d646778a9a21d44c886a10a9a21d44c886fb0baa179c1ea91ad108a45f498c86b70cee421243ac3d507b615e443a84c111b71a6c09a8e6690eb0f541ed95e48a9b0e2c284854d1316236ca9e887492631dc4423948e91b7265446d899109961bec2ee85d50bce1adc36786a10d8a425a46dcd47132a15e44588d4d109a398c8e088db284e24c26a6c3d507b61da48c89319235a04d434d84c69a8f26542658532932b14246a68577132a35446a34d4d9aaa26546a88d4c9aab16344c64d518a5a22c480f89909a6f16e47098d548a9b153469b8d5111b606846aa8d4c9aa316544c64d379a6e15ec6a6c9991a87161c4c6454d8aee35346a1854d1aaa26642d295d31aa220342bf87691322127c98c4d558b7216b42d98e15238d15362a68d51133216e47094d518aee0f541ed85a52ba6203434d8769263204d424f84c71321350e6a18d4d8aee34dc2bd8d47933254942d24d439a7a) (q (ReplayFast.packedGroup 6 0x1a1c3128e0a8783385408d87890812384436f8e0286c3090c04d411b8df21bd408d83610781152e46488cd0556232a1e0c6030cc90d86000837306c230b208dc88d1c0e0004813822f2c1e39a400090270df21bd41e08d4b083a046c13686691c9e523421a82831d5635bc3de878b0c2a152a08dc41d0002409c01b86f90dea046c40484350efe0a4c331878b0506180430a8eab0a971b6444f43c1878200041b9855d06c2152c37a845d1aad0f0645283c10072044404b48a580ca0f0244fceaf0f1238ca446ce15111a10246ff488d9c2a1bd42a5855306c20dcc37c800111192266338867318cd2246339867118a922362fc87190cca198c14084550b79220608b929690fb00ec93f4879a9f651d464d4875891214b425f4869827e06a2430c36b06ba0c0241fc00d018a566240fcfdd1df206047d546cf8d9e2a0c19c8a7e8d9f0cf41a08ba08cef0034302956c8bcf00ac6af80888bbb002497245d58baa3c0c110903c8bab08e41118ef6893f136c834446786fa57ba229c7ef0fb50f6e05c957e87b341e4233906680bb14a41a0856b00b90f5607a83b324490f2e1d994228427167416e400d801a127c4ca83ca801b167c109800d0e423562109c00d12f2350c4588529042615ac1be8d3b0b4a253c40687690b564e2c09a8dc51321084e0068979133e0dfc3ab405d91f6205c3dc801f86fa21d2006c8990426127c00689570b4e202c8c283d5003e01744798d8d103e252200fc8990426127c00689570b4e202c3f0918507aa54ac330801f11be363446785c501b2529c471401f9132084c24f800d12ae169c405801f1132084c24f881f07a9007e8c28e2317b10036109849f0b120ec41ea838f077e0f6437a856b0b4e202c40691850ed236340068345003e249a006c00d0426127c2c4856b0b4e202c8c28d8d2a5617742ea863f0d9e24e447c86710c76422a1ecc21307aa0f5e38c9582801b084c24f800d07ae21e42b383d52a5616242d3880b230a1f846c688690b8a0364a53887c87af00341eb8213093e15ac0d0805d111a1bd42c191c70b1216742d3887d11024fac40543d78426003443e849f107e218207ec34f0359006e2b5890a801b003400d8213093e22dc294856b2a36258a00dc213093e15ac109849f0b12169c6c4880a801b003407e8213093e255c2b583d70a52006c2d243d7912247e444f40fd81fa1b1c45240fd8426127c00686c303420f5c1ed852912da114c2ce84fd0dea471c1ec856301fa16a44059185002b16246c6400d87aa54ac2ee8015118e179c0d0932107aa0984a9585c5075e0e3c109849f08a6003437a83768bcf54ac1ea86770b89007e1d783d5071e0efc130801f0bce4fdc48ac02306ed242e1d595f2801b007c00685e705aa473433092ba918f0ebc90240fd925624fc28d951a8037202c8c6918507aa54ac00a801b01fa17146cd88c711c6374449c48c7a7da3a5c4674899842615ac24f45a38b12169a229c56b118e14a4a8d805d12e50f562d18213093e37742b58453101620348c2876907aa2264a8f890b1b8a04d448a81ab069e47f21eac213093e15ac2d18ddd08a620343b4858107aa0f6c1c381ab026a131c6e2858912de1c0c6ac44538426127c2d385a90a12114a489c80d2bb122f633888048b47084c45e85a31352264245ec213135222c22d1c213093e15ac2c488bd0b4620343b489a9122627161c3938a90430eb441047379e22086c11990de84574274115822f042e42fa380c0b71ecd1b3ea9585dd01ea4cd49fa82a288cf119c7bf45e38a5216922a2c3ab0cf2037c9d042858e6e1c02109c5e30baa084c38b86650a8a0f2c10985af0b6a1c5c01191c7002a003404b85dd0baa0f5c1ea863d050a35da2a2c3cb042616bc2da87170bc6175403b8e0c842717741eb801f002a179c1ed86cf0a8a2714ac186d102ea141c10949c58d9e15f46ee46cf938a16642ee85e70d9e25b484d49c58b82271437a83cb0b5a008c8e349c5879634dc2ee85e70b82166436789c4842717742f386cf2912084a711c6730ce224e2109c96d002a1774109801b020a54ac1eb9179228a40747d190a121c9385e1168217045e3c62400c8010a19383600a8087238e0d841b9800105012f668cd8bd90e2538062b595c489a7134c2344927924e227a6fbc5891a7537d61d392649bc33cb46f08f369bcf08bc81342dd81ea0b726f2d1e3233537862078f4e9bbb178c2ea866492db1b1c4b64dd9826a02c40d44dc18f2e4dc48f343d987b20f541ed84b309563702142c2852bf93756a878d4e88a70f2c24f84531a85372e1bf94e89b934164833840f20ed231e02e88c69b4f05847f04d5987aa3564832494980ba252269cc4171e45271e9c5813f275126ee1fc8468935314d422947b78f6e0ee24c2d593101925be4588d39129d22f6294851b1179249ea8f892692af161c2c588e2928b15fc2634921827a0662482c1ab0ed223063d988748c870f7c82c449f893e261402e89c706fa369c32187b30ed206ac2ba89a90cc20afc4904643abde25ba24cc4991f65127e4608323120a251432189570706369c24f89bb12de0b3417293070f3126ee1ea83db0d361a8c35389c71b8226ea460c5dd0bc624144a2864312ae369c00f800d0cfa19cc460814d067a3f02482c5d5001a190c6e481f3120a177400a85e712de) (ReplayFast.packedGroup 6 0x7540e88391050206e2461c1a10dea371244bc10700160064067879b8cc203423c4c37d0aea06aa181c67325bd0bd64a682f312a6252c23394c90f610bce005801d12da0bd4296814f05e61e2429689590bae17a435b8fb885e70c0c4b682f50a5a25942eb85e90d6e0074005814f03ae07441798308860725b417a852d12ca0c8c46183a1112d0bd617a879b122e0c0c48e48a386820cc44514303876e0c0c1ac8d8e92cb175c005801d0bd207440a78e3a923b1e6c4b685d7001600742f4891c922f1e6c4b685d7001600742f48917123b1ae40a6919312b2366a48bc79b05ea36c23cdc97111860d044b683a105ea16641be85df0026550c47287b5137a13ec24492391336521c27e852b02b21b0c3cd819d082e43aa44bc8e513790bd64b682f506460edc4b0895107422394363896485eb25b417a83a106460df41dc891d0f661a6c3b49191263204d48c9944906fa0ee43d891851356164ca6742f587420bd2431c69b10c50bd6191837d136e0ee2179c39305e60bd48c982bf112e407c48b4deb83aa075c7048e0b06ed36c61c9830290b30b1c42c4d9b8f12399a6c7c1d303aa09bca9c82a08607075c0e8830311b60c024d7c59b038525b61d089af003e1ec48c2896c935f0cc44b889690d8a366a4b6d49712d2468c4d748e9a92e23a24b0c6c71145254638d942492831ec48c6918511a524ee90795ca860b0c142bc942a924b09d46c749238ad23da248ed3ad077123d6294951a91cb0df44b648b99172074c1da837d07721ec43d9918d230a1da4469888f27322392469ceeb2932466a468c897121a1e0c46548b9873e0e6c46948a18b3214b42dd48938ad21692431c135232520d60e981d5076637ba3d0c0b7034d147628e89488f131e843c488b88f4304fc09e89508f370ee441a86f08a97152c16382bf10c5152e43782c1121d09be1378907057e24b2137c2af056e243a0dcc5e91bd6177c368879b04de0ebc1d8839903a6004c00e87a1068a05d42a58597114223dc44986c702be3fec144828b037122860e981d10d8e228444e815f1fe6085c7fd48a183a60aac0fc889702be3fea3d0cdeb0bd2177c368879b075e074c3d088a1055e36c447a48a183a6074447b86c70666430410b90ac8f4309bc7018deb06b2075c0e88dfb06051e6e1378deb121a1e6c47e952f1c051e6e1d782ab125109be1378deb075e0ec41cc879b1196234446988cd04ba0b341c0888f06521e9c3cc891c8f3709bc6f583af1142241c1d78929124a0b341cc889d02be0ca43cd87a128d11e6e1d7892906520b341c0879b123b04f417248a19bd6247445091a112c1228600e8013076205d42f485df0da20e6449188a10d8e057c7f44923859a463c7498896923b37ac1cc85970eea06dc1d785e50bbe074c3429570921319e407394e0864f057c7f5426f8d3637ac1d7839906b2177c2eb81d303a2248c01a826f12122434483891d0b121a9c193891711ea160438583bb27d109be49185e91bd6177c368869b006a0ebc1cc8359128209bc38585630b02162449d894b12a21b1c28d878092770e04353893b1c0a2592137c3af0d3600d44a083bb04de0abc494426f8b12074413782af124909be363838106561eb413790ac92830abc4a049239bd60ebc4918e070762383470e8597264a50b270ec6a31295112625484489c1b1a8c4684e07855e251a702c25d0f5937ae08d8dea9c070d14ac64dfb8bbe46aa6f5cdeb03aa075c1c889149b0b54bcac6495992b21a8c6c24def81ea0a7a6f6c2150bbe175c0e981d10c7e4a026f5c5e50bae19926eec1d503ae0e3c48a4dc587620e448e94789828a2282305c7890c15367e3668982936f0e843d8918523fa26da6cdc58f264a533a6c6cee51f9210447e3477d9fde1df48574d898ada109c9ec433787060cda491c9090d46248a4acc9590d4e26f26c2c6a112a1260e16689829aef18849ae48df854a237c14f42119aae08426afc2b1149935663988f209aaf003c00280d09a970ec4a7a4d439caa06d269bc23f244d30b62ba80b923c92f662cd89389743367c33f4a7f8b1a0fe423849a982c2144484f499f876603d40df4773a7da1dcc8bd4995892205c4280499187420d04a4b917f003d25e692f800924fd19de130829f0cee0a02482c37d1209115e2cd845692e70f7c21d45c9800237ac2e4822f1c0d25be1be834112db47449c541ff8052086c02a927703fd09ee13b827b06ed258e11092fc87cb00c41f2461780de185a006c0a5008200324abc6b328112076028881c929f01c491d49498aca1692001d31900061cd249fc59926f124e62bd84750b8124ae32780a9086500360069196924f003471248fb801a3a1a47cc00d1c0923ce0068e1c91c700346f6474f801a1d3a46fc00d2ad9233e006951c8d57003435548c9801a52da45bc00d256522c6006926a82af00340ab45eb801a17aa010c00d0041229691c85d908651b5636a8646913f045404c488d807a36123c4c7891dfa103477d47898836105482b42858ad216241424691823a025a312c03f07dd184e093803b0c25172637c86f50bf2198a2aec32f0d21102601d8067024e05ec96e8152878317e4332411b82362234703437580aa172208dc11b2c121a1c705411b86ea385408d84092c210dd61e0855d1bf637bc36383c106ea58122aece112c02)))) (q (q (ReplayFast.packedGroup 6 0x3d94aa6909325fa1e34924835f27ae425a017c0a30c36018c10b81c920c600dc2fb907d005e4b84829805b0f1a49249de810927923d94136909708aa1ffc8d5405b83fa016c9dc82831f0e3fa4032936724fd0726480907c805300a4782907d0392240483141c9814600a4782907d005e0fdc10b831109b24b8482940298146186c014907d03923d94087860906ea0a0c16d9092839300a4051821727ba418c2fb81c90e861dfc3de881d03ba35bc7c3826d086a21ca0e4c61b00c61e2c97e81fd253a424a051c063211e17c40ef81c91e0a0744051907c8393423c0ef8687042e41f40e485050efe1e1c3c592830f86359c87e92ab120216348318d5b0b8e10e421b948109061fa20efd08f0c36085c20b840f1e0a41f4831802f039200fc04b850500ca1dfc7c3878b00b507268478f650146105c2078f0520c600bc01c84511aae025a051cf650be2186c031821703be3c14014878f0f16072430a8f870506044c05280ff00da3fa43e380a301151e3e01485f10e861dfc04482c103b9077e2f882170f1e1dfc3de909b1202418c01b81090b8e077c13684950d4e4be484b478f8f164ca46b38f868c2746ac84b402f8c36085c08b81151eca3e1c13a802f00b61e3cafd878d086a418c92493811012423a26cc4d91f760fec9d8877f0f0e421c94187c32556171c26584950a61136630987c910464aaa188d07125c20c4226ac5030d3a2ef2188cfe90bee085c829881b25da0c343c692e9242a492426a84d90b8e35bc1888d8886eb0dd4951867c90e7044c06946eb8dd6421a437c6eb20a521a6226844109521582433c02b08364d4a42ec009000a05ea42cc03d278116ae2b5839f0b1614a42d2909f101a1da42d5837d002516ae0c185aa89c7163c271427b800209ea41ac58112ad209e2b888688f7f06848da4731882a1cc2012c05500491ede19495d08d0b15e4450467d80aa258a2f2c52d127d175e2ce89948a9715e443a43a384861efa03bc36500ed0d660388eca85eb112c49542f38bfe2232051c21701450bc6195954085cf4bec70d41d787020e8a0eac00105cd07460178d9481830004178407786e6238a00cd4612986202a009c7b70b49002e06081d503ae002c00c802300ee004c13f407780ee251c2f282b9111101de0ea81d1071e34cc14040198016030400c82f3002601da179c02303aa075c13f807780ee0adc4a9886684ff1bd46f4407780ee0e4c17a82b7128e46cc49440198182006405882f304fe008c0ea81d70dea175a179ce7f130d006606081d503a20a040608397130e0e4c4a6948f108a45f42bb8d7d1151002e060800b05e6152c4378897130e074c0ea81d11a660a041ac82a10cde39dc41380190d110bce17980c08bcb0e3c03b454b906a23542f2854b130d17960ea81d70bc9152e0e98e77109a1dd446942f383a654e4463400b8182152c1db800b0a960edc0ea81d105e615dca47884522fa1cd4058828107260bd46be88588bcb1bd41cb80230baf004c1bb454b83a60df4451826f106a07540eb81d10a961bd41cb8661050223740588575004657048f2454b86fa20d447783279cee2302179c2c7111109be4a0953681830304137890d03720d1c17989070bca177c0e985e90da21b1c820828b0d0a424a179c1b9121e177c0ea85e903ae234436886c703420ecc708909b06ee0e54179871c84df177c2f486d1280a2432060c1b9121e0cc448640778bca175c0ea81d100ee0a0200ec02f0182077200cc63912e9004e6f68359064e217400988350032152c1cc835903aa07441378661050202c415b8882803317942ef885d106a19f419381d303aa074449689172ae23e141378281022641e2009c85d064e37b400e88f70a960e64009837d0e420ee423a87b1230a223c45c92dd11d1004e1ac8ded11ee004c2a581d30bca177c33d82a301b200641cc835903a607540e8837d10d635141dc80b10f620a048c691851139152e465854a803323748c589a0802717942ef867b03a6004c00c810510e62336ab8895890e70c9c0ea81d1126a21cc466919b04de213433082810fb224cc058957691ef0c9c46a897b0bca177c0e9867b076a0a8c06c918a91970c8c6c248c382220a0244ec8d31195220e4358932803b074c821885d0bca177c00e88350cfa4254145887290d715d48f2401d864e21ac6c2832303a6410c2ef8013003a17a4368834702ea426c4038feb062e22e44ad48738ce224d2435c5e50bbe175c31f90910d0e19ec84a43278bbe175c0e981d1064e21ac10a863f10e60eec115486b8dea21ac1938717075e0eec6c288f7120623f4339856b1be921ce37a886b9bba06e2193c8c328c617942ef867d212a19cc009801d119a24a40ba8327113921760058897118621744b288830ad60eb443589690cde5714292887292d30e4444b81d303aa37ac33982a110cd21ae2f285df0bd20ebc95f886710d61b4484649658e2e225c1c886f50bbe07542f481d710d61b443638edb06ee0ebc43382830bca177c339867d21291cfe2c5873f1ba1225e0838897001525862c4950e92b33de41458f8492a70b1c15c892c923b0e0c33f48e991d2398c3c18968911f223c4b08b988f370bec1a3454b866223f2005c00b003224743cd854a929745fc8d249178ce624b244bc897122d24760ea81d1122e152c1cb8280922f) (ReplayFast.packedGroup 6 0x860058020821f4c8c38540ff80660c42045c11704a9002e07f800b0115042636480248117177c2f4808b12b503fe07f81b880170afc00540ff84da002a055c5670a99028e39b8f11215208a485e408f8ad245ea045c6d101131b1c01240858d8a009202dc4890a5a140202ac3b304fd014e6b180470989012e7838221208500c636294970a2e4b22017c1e911f500ae12b803d04a5009e8e28621004e46ac83d4027849a09041258eff20724124017932d1fc2009c82c802b03f63dfc03884bb0dba0092013d32d1fc24c4c9238fb100e2009c0fd8f7e805f093477f82412072092c82490750326491c0388075256e047c7f0830d13a500a602c80a10e590096012908f005e418c014841d1e0a103c8389377014500a683e80291e0a00c4012908f005e418c01592150c9210d484d87fd092a012c84386e50086425a025c0291e0a00c4012908f005e418c01592150c9210d4aa8909a80871c0c25e40318f921d14017906300523c140158025211e08e4343881d21263e1ca0190710642015c307908707fa41f426585330b72426a014c029208200c40348025010a423a018c03100524104012908f0486414c37390972136118c83e4031804a423c0149041210e00c4121886e8063421c021804b00624bac26a404b804a423c025822f205d012e014904100d200f498d4043804a423c0179063007200ec01e8f651f7640bc24d89248063016c014c025211e088c014902f005e418c012908f0c0a077483886872126193483e80431f0e00c47b2827d10ad00c62f78d6700c618443c987cd07fa1e3490a90f308be119414480310142042c1f2864903961cf42b6850b090605a43fc4043804a423c014902f20fa00f444f8115049211f4829909b0b721baa012c645004a3c14029804b208100960299041005e418c02a9053004a10448388029205e17fc94a402580aa414c0299041004a023c81785ff049619f49429092804b014c820810f0f261d1c3c6921500a6410402a9053005e418c9ea824b1f7635ac84b8043004a3d9202ac05320820154017906300560894047902f015602243c68793242a1d1c3e68d930116421c0c681871f763fa4093932d247e41c484b92ab21fa17cc2c683e3263a109c2b68497100102ae01790630056014c8208411083641c4843932d0f2204247f4408980a641041128055005e418c01580ab0f7a1f1494187491b26022c0449087030e041c07f8fe9265a41c495584cb273d02ae0559071028e4f347f44147815641c40299041005e418c0158791021307ec7c340ab811e40bc0299041044a015401790630056383c708881b1ada3fa414180ab0f9e1d246c981c90112421c7dd8107008e049c91f90970be64c7424a815305da0bf402780ff821a3e1a027c06d009e3882055c053208208946b6828321fa0b6c94d408f811e014e01790630c46191410a824704820914782902f20a600ac0298411083641c4843932d0f223fa47c3818704e61d1492493c90c25014e0a38fbb005e418c3228241205e17dc1238f05048a414c10a81d3015641c402b81d11eca014c3a29249021241f2029c02f20c600ac40e805301fd042601790630c8a090481785f7048e3c14055907100ae07447b2802b042a04241368455268621cc849821f1f0d02ae01790630c8a091c782802b048a414c120902f042a077c3a292152492171c08493c9092a09b4055909683bf00bc8318645048e3c140158215103a085a0a3c02f20c619141238f05005609148298241205e08540c681470f0e1d1c1398f8703921e4483841c988221b2a0a3c23107f502ae97c909a80970934087402f809600bc055908f00924dfa087c029205d03fe7f4800d1f0d02ae0178049015612dca5940ab805e46a484b86e5210d023e014904080b748a4820404f81fe06ec055402fa0fa013c02d8f87005e072478280292082423c0479071082e015c83e8d910d0e3d9484980a50226185a047c0292082423c051862f053a4b4202dc05b205e00bc847810f1e0a014422c8f651b22023c3438417000a424c9ba9070821f00fc0ef808f845e17c408580a104ea007421a9268810b4c8431480a280b7492c025c44f20f900be7dd802f1f0e016c83893491e0a009c08693d1208200a4110902f0096491c9f28075092a3fa40c0812503f6360c829874504961d649b2955680b73eec83e93dd1eca016c820844f24960214817405b8052013e3aa902e805f3eec02d806d00ca01bc7f48f05208200a48178027024a0604027800504424f9424a802f20a6092c04795570c3a0b5c84981470eb64bf202dcfbb06be40bc26490410c8a09341258f0520a600be013907d00b64f747b2810f1a7e00ba1bac24d0c890d7e7dd8029208241f49ee87911eca41c4042c27500664ccc782822d021e015c949824520a6016c0424311824a1e1202dc193031a421c9898fba8053016c782802920e207769a49377211e028e343909280b7028c84781dd20c600a4838805b042f1e447c340a383ba418c014907101461a1c141869f2125077602a802920e2085c0ee908f06224bf46b3909328063e1a188c78d249214140efc4591ec90776014934520e1016e14480a300b6423a051c055042e107430a878b0f1d016e014816720e100beaa690928053085c03180a3005200bc7828411082a41f4831908727ba)) (q (ReplayFast.packedGroup 6 0x171c3f284fb237a265a235c0d908e505b61be816d0b22350a232c6db0dfd118e09e833d2385002e1d8859d001626d2226c4d12211071e2ce81b9038d0dee1bd95ee887b1cec4288e968017002c0e1443b81e203b401044238ad224ec90643cd8d8a0f3218fc1f9063d0f3619e86ee87930f2436283cd0a85108623a92bc87930f341e48981084223ac6a589c30c2615dc1e983d10e962134a16896a88430f3426c89b0862f0f4c1e783d10b1e0c5a1e6c3cd079e11342968463084610d421084652bda10f427984f52b0610ec4b389190d8e02fc88493f11ed510ee22684230aea14241e683d3087611ac09f84a30fd60f4c1e887ab0b26177c4dc4465889a14242328497087604fc2354497884615d4226852d092d11962118575089a14b423284979176239c2cb83ad0976057c4b34465884615d42268509079a0f4c25187eb087611942ef88f088d7177c462443b8876108a232c4230aea0f4c2324421884615d4210844d0a5a14241e683d307a221fc42d846b027e217c30b84a288471084226852d0a120f341e9842310ee21fc42d8571027e128c3f9877117262714445866110c911ae226852d084221fc42d813f08c60f341e795ed09e613d40b8886d0d8e44249538fca8847113429685090b320f341e983d1084624e44d288b30ae204fc25187eb09aa268a232c3d10c29108e226852d084610f447384d9135910f6226852d08c6108c4c785091aca509c06c893d135a19e424d4423889a14b423187170bd614241e983d10bbe11ac3f587ab0b2626e2210c44d0a5a14242108465087a269445984230fa61fb424e443d88ca11342968509092e22ec21187d30fb20f341e880b90aea10f224bc44d0a1215b424b87f1093b17a42354497879a0f443ee854c88cb1084226852d0a122624457898f087611944ce443b8ada118c2268509079a0f4c1e880350d3610ea210c44d0a5a108424b89bf0cc20b0448c4497889a14b4210898f0a1222ec2118e770fa5108622685090bbe11ac3f887d5089a1424210899d08462312210c7f30ee21fc43ea844d0a12198421089c508462442210c3cd079e1084457446b8ae2118c2268509079a0f4c25184a1027e1a6c01a88c488c70f244be83c9092e235c22688ab0a5a25fc284895d0b260f241e683d3079e0f4424e91f701b211ac3f187ed08c512761e783d107320ecc49786c70cf2511a24bc3c9089a14244bb8595079e0f4437287d10fc2125a226c3c9089a25741d385f112f91136226849d0c2216642ff86390a0214ac462449d8b3217fc22686111339051e1c88655028d11363048599079a422483285bf284a170c22683ed24ce26943038fbd093a4262304c7170b32183c0e286390a0214ac462860907a60f442bb87a9108a523a307c9890c7214044c4852b116514061e683cf0a0118262c988b48bff15f438b85be89ab164c3d543c9879217fc30484d5135a183c96e460989aa0f2428f86091169183e36582c710f517fe1d084d50bfe26c224dc3cf07a21b9423687e10fa10fee23a92dc8793126c4c483c911b2166c0e285090c1e0fec32443c98dd60f2445746eb893626240e28599132604244af41c58af607142de46e7a3221da498c886323591b961e683cf0841016e2cc805a8d97126c23a84d513451926324898e8d93046c2b044d58b260f3c1e884d48d57100c91d85cf000a0fc234fc3f10a9517fe28985fe8c93182445746178c2a1faa211c3cd079e01fc21146158b2e1eaa309c5931361150e3698024893715d424d4501a0b642049a2906889370f441e9849b0b2e1eac3eb850089bf00fc229c06b012d10ee21d845309410f2628486090792263c1fdc52d13250f262c883fb079256ea210c6390841126e2ba84df074223841e983d10935142e09a854289bf142c1db84df0aea509c15b83d307a224dc1d0849b8b26126a308c3cd07a21eba26fc87b0b26137a307c3a10bfd18261e683d30ae204fc4c5939882131b4c08445ff87a60f3c36294970b1e50022f8d1fd0fce171a2f7c3ab274117ae2bb8571137d11962bb83cd07a611922f4c577079a0f4c35084a088cb1a842328b928bbf15dc1e683d328921a8494545c78b260f3c1e884968a9b02e421e45438d66464a285c3cd07a23a642ba8d2e8a0b19c49d04501879a0f4421d44d98b2e0f3c1e884d889bf0f3c1e8887b10e2135626a952089b3466426ac67128b513261a0801e89770f4c1e884ba897b0e7c1a08d428977150c0da449ba87647f224bc67108d11196a1c876a862f1d2c18b44638ae204fc25143fb87a60f3c0b084de862f1fdc1fd41ff862e07fa22fc6b31bf110e621c9121082244f221cc41d082e442a21bc2ed242224721fec5390a6e0fee36284dc87cb0e2c3ab43e386620cd41958abe86bf4114826840f208d0c86031840d26164c142e34311889e563a186c3a106fe573c2b483b90dc61ba4a2195b285fb19e493242ed8ace168a14ec72320fd08b6110822d214d09ce42e92ea8483357c64c423fa0da1334841423191224252112c0f50545087e6a68842842f548433891b883f707ec09e814515d507ee560813f1929077e08892cc83bb08fc42c400d8c02193c093400b801600320e9c00b107d074600589268393002c47941b98016233a0b4c00b0d55055e00588c882a7002c45841478016055a093c00b0bd5) (q (ReplayFast.packedGroup 6 0x55f2457cf7f2072409c83395fb20b122ae34390829153167c23e410b82163e6a2fdc81b20b23ec42fd8efe830f061c77148a3876216740d081c303a202b497f417d82fa3b8c77c81911e0122864da875a84d7173c135489f933241a244ec1e11c3e473206fc0db01be29c244bcf1504463cea449c90b1621223e3028280911b15640f2837691174634a6d4889883e1064791487190e24242442cadf020629aa28ec51d24222e4a437c88510de2d72442c0dd01be2cca16fc59f05bd220e97380d690ff063c78347d58d6a1f5243dc48909fa01d497a47cd8f9a0ffa43bd4c7199d21d631085028ebb167c3ae48738616141a438c40f20e521be06d8c488eb7167c23e875a90db0e5c2a3848f0f521c2a14ec47d05390156130805482ff167c29a817e90cb0d1c19c905490c700fc934485f9492551450f481b8b3e206a42dc85b10be103c6de485fa0d6107477e485ba0ae417420b8efa90b3068c9ff4857868e0ce4752417f82a214647d9817f13ba04f4512483fa4524332418d55313a9208e1a09526903b0d1c19c904a903711fc83a480986720d1c82446538ca60f8e056843286730ce41f148019ce610ca1f1c3e310010ce61f1834106722af2400cacd067a31e23fed2d5191e1a8464447f99c3e0a023fbc33517491fce29489c88fe314a44ec47ed9b520c944e847eb8a6a4222085c10b1edd1fa6a638c348fcb541c6a88d3922011f661d083ab2b8d1f5e4528560887310e46f047d587d2576a3e9c017092250423d4c65d0d791e3e294851b15f51e1621985e10bb21b423a4c1ed168919662ce83b3232a070c0b881c88c131b1c96194c68b4717c424b9489079e17c404786610c12201c2cf856b0cb2168c485880d156e31b43b488268be3125c04787170be21d241e786d3004a1e143654749892e023c38b85f10f52125c04783cf0da600943c793b50e911ea624b808f0e2e0f3c3d482b918e51ea6369856b004a242c2e6478f8cc21e3a3b2c7652bb11e3e3c7880b0f524614a638cca8c1315ac304890b156d1ea6405880d230a1da448e87a88fa31c0c18346598cb215ac05c890b18c11f3e0f091cd0e06387a3e4c2f50ac11f1e221847a8f8b2c0c4188b088ef303742ca93ed0ce21de23dec3df0d62190a3d7c48127b112ee25d829e87fb2c0c1fe47a9a98e31fa3c7c2ed0b5214a457a47858b125442349c693025e124a3aec47b0eb71c8483f475980e618523abc65d0cae049a3aad3db08cd1d363638cb68e930b1439e4497892e0f3a3a3d4af196d125e16384968e8b0b341958ba28e870ae41608bda8e7b1b1c5d64737a49a213a399c38303591cb62bd85b10d911bbe6ab92b48dd7034c22b8f668db747c48cc4497892e32da365c6c717ed17363638df28b931b1c6654457817202dc60b408f811e17aa18bc5930cbd023e04782c7079d00a618b802880070c5c00143c3862e1cca0cac3170b99023e04783cf032a2b8c1e1845705822a8a22bc457237e29d222bc261071e0ebc0d08d652bda03e46ba811b06ed0f0e0ca83cf05722ada0cac195011e115c1e185c88c2714ac307c6390de10f0e1e183cf1b2e184c3078b2a8c2746fc73b884d16f6468c5aa43c3875e184ca4483cf2946365c6068be70c720f0c93d4613abda01846b280f9075e0f3c36980251986217404b811b0b3615ec03f8eff0b72217417380970882182a307c1030c1d17261e7808f0dd6040444c86810db60ae459d4457879e023c36585c908ae46fc1d686131d5a183a2e4c3af1aca57b407c82b51b2e528c60b8c9d0c2a4ed42e48bc08d970f3c04786cb23f2115c375c59b076257b49ce8dbe8d970ad46304457856a2dd20cac19516c21b2c1e74195811e0f3c3758d971806166c1d981c302b2115c672811b00fe1854645813d032a0ca465b46eb879e0ae462646e583123faa36dcf8501b6037463346cb820633d2358d0650c9316e482d46178aee35f230ace6b02f517c624b8cd8811f023c2f88d28887b10f474145f1879e2c2415894a31955177e2c38afc811f17c42ef8afd2a4a023a2efc5df0be1184e6cc92f3182d184629995b48c1f365c60e4259868a0962304c5890b4e20343b4890b2a3e30ba2f8cb0b0ad614a4a8d8cda8bd7125c66d43e58b120f922f4d5111545177e73b89128b8f1b1c5aa45718a461a84a0a94488a9b53c41058073266914068c28ece89b319e4a2c44d58b2a19d4073877924d90ff62979088879f0f3c2c98a58879f0f3c4fa83fd14ba13546a58a4106fa28cc52c86710662197a26aca5f14b239dc42691a3146512ee09684ba80270d0400944bb80e605ea0f6c6712b59038602c80e10ed246440f644a38f62202c41d83b911261ba449144a182023e220f6c317071615dc98c81ad29d20494016874c80a707b4a0b8052893b0dfca16917f2bdd05bea6d816f1dd5126e38b9488892f1b4c04443fd8ad60ff42928a4a87fb546c51943d3930a354a1e7c3cf13bd0f462ba83ad10d623fcad143cf8f0628ca0b7c3170d460164a5191d71cce2114092814322fa05bc39a933f0eb90f2633b85c4862f0c5c2c4856b07a60f443588ee0862f0f2445f83c913660f3c24b89c10d8a145c8f483170ff60ff224bc3c9136619c424b8593079e0f44a2d91fc892f125c1e483ad075623b41098942892f0f2444288bf0562255409e833d1366) (ReplayFast.packedGroup 6 0x55ac3f5492586962c5482a4917901a0bb2475ce77124d06a62cf85670e42215c1c9891711d641544059185231a098477581a911a60364058828103ba0462475c34b101646348c288d32336091447545e38b16159c2f1880d0ed214a43c195bd068224920d4c80b101a46343b494db030606a2492c58b0ace575c2d2880d102e1da43dc801f2b791b3e1a6905506771b3c19d92d69243468c58949139226228449085670b12249c49285292a360f4c59149258dea16241d78567071e0984294951b1a76249459f49278ace23d45ac492192422282492d4bb124739ac32e80231b6e374c0ab80f311bd24862c583af0ace245c405880d231a21243b4926f04c2353c4168bf2923320b45f149178b16159c2f149138df622842cf871929121bec33440d5823a047c01c80d4863f475c3638ac3071a46041df8a8706460c7a386c5892a321c32488d211138923be34087192129228647788a1156257644059185298e30e2450c56b07560bf41d58af30ce62282487c5290a362a82464c82d11912436a8d8b30920f14942948a6c92072c846fb8a6291ff41e4145903891df159c477890b0a52149455748fd8292052c01048ef8ace167c23b868111de41e247dc33d124123de6a78a0691e70eac53248f18ce22cda477c90b0ce22322476c82d1565238e29485250a362baa436c48910d913661d584d88c130e9c30441478b06051a0b6c3a502d9117e1ca845e83ef0b1c0fb44638706118a2c3c5872be10426265810886c301a41b048c5874e23122d1c0270b45077e03281de91ab479c13083af00460e3c46a48c582ca367a451c0c70241004e2b4837f0a52004a377c32f0ddd228629495c4911b07b4615481ba3422bca3adc12500510996131826508651c162c48dd48ddf0df4aa14659827e322230cc03b023117eea7483c9a4665202169c3ab0cf2498a12bd4c7152d08463398a1883ef0ae41608bd281a344ac8a8840f2221033635984c68183094c12b803d012d009e3ad802729121d6c01383af071e167c06894bb068a033496282610b3e11ec6fe80c105021bbc10840d18b3e4b140fb875b004e0ebc130838f0b3e11ec38c86f523ce37f41bb8659002e0024169929101a20f220fbc75b004e03348f341e583ee232a066c1a10eb6009c1d7838f019a07922f9d51b13a513c631084fc815753c40554095812a1752146c03d051911fe3ef9162851b00ec430924282ff05447de410d807e0fd2013c02702fe36ec013810d051a167c322847d2b6d0dce6f3907682ff0434013817f051b27e44e581ff875619cc2948e0082ff191404e85d482ab159c48540aba6aa2312027c6731b45009e16f804f0eb60e3c0558027009e046c3ad810d0b3e0d14ad4817f0afe3494080847d114641d2055c3bf07620402027c75b021a26d42b5859f08fa1a040ff9079051a3dfa013c04f0202009c055824702a907fe4f3882d1431055685b859f08fe03ee83c868720ed009e086859f08f6013c013921b01f63bfc8338417082241dc82c862325b103ee5228a15148e13544f64027821a167c23d80fb009e094412b924b1dfe3dfc013905902aa104483340fb809e1d6c1c780fb049207fc03288e283ff03ec12180ab809e04342cf847b1efe40e41ab828913ce28440af80aa81f7013c08080fa8157285c4f380ab142103ee07d804f021a09b42cf95a908fe206c7bf8eff0a6a0dcc7f0815506ae06047d884b9096e41ec82c85f3083a104483b9067048a092c2789039204e009430c81fe86e73dfc279906702aa105c208907726fe416207dc75b009e03ec1a2810d0b3e56a423f85a91efe20343b483572a3e28845078a2309aa27a2027c75b07620e3c1df88a10eb60ec42ce81a1071e167c1a281c302e2013c44685fb037211ec71e80ad1bfe223c2b083770e0a0dca2fdcd2511410dce77793f6809f16743ad83b1038622841b5838f03420dcc027410d8eb617eca44810c8e7f4c046b6410d8eb617ec0869583058a1cfa250cf43201e06047e8410d8d0217ec84a875b071e0f141d8809f09420434783824f11d71a1c84848e9916e0a02473c6010611238e93a92c705010ffe30d83fe91b31b648ae4893a98e2b4a2fdc5fb0b3e4b122fdc75b1126167c2fd91e700460ebc130838f0e3211ec13f88d9287e4a4432c80c12a6919661d78261071e0d2416a91ff118e537472045fb9126008c0f2c75b136a03dc32c859d075e479c130838f0b3e1c6437a827f11c2197424481e526da0ba492185fa91c31c1432b9410819b09840d0865903ee033446a834891bb01b491648d98b8a370495b48d78d4e2e0a2fdc59f08fe14d42fd48d581820a0204ac095250123463388ab28e7f15ac39f48cfaa362eaa457c4891b55224e2cf847d0eb6224c08083b10b3a22bc04e960c91970ec41a483be9183174c5024893915e0274465473f91821cfc44948cb8b3e11f495b48c9aa3630ea462d1af038d23065cd8773162122be3ad838f115e0efc1d8836311810c3e1878c3a918304042cf871908fa1a0475e90491efe41e4146867118560cac61d48bf83c221848e648b5891222e445a80969177098c05748b9807e00ec26048b580ce01aca4348b383c21f42458c88f0cc522be2cf847d04da22c40809273256e090c1248039012e01ac22c88ae91631d6c1dd859d136a070c71e8d2524fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1258339103a017c828904510ce3be2045c83d0b9e509c13083970afa1c0c2a584c5097e153c24688450b7a022c36a828102ae044c08b820902f201e2045c261040a219413e808a90cb0a048e68f12908b253c3cb483d8afa20f21e8cadb14da0f44567483d8e0636943ab47a595c20b1c4ee476595b60b1c4eb416982d209be340864d212905a605e816908f241fa0b4c57d02d209841cb94271a5a4194422826f07be2b843b28afa84df2b6c53687a5107a0df4102826e908b201c4324169872e195c385816910c9206e79887511ab11fd65708145157d1fb656d82b7155d1e9656d82c315091e5e313922905451e065568aa9123e2ada3b2c639042d0b8e1718a7d05862ab23a0cacd06662a0a1bdc37b155a0b1c4e7437b856e0ae44ea42e3856e0acc54140bd817a0b8c38c434f817e353c3b687dd29b22bfa05ec66905c63b041bd958314ee2c3457b91bf01790b8e1bd82e30cd10c7e44a81070506509c53194db1dd646643ad42e3869e0b8c73b8af3109a468c56842e3869e0b8c18f8741056a51fc41d9185234a274a3a0c2b5139d193633988d0863f0d3c73f80b10c990b8e1a782e30e822ac440d8a6f076257b457981591d2e213442791910f460c7c5684741a84e46fc53742e3869e0b8c3a0947f107646143f087651d2e4694569476594ca359455980d90b26529a3a0c34f05c6041c05ec597071651fc73f94911076211405e889b231a46148be94db1dd646643ad931885c7008c1c783af04c2509c8f38323237e0e2ca3f8e7f108202c43ce88d50502299c0ec827b0d460b8a1a7c66915f21d044f1876514f2359406c8b012bc6164c21393a1069e2e823b2caf90eca278a3a0caf90e8229e4a138d651602578c55d80d90bdf109c2f7474195f21e043a045c59b8217123c0c3af04c22c048c580d90b8a1dbc8ff88de8ecb1de45804759a81a0dac4734741957613545804003824a000a36dc103160115ce15f8a9c873b056402d437b873a0dec57b8add0ae60b1c4ec4573a84e0adc558437b86f61d9436d857307420b1c8db82bf13a6211c4e682b7058639fc10087b9139e272c05887410fd90dee1ce837b15ce2c34a1382b715750dee1ce837b159a2b5c15b942715550deea3f883b230a468c56f947f108e1ee441d918523460dec73f80b11026007c15b8759154a38b43a08ab88eb3509c559437b95be0dec15b8ac9284e2aa21cec39d0eb11d9657382c713c51b6e15a89d4873b0e745358a790742204c73f820114c60adc16180b1259e29943a08a60873b1b6c3b28acd15b251fc4098e7f073a2a5c16180b115561d0454047658eca2b9c1e882b7016202fc55d8aa704c247341618a908ecb1d9456f919923e251fa36dc3ad0db62b4c5668ad9157a36848cc46db8b2e1b6c5738acb2bc60df4192865e8db71d9455f8adf0db655223b2c57306fe39bc8db475995f22b745688a6f0b2e1272375c6eb1af914e629c87f48e8f14442c483a70d9a0b7429c8780802b06a400a87051996345c3b291a28e4f19c4362870c85bb2e2c0b282dc8dd704f49f7450d82ca1b34286467f8f4a1432253c7ef094d07de0fb87268aa714bc7b844d382ca05844f543fd8b3e0ff2251c33d1439005602e801485bb1b34a654015802a0b7425185890a22159c2d0880b230a2e2c3f0880d08ca28ba251c5890a22159c2d0880b230a20343b484a285bb06a416e44a38cfe0d3ca4b42dd879e17c42d186ea802b0b7425180150a2216142b385a5101620348c287e1171632cc232c4270ce2134c8f440158a2206a42cf801501ea267c2e580d5a73a11dc06a40158ace16142d2880b230a00545c587e1114230ea1e9c8bd18550b7625185670352162423283d30b4e242c601880d189a1da41d980f505ba267c1308d7d0aa60a7c3ac8c8a88cb128c0d485890ace354c485880b101a46143b484650b96353c5fb91a31839172e07a85c50b961e5a232c4652346319a251c1a90b12159c48985a7101646143a384a317162d323a3c74716c1228621391e90ce24e6c23447f181ea50c44cf47058da60212251c3ad1351119661f8e9719a10c361bf83a10b12573c18684a30f6646148c884652b65119e33892de8353119c0d485890e0a009c4ec951115391c1623388a1042615ac0d48a6f105a2bca233c8a10e0a06a43f8856b0b12084c013951108cd1fc60d488a10e0a084c3f8856b2b411c160d488c70ad61c12463c3ad0a5216a440591850f0647f4664416fa3ae20ec8c6816e8e0b23d45a8446791ea2fc21edc467152d06a638281a907b51c160d48567118e159c38248c7804e16242d3880b230a28048d18a068ca7194c4758432835306a42ce82dd11411d760f68a70835306a43ae85890ace231c48385a0918f202c8c294c714d11fce2cf936a8c9b479c1c7826111aa223ca0683490cc608f432688c68ebb06a42b3858b0b4e202c8c2919911250bb61a2939083530bb43f981a90eb91fce45081a9004e20343b488f70fe6249c9da82c11205249e6a782c5161d1fce47b81a90ace1fccad548f791ee06a41edc0270b3e034c1ed48f7901a1da440591850352009c8cc88f6922f46148c694db11a6056474548eb84d20a822f1c0ef01e600820d4c9130352178caec880d102e1da43dc8b25057e119c59141a9922622840d4859f0e42215c48b88eb100e) (ReplayFast.packedGroup 6 0x226c8fe46eb999a2d5c2ba88491c3102fe42b85f7017e327c6188c810756469419a884f0f460a3c651869501b226d4655828921ed0a3e3c18b48817f002c42b85f7072e02fc14787b7076216744da88cb03864bec07681710372055c04986ea8dbf00947d986df1f691ede05f87b711662cf23dbc7b707060a4468c876728ae2dda3dbcccd10122d5a147c5f726820a3c62087b718e50a3e8e783ab0e22213c42887a30e76231c66c8d1b1a3e22641479480918f1edc01886391989228642e86ba815731cc5cf8c690d8a145c31d80aa91373c746be4885800a0532435c2650ac120268ce884d0ed2515a3f6c86b19991f9e62082b3175d1eb62e7876f1bb51bae23b81208cff0acc58e45f78016198404545ef874225ba286c58f0a1914e62c788c50d9a059433f4313827a066429c86ea85e3480492e822484e31ffc9c9425fab162e7c5e185ef178902fe19488a081574b248f4401d85e21c42005c313101202fc18987e7180a307c3388aa50762041c5ee868117f2216c4da80ed03a2002c5f49181172a02ac0fc903e801726d406c86710756164c1c1813d1f6e002c02380491ec640b482f85f70f5a4a1ca2c825f003902fe13880bf06260ec48c0885b04261fb2412cc6903f22f12138c3131012226a05fc3131012209405f83130d02216c4da80ed03a20324442958b1ec609c41578c691882164c1ed48bd8686227631d8030817f0c4c05f88098426216a05fc0bf062620941d8880910b6562c36383a70b3a1c3c0e1884f02b21e8c4c18884904b0d1c41245398a721d82412c7e715ca323419e8ea48fdb0aeca4a4313a8fa0c4c5ab8b7d0ce2468c42888290cf62dba189c89d0fda0ebc189878319a619c48cc8851105219ec662431395ae0e1c189882515fe19c433d8aee8fdb22f43c187ec917b0abc55c48b39882346461848a1867a320244ec7e7262d226e3f382af189d22561a891d88fcf0afc5fc8aa50fce1bba442c2af18611f9e8bf9521183d0cde2ba8336895f1f9c25748678d8a51048e0486586c621861b582d111bd216e3699341004921161f884be907b2ed41598c4e851f1b1c1ed82cd051e0c6a280c501122d20e616182b7173d20265fc87ed855e31020b6c33102d907360e681cf0f4d1f363228438870b0cac1c247a5a91219a206fc0df156603745324781875a23ca3b6c6711bc91d962c786c529fe535a3aac57d0e2e1702235c3f90cf2138c26e81590a8211ac9af46fd81b24e8234ac4270a0919ee31c86888c8719cc6f244ff83c20d148c086fd2b6112be2c684271375123e363832b07b60b34a39437b8d8a2ada196c6c516150c7e548832d15b10a1e0f091cd113a236c430425584fa0952137d43f26b504264228402817b3a3ca67408b81162bdc05e89e105622b2456b83a7123a1d9c8c291fd15fd02fe05e89e105822a9205ec26f01162bdc05e8aff084e02fc55285cb15fe19c455c83ab274203644da8b0902122b5a05ec08b017a09bc57b8a77063e2a9414383af04c2461c011827f15ae1b1c012869510710a1e18f8aa50b2e15d455c919d109a214c3b4877b1dd60acc1438a8f15ae0f6c5648dc7068a0dea05fc575017e353ca0e94d887b70e0c3d6437b8f9e3764459434f897609fa18fc575069d09be0458ae506fa2bfc2c986711c6e197a045c0bd01160b8c38b826e85c71c5ca31408b81160b8c18f8a99055e2ab218fc2e3057e0adc54942e385c62b7454c85751a9e02fc3b687dd29b22b7a179c2bf14c50b8e2b98217057e0f6c1be87b10f6646348c287690aea353c3c481ad005a0c7a10bc2bf058e27320fec88513a905a636387548117022c56e8af30b260df4338865f06622b42045c0bd011605a20f7c4ff0a06123c8dd94528117022c0f787ed05c6085431c907705e6188c310860d0c3e187481c9067004a23fc03181fd155a1e4c10b823f8d8a1f320f7c08b0fda0dec2dc85b1072e15f437a86810c86191417986230c42176430f802503de34b49258ff524c20dac1b882650bca12bc18487810ce608fc15b8ae283df0e5c37a81ef0c16045c08a824f049a024404988cd0f9e0a0445b87d30f01190e31c908b0ce62ab410b8ab287a3443c8a3841b1e75022e1cb82611a5a022c3b283d10b72416431c90770c8a197493c863d0c46188440482a320ce473495d841124863bfa1e8c39704c234b438184790c860c143d2408b8afa509c04585af0b720e5c1308d2d0dea19ec05880c307a237f482c883d0bb210cc42d8dc920ce188c30e84110546044477f485b89d6211241ec6d505e6372236ad239061655d233dc261072e1bd41408023023a048432b80ef01e600f44708021091a1f4c29842f38cba18f2045d427072e0984696857d0dea19ec2ec808b0c8a188c30e862105460a8407983670daa0bcc05881110c160f4236ac17902ea16643e9408b8cf6022ca13839704c234b42be86d501620f4441e885b0c4e211443292da907b045c088879707c11b561cb82610502010c36a883c8cf7022ca13839704c234b42be865d0cae010c31e867b107a1b5414080b107a221942de8d8b07c2166491048658226045c151922910b520f61a586468dab07841a3864681170e5c1308d2d284e20f42e7808b0c8a188c30e92030c420a8c2f2817901e60bcc0ab8113271a2022179c21504c20e5c14091cd0e06)) (q (ReplayFast.packedGroup 6 0x6f401384cb0766167c92a817b09761c642bf86f50d6618448e4407385ae1dfc9da80728333447426d900080e70e34013858509960b5c3bf83b30b3e12ec22b8323274a4cd42a787190da6056442e939d281e1acc330865b019e53ac34c8d7111be3b7c1b5856b0612169409a9255101e01cc27d82a3033248042ea89ca8977009c265859f0a5e2c0c454907488af0b5c3bf838d29710f9e1b584ba804f009c16b877f07660f9c10991810da6172c01282bb8d960aec39e43e78b3e168c1f381a9079e023c2f880d308ae201c3e2855287cf0f9c3ca808e87cf167c3c788a907cd1f1e5df91f517211e3e0d0859d05ae1dfc01385a3115226d407b80f90f1e0a743e39074818348a406047c78342167416b877f004e26d407b80f90f1e167c29a478f8dea23f414742ed871a0bb228dc80d0ed2202c8c2889310ee15944e2851a87a7272c1608a7a857b0af409f88ce857b06ac1c38b8f11ea29ea013c027057a1e3c2cf83d28f870a7c8ff876f0c4e01da33bc0f507660684130839307aa032c6e986768f1f0b5c109877e8a3309841c99566857b009c16b877f04260ff214ec519121e544c3c7402785ae1dfc24b859f0b3a0ecc0e181a1053a167c76981a9004e160c39093ab20fe1f1c97f90892abe146415e890e86af122491140df81be0d5a3ddc74716b11ede3a38b4c87fb167c39083fc8f2b17c41fec80707f91e2e4b081aa8f0f1bec33988ee8eff006c1fa474d8dae2c7a384c01515e91bce090811d0dd7019404d4643802a29d21c4c3890c851a5e00a8ae280b308e4848400380b2000c0d543f580ba0fd453285638ad623b21fac3f50a5215ac46443f58ad614a448643d38e46097a02ec56b003601741e983f5155223d461243f58d2e0fd41c683b10b3e4b8c1d891810cc2158c53e82bb1525158e33085630ad61bcc37545638a1a1bd40d085628de714a42b585890b4a20343b489c52a3630f21facaad0a520fd469e8c5087eb2ab4294856b0b3e19849d5858917a6312c48885a487a7006c1fa8aa9141e576440591850a521624a8a8bcf07a6168a1fac6f300360fd434bc1a9002a2ac455b85670a1e1b14326870c87eb0fd44e785890ad654442d38a931016168c8c2864d10090fd63a683f50e121a5c2d1859f0cc21c646e38747058a2e5a384c7090d2d1d363a686978ad61a5a3a6c529004e1c262c4856b2a2a1baa379c01b00ba2ab4aec880b230a1fa2375c8f517a11a5e47a8a108cff176ca9d46298a522a5230cc7050be10b5634b82d4832b1e540ca41f59a4a4d6a015c253005607d22fbc6c50e99177e19a94c48ac7167414789b50296052421d454d97162b3228dc8f517e5017615b805d0ad6223202ec2b700b9143636985cd00490fd6294850f156d01761db859f0e420174403850d0a360fd202ec56b00ba0c3455d450d8ad607b463243f58b52202c40b91850f72548455986ef18750a3e2c1828e86a3024c090428f8d6612241a99218851316142ef4279ab96246c405425f8b3e35c429990888467010430c42298a121bca10ec3a9292507e60fc8f0d217208a4852420b83b63ce20fcc1f9043a08cc78d41f9a1b6086c7a541db91120f420eac06d24ae08320c9cfb31f4a062477141919e7656442098f2e817f01241f84033800e3aa2005c00b0cc200ca055c0ab0322064c77340ab9fa606347a3403380160e5c05f8033034202ac13083cb01ea0ecc6e9829f0c521d5a055c033034202fc2fb800b072e076c1d89583077e0a3c34083230fce562c105854d03f21acc0ea830906d60b3c14080c7106a10ec36986c7015643841448fa083f31534ac5868103f240fa105c00b072e076c01983b1077e0c8c05f85f72b060a3c0d086f505d20bdc131820b0292052c13c843b03a204642af93348417562c3f3868129ca082c0fc90a304be08bc32290d884bf562c5e482db06a2097a0fcd58b0fce20941d385930e26213c39c81f918de2e7c31d86c70a461bc20fcc1f90512097a1a8c0d9136a2f2a16dc50d0ff63b120edc6eb017e1c84403800b03c217dc92981db05b60eac1fa8cef19fa15d409f835087eb252c3774351920a33f436391a50a462134427876909f61e8c39c938b033e1bc41a8955a85b7313c6378dd711c9076e65c8dd703b500ce05f800b072e1bd401982db04c252ec1d7892285b702fc01983f51b8e0b6c2fb43f5801600cc05f85f7051e0b6e3f387830cfe2cf2147c1e1068a1f3c3e880c7051e0b3c16d428f868a3af2019d253001602fc01987210bee201c8b68261051e473216dc7ed029d0a3e05887b7051d00ce0198e2d06963a920edc8e519ad00ce05f85f724a61c84403828f0bee002c05f872110b60ed4403865d24a6078410a82d704da1bd401190552062158c38482eb0f3609fc7de803303b61dfc3c3878b0f8620247f592e707ea41943dd9091049e091416d8f07208619f484a47bb8f76422413292fe9013057c0c081851972335c1be89c68ac7201c92981e1072e1c2c2b1880906120dac8e680b10f6f1e0c3db4809826a220c7f5815f120a32e23f6c6b30f9e35ec0ab82d101221d5c10394b48f6f32e46f187ec8dd720e441e428f96c62e041d088e4817f002c05f828f04c206841e58055133e47fca99428f8bee1bac1478c808dd717dc42b80bf075e002c13086eb074e34645bb8b7d0aea) (q (ReplayFast.packedGroup 6 0x842111c50f03e1081638283ce83e319c438641e799c2468c65841dd8e6e2e2a0dec6c70de106ce8f8944882470e9c34a40eb80460d4a067cb5917162e1a050c82d29b600a4775405189520d4a013c705092d004e0098589037a009a009c0cf0142167c391805105ae1dfc04c801304c2032c8e6834b0ad641543a0830d063d033e05080ce804f06a40508013004e190c57a869715aa0cc46a988170f725672067c0510cc206a41fe40a180a2026416b877f0fe652ec1d7839304c21bd4491409981320142009c051002602660de85a28027004c2cf82d70efe014400a86610e32522413080cb239a0d2c82a83410a5215ac2c595d70b4a549465d40138b3e0b5c3bf802700a200543308719291202642d185850f6e1eec1d0801281330b5c3bf802700a2522413080cb239a249204ac82d153d01de2b4838b0f1501be7f6871080b30bcc535405180a200540d48057837a1b4c0448ad480a301dc12f806f05ae1dfc10480570a12238c2bf835709121f5402880590122079c0a484c1089e41fa02cc6452b0a026c03481f080a301bc02b807711c615ac013890705ae1dfc783805920fe085424a820900a2036407981b303ce05649c640519e0e041c21a8f890232014422890650836179a02cc64500b2561202bc07720fe015c03b825f0b3e01bc16b877f0fd6122470a88070afe422470982090506045408b85a91f123d9c40680a12322025410a809103ce048c9c68149080a13d497f8fbd20e61ab42168441005a072c26390430d6a081409340958c8a424404a8223045e410c0ee9030812b18e43e3405780ee41fc16b877f00de01dc12f90890b3e009c3f582f101e603647838e15100e15fc24a8e130412041c21a8095042a079c9c6840525fe41cc220805720ca10442f340958b5220348c8880b231a191484882391dd6026203bc59f0e42033c16b877f00de009c2cf80951ae201da04ac2d70efe01bca5d93b5075e033c2bf859f0632122404a85092b0a19143ea81f124261c6435982bd01d612fc17483a3089e0a5408f420984ce03bc21780c5015d03e608f812101e6074a03bc179271a0c6407c87190da60ebc9da94bb0cb61ab40128655024e008c13a814b05d2099c0108077041218740f8828f837a1cf213ac6d3004a1acc0bc938d051e14cc26281bd1ebe358c365827520510a3e22f81d301e6218204ac2d70efe167c04a93b50e41025616b877f0b3e0c64067806f004e03e438c83af2976196c3228023051e4e3415e814b05d2099c01080f305e20e8c0f885891056202c8c6918511a6025215ec6b30afe20d490c83eb1ac6113cabd812105774e1404d428f80464b9c975828f245603cc178428f8d66122414784ef2695079e0e9802107d6052c04981e680ef03cc03b40cf91c6033c2cf82d70efe1c8436993b5004a06f415d40cf8b3e1c8438c865b05ae1dfc9da80270b3e14d432280cf210207c411c822f1e0207748144297a462047a0f8d281062a1752067c589019e252440591850a020252067cbab15161e0c58d406f85be01bc16b877f0b3e03e438c93b50d66033c284880329d60b5c3bf859f01f24ed42cf847d0c8a0dccac240cf80de167c07c82d70efe4ed4013847d013a191477f85a920ee202c11c9185012a1a1c8cd40998e9a2c3a037c59f00de1c8416f406f80de2c0c2cf852f211201bc30c409592422c62037c09505ae1dfc01393b50132377c909806f0b3e4a440ba861481330b5c3bf8027276a025414e943f03e2026406783d283e350fc15e8099019f19142ea409585ae1dfc1d7838d078a025401382d70efe0a749da85a91016146c8c69185019e0b148cc89c8819f29849f689ca812b0b5c3bf93b50b3e1c6418c82d70efe0ebc1c686110cb62184011837705ae1dfc133859f0e32196c013829d012a07c40678309029e54a476f85890ad6169414b851a812b167c01382d70efe00149738095054648bc90986158a6a140a04ac29d0b3e1c6432d82d70efe025415ec5a924220af2308c59f0e061c6214bc82d2b550256942829701290af62b582bc80ef50cc151820900ed07ae0a581eb2af5080e048820300f1157ea98880c8aa73cc440d87510e621b8225dc2bf154511ee8a7900f099e44c222bd23726b90f9e01e90d2830f060c0c342718ce233ca0dec4cb0e0903e69d5871c81af403c87881831fa103361c3856b035501ce90e87c30545009e03980270996097a039c59f0e4201cc16b93b50efd01ce2cf872100e60b5c3bf80cd01ea11ec01384cb0da6009406b8fe109b6042483340d785ae1dfc06680f901ee03d403980150b3e0c6401384cb0766068430a8457281e0f4c13882950ba903362cf8721071a01cc18c802709960b5c3bf83b303424cd41f392990f7e1ffc9fa87c080e7167c39082d70efe167c03980d7076606f42bf938d0392052c1f581c30a9e033438c41bd804e132c581859f0a5e0b5c3bf80d701f201cc3698fe3004a136c83492f11aee420c343908081af4cd4039c2d70efe01cc07a81bc80e70e3401384cb05ae1dfc1d9859f00e6460433b871910ba0f9c06b86b329d60c242af82f1823e115408c40d785ae1dfc1d9802709960f9c42e91810fe252ec178859f0a5e2c0c06b908109760a5c45544bb876646041c682250ede07c497c830888af0e3442e88f8837b0b5c3bf807301f2) (ReplayFast.packedGroup 6 0x75a0d4cce90352340428981ac83b7449c030900a835b06a40d641d78b1a1c54427885123de1cec0eb84dc835b33e43388d010e361b148b5925b22dd06a60098d030b321c6c2df81ad19d2076c67f851f0026340c38d85c30b3216fc0d48ce883b7004c4a88d02838f214c3bd88510e7616540738679043a0ff423941ad8026340c2bd85792b1d06a60098d030b6e15e467f857b19e20f7c88f416380260ac20aac01310b5050e009946e82773174a138b7282732e2c61d41378af6108207ec71b17b1035634e849f0049033628488668177055c09040a181422d1c3508b4a81431a8c46b4099813211fc3ef90f90dc645ca04cc69b102a1f7c8b286e921f5025610581db2b4e0f4203bcce1188a10f466f406f8d8a0eb4a71405da5ee1bfa027c32b052100a600981628037004c67b401980e201d499a40158ce607fa009c0130036005401480cd0b96084c00c805d069e00641c58015005204e41424019802a00a400d82130ad6017400c8cad04be329200cc01b002a00a4066899f02b2084c02780f50ad6006402e866107224abc191806f070e01dc8bd880d101e1da427d81ad0162046403d8d71033901de02e8ca10e8e31f2037cbe304be2f9a027c029002a017400d815504262b1a014c05d005215ac5a2867122f62044414867b168500a604a806f0036013c8df85890a3a0e2c2b58015020e017400d828300ee258409d81370e6a00a4405883b0b4a1b5c2938be0809f025429480990ad60054083805d009e246204cc56b105a005400c805d0cc2329204ac05d14ce01742b580d480df01742b5806f012a1d245a040958ad601742d582bc80df01742b581ed157d00561f2805d0b1200545138acb2a222fac2d18747190500562c4805d012a005403795110c5101be04a80150b1215ac02e9515152a23d45ef4015812a168c330856b00ba0054ae58ac3101a02e403740958ad6017404c88f5143501be3b480fd04f101761f2809500ba0284294856b003616242d3880b1602461441691a300dd025602e80a10a52143c29285a3012a1a8cad48e491535025618989e280bb028429480a100ba00642b5801b0cc2050c1098589012a241c2b581070176006a04ac09514c5050e6b880a080bb033400d83af0142143c2d1829d0a5216242d181a90912050c2c1856b0dea142400d805d034216742b0842d085e169c40687692b9204d445784c307d6054c0e381c90372175c315948680bb16242d1856b00ba241c3b99511153d017602e89c883530f3ca889554828700540d485e9079d04e62888154819b0ce41e1406f94d201bc1098ad4814315ac2c485a5101a1da4a8f88111052202c1c180a104ae006c06683a7059a57143d3866f04b60f2c1e940cd94d2084c02b40a184ae041c2c5801b050615ac1c180cd014216940a1813910162034014828887a729c453686710cf500a68c2918d075a3baca6d919b17320734014425784ae16242b585a5101a1da48c8951f241a16242b585a5101646144f18ad92a2a2e2c2d18aa684af16242b585a5101620348c287692a3e17cca8a843704ae168c5c5866115a10f0e2cf958086f7548452b43738db629e20f6c1ed1589017641689da8037162402e801a85fb0cf48de401b803615ac4688df5155507fe3388c4880bb07fc69d805c83ff0dcc0ff83f51bee29920ffc1ff06e60eac2b582fd14e10dce00d83f50b1634ec00d8562869f004c5f3858719410c4e553951316010b561a4809e813302644e842d3aa5a4a5a144c7690e6508c619e8312845f1fd409e8658837f48ec0308071037d088e993923b03e301c408c41d78a8211a20aac06f002615ac12f8ac480df108c287856b0d8a01bc0f88b0080df006436281f115a608bc0ac899f0cc22acc0eb8a9e803301bc0d4801500320dcc2b383ad0ea61b1c56a4019803201ba06ac82d158901be00a806f14de06a453a85851aa6203440587e1230a159c111406f82aa035400a823100de055600a856b02aa1d7453541558ad6004c00a815505122afc15f8a9507aa19bcad64289802a0a2456e83d30b0a354c40591850a990a260d4801505a612ec16980150ae615ac0d480152b9620343b48d4f05110b4e1ea866f0ad656b20aac01505a62b740aa8aac85a715ac00a864d2b590a2648f8aa28447119453840d58352167c111899f01ea1c64a4480d48447267c07a81a1075e06a42cf828901a901be2b580150352088c037837315fa136406c933502b208bc56a406f8ad601ba111c1a9002a2adc559837b04450a26130834e80df143c1d581a9002a0a242d0880b230a0b4c037423185aa017453340e58d0208c2071c581280d00a6014846101ca038c3d583c309ae1a2c24343fd87ee567a0eec6cd03b90f4e0d48696874715b44b942dd8b1e0b72029c4b100a5080e079820286e706a4384431f8b1e54020edc50903b507ae35a81ea8633031c28c40558342015218ac3f518610b5616b877e826304c416a430d8dea2382179c1a30fa5043e37b810e82df51440b742f1822a48c2066c38301990b7e3388a56824b19cc47840cd8aca051405040bb850602ea050c58b0abe1692027c58b0ad6169402780a08177169c050c80b231a536c40687690ad60e1c06695c3017604948c683ad039a028215ec82d190d09d615f8b2884bf143c393422f86560b3430442118ce2)))) (q (q (ReplayFast.packedGroup 6 0x563c2a9431f976e2e9c0918bb88513174433481e9281909ce27c87850ac107fe9cb937b013d05060a081d787561a5474b884d23220abc60a9449183105060a085230ce645220cdc045024105061578c1a81a319d406841398282066c08d8139027715e46b280ed01e2166c0d092dd091211d42b08433114a17842ec86d10bc904e60a094270d02352caf6813b08ea04e40eb88990b99075e362828923d2316c4268577232247d48eb8bd503ae30a209ccc6b18ce15dc09c91f523ae2f5c61581d7819613fc1398120827705041d881bf03fe352c6b280d92bda509c0d7808b03ae0c7c09d8c6728fe04e641d918502710c7e18f8c61113251fc2138593293d0c7e34085170b1a0c7c448838b2306201218fc3f90ce20a242dc913483ff05046a58bd92b0619a20ebcc6b18b631d4362832f18c5066e19b94270282359406c819b03ae022c0ff831f0ce2164c61c83c928910cdea1381411aca03640cd81d7011607fc61e831f863e048c62f431f8b2651c20ffc1d70116066ca138c650a460c7a0ebd42703ae07fc1ca8337027e2aca1cac1d703fe509c09f8aaa866f075ca26819a83af04dc23a8141284e1a04af68c6503ae19c463684f5187a1b1c8ac41ff826e14240cd942703fe2acc18fd4490d42210439c85df187507fe338819b0ade04dc28481411aca0364a2486a1107621043f087ef094a150429e846e833705046a58d6501b257b40ac942718e22aec635813f0d02075c338852318ea310c19a812323461b1c631884f026e13ec39c84f509e6066c3788c5b082e44fa0ebc1d70282352caf68159284e179c0eb8141063e57b20ebc1411a96163c6b280d9284e3194638838b0ce2075c2fd8c5e83af132c2988136828307fc0a0942707420cdc55b8ab303ae2aba19bc3a106820cdca9088550f72132219bcc670b5231520ffd427188a050462686c503fe311c624832f8ce212bc8f441ffa84e31140a08c4d08ea1a0400a8c4903fe075c1cc81be851319c4340806103fd05060a0832f284e0a24625852d188a14ac241428982820a24197d42701160fec55a4289a84e0a24284852d187a319462b832f2a421b1c31c92c88513509c1d08137072a30f461d8c390912164c2d5833718860a246124395826e0e84a1381af0dde1ec43d991850ed2468c632813b0dce0cdc3c48c6b0a1630aa0a0d42702820e540458aab026e1424557863906621b1c378882f230a468c55943958282509c1d08395065e23921cac5d718750c7e0ac86c5063e1fec8f44141a84e2ab42cd8c350282070406c8c490246468c623884f026e1ce42848c45066a1b1c3074141a84e30d45568159028206a43ec83950a120e8e19a85a6872b509c09b8c47035251fc41d918523fa31220a0c141284e30d455683950a460e8c36383df189a120c2dc84f50d0200548ac4483a84e30d43638681002a45a462282910c7245821efc48305b90e8ea13857d155a2f643858c4718921a6c2138c4507be129c1d14141a84e12540a88aad186a309c29c8c4d02820ca41a385230d8e3efc27a8fc48b9b1b4c2e691588bcf1d9463545d7a73226343b345ab8b5621348c88dcb10aa1ee415b85d68b570e848fe85aa8baf509c61c86ef011516aea13837f0b5651fca48883b285e30ea2d5c1af056e04ea24cc47f001612622d4c6390061169e36383a70d42177c72c8895105d075e36281d68b4b1a8c3508be4879b145c1e645a38b9e51520c6c81f1dd206347d241cd9b6634d40c08dcc836f0f2c28d80e7062900be1c9837711f200bc063859e805b0e2ca3f89311cfe20ec016918d039a06d43ad81b68b4341cc783841120c901360ab8021062201322cfc35b2551162e201921d2bfd129e25387da8027004c71345898026562a005c0130015022e009808a8483004c120458780262e122c2c0131031160e00992528b03004c53b457380262a922b6c013146915ae0098b3c8ad3004c55c4567802631da2b2c0131881158e0098c808abf004c666454d8026331229ac013197114be0098cdc8a53004c5c0452780262c12292c01316dd14760098b568a37004c5a4451980262d8a288c01315c9143e0098d028a03004c67344ef80262fa226ec013159113660098ca689af004c65744c380262c2225dc01315ad12c60098b0c893f004c57744998026282a243c01317f111fe0098c2288e7004c596446b8026307a232c013151d11860098b9e88bf004c5ca443780262c72216c0131799108e0098d228843004c66943fd8026296a1fac01313c10fae0098c6887cb004c62743d380262bfa1e8c01316f90f2e0098ca28787004c5c4439d8026344a1a7c0131a150c860098a4c8627004c62c42bd8026303a158c3870f410a761d685970dce21343ba8b99036a1b0c1ce42919182480a0ebc67107f2144c0eb42898d66038a142c19310fe4222141cfc71f9e103c7e442799f7a3fac0c08f0684bf3c1c372908884af009430581fb1f4e3eb47d784991f660c847d4421da3fe1ae2052c0a502225622105c2611a4d07b6363863926dd06a60098d03035207b46808ae70a5a33fc2848ce90e3604fc1058b6517b23ef467893df0f79082e5738783197507fe1fc912a83db004c68181ed16ca509c62881a90a1233a42c786c52382213c4288cf923de1cec23541ed99f233a41fc81a90a1206b61d686710d8a) (ReplayFast.packedGroup 6 0xa9212fc3af02825224a7a8093008a048423a8668843b00fc15d404180820ebc1e29427110e0544a12817906ba53d425c85c308ea022c12f82a50ede087212fc11504bd01061d7888702a215e402085c1090616fa020c3af0282221c0a88579078a0d7404f854f094e0a7c1528243023e046423a85ad00821dbc42244a7875e221c0a89425284e05e425385c308ea045412f808a894f16b483f44a582a205f2247c13d027e32a2241c3af29ea11d42dc87a4890315f4005447f9cf646b223bd4d50b8511be1d6889c85df0f0ca518580846f0bbc8158237204111ae00c83c288bf1a7c218c54b0092464a204ca491a0a0ad46874301868a0c021fdd12f22aa103c88a43df8b664bfa1ebd0e721d2104478f410f8e16043c3d443d58d8e15321e4c13f09b10c4e87390ed083243ba0f4c39303d21d64140421f843e523a016c38b062600b21d5c80706961f42070c673233a4b7c8c480e1109900b62cb857507161db401643a3a02e3d3c0c08fd6872b409cadc91eb1e2906460c89591083e1054894418b9fce420c0c5904e86e3151c9d9433786821fda197d0c721ae136c7fb431f899a133c80a43138b2e5242147c6d3051e009217fc34b0601064e0c982ff0302063c7f142ff9e02061477442db88764d7a16ac37110d50af62a4937c815f098c06180af086222c209cc261022e0454140820b02710a2629183a2844b0cf49fd42138bde022a0dfc48902ea4b9c91582f3098217441f8416f9b5a05ba09cc2a304d634da07ec7fb09c502f61d080bc81eb26441e7401981fa0ec4005801901ea084c4cf885d0272019c04d871905fe0f141219336827303f41d88019042606fc07a800b010a047c08c847708a21c6409c413b80161c6200cc00b0e321a042c480fd00160214ac18019228204ec8b885a324e104ee20784172246456c4808f50803300642d1923881fb04ec2c480fc83af143c15b856682770ecc07a82250ede47fc0eb813b044909ce3b7920a844b002c04283d5044a19a491483d500161c7c144914104e61c7c8ad948f1086113c4149123081e1a22144c67100360afc23542738a1e0afc23f42578e32221a07ec68101f9078e8d1853483af098446f413b8ede002c90541398a6657a207ec00b0e3e4252055c2b3055e117a042c1e30276078c09c804d0ce6095c6588adb19c2164c0eb808519ca4e7416d8ec519c6213442787a3118a321407e8bd90e36198405540fd83c6013467081390b36068466f84270aea0abc3a58bfd090203f4186880683af078c0268ce10afa15ec0eb408582e605c40f1804d19c232c40ac813904e6337c15e828902ae021215ed1a519610a262c981e3027219cc1d5804d109e21443d1873b290203648fb8365055e1b1c1598bfd13062ec48e68c8484e705cc0b881e3009a04e42cd81a108ea04dc0e984e902361584159842f17620d440dc425783c6166c0e080d903860e640268139056e02ac670869519be2f640ffc6610e35078e0f1831303fe0af424f85cb0a02002c1ce854d0dde39dc3d941ff8a9a002c1ce834f03db4cec8fa41e380160e740f1834f1d2e21348c891f507ae0af20f1c2b70a0103f602680fd03af04e4026813b1d2e21348c880d082770adc09c40d199d251fc66f40ab856e02161578bfc809b509c340804d0c720ec40429181042a359407680f11a9657b409c859b0342034408a80930812224405581d1087612542bc812d023607b4173826d071e39cc1df843328da111c8138d7922210346a13804d0c720ec404291811a9657b406888a1027602ae3368681112221e4055413babda359407880d102f604b40268639076202148c080ed1a9604e42cd81a10af2046c0f682e7071e52b440040d1a84e1a040268639076202148c08d4b027204ec43c866d02a219cc055c1fb1fb101361d880852302359407680f12bda03440b881d1012604ec0a880ab02ae078c0268350815703441d88085230204ec0a88d6501da074404994270d0204e41d5867301b2352caf681ff0d8613d43878137109e022c0eb873901561bb415785a5184104ee08d813a83ff009436382af152e2fd45ef8bfb067a15c2068c139075619cc1d880852302359406c8d4b04ae07fc0f6870f109e214415787a30e76034453f859317ee123c5f34257a84e1a041d891811aca03b40788d4b2bda0684ac1838f077e35d47398257049e422a12bc8a110ba046c0df86d3284e1a042cd908b18f6092c92e94ad08660b9c2bc85b507de095a0ffc6c5055e1b2a0f6c3ab055e3034608954f17c1034660e8c212a9e2f8a042c0d1284e1a0432281390da619cc042908b0c7218ec5de40d1a84e1a043228d6501b2352c09c81ff25ba03445ec95830b8614240eb867329de07b20a0c88705a903460ff92dd284e3594af681710d02191407881591a9604e40a0813703a61424279812126d209cc06882b3150a2eec5d383a3177d09ce15981ed95122ee45d4833503d9050608d81ff25ba509c6b280ed1a9657b409c81a1028216d40efd50525fd050604580ed03a205c434080f101b205040ef95eb007a19a4021838f281a223cabd88ca828304840ab814083ff0ec46b280ed03a219146a595ed0272166c0d08475022604540ff85b70b72046c09d827305120efc04c838d0cd90a2608d864501b20ef41a482890866158427b82b3063e)) (q (ReplayFast.packedGroup 6 0xcc4098425f8b2a0d3a12dd48302f21b4c9c4901c848b05a4098421d843a10d406d847925b909062cb83ad231a4614a6d871129820564361805b092d0876120849f1a3204c209cc597075a04e4388420b8e2e0826a1280da83d7316c674800d149d072e1bf8326837f021451c41b18a8e57720c6c1930115061e40f8187031906ae360808a834715442df417f82fe13740a2852682ff04f41e44163a01a3ffc207900482bb07ec0bf414182b20a2209cc6c7026315340a08cb1027202145a7839f159e036c09892dd12de33020a0c15d197a04e42a68107010a2d3c0a087cb0e2e00b466341418a9a04e40208c3702ba32f4042814082bb153409c8475159e036c2cc92dd0eaa330480f8cc6827304e4658854d02ba331c38b8a2b02c6522415c8c3682c728ac1608bee82bb0e2c515815d2a7a32f20aec15d169e15dc09c8cb114561f2c65f8daf23421dd461b8769237e54245f7415d8a9a166c0e280db159e14b480f8cc082ab14b40e24141969e135465f4139858e28aa098c54d026211d465f8103145504c665e83a1197e47f4338884d10aa4b7c3b487b9003e1e240c18ace82532b6c658878316b5049e0fd93191935036ea418542816b509c00c40b3a3ae20ec8c2856523460faa027c2ef0a3500a603981630052158c25d94a3027a14bc027884d0ec60bf421083d523d1013e0b1856307061da448e81a70abe02dc3308486805301cc0148073009e058c26e83350d8e058c1e591a3109e1ce43098240809f013c0aa832b0e8a0b3436383a7076206842ce80b307a6022c29385930e22213c3d1831d0236056492886712776109437e40b386560b341c186c7074e0ec4039813d016602d48d2870f0e220fac337853703561d9c3cf9420816b04f442784fb05fa0d3a059c13d06560b341c186c7074e468c2c98671109a213c42887690f461cec6be81a706360c7429d80b5016605742a28469058a072a027c0db0a3a01cc0b1851b0d8e0cac1c18029009e20bc29286130b01013e36383a706560b348c2879f009e1e9c387831b0ad6096ca7c40db80e6036c081842081b74ae403980db01ba0fac039802901ba058c1d786a5079501ce2b680730d8e0e9c388884f0e720fd419a8613064103e6130865d11bd03862bb838901c1033e359957a805f008c01740738b260ff202bc43f08c5014e1d287a704b606c2022c4a5011500e61d794f5071e09848f38039008a0a04124823d295a082c150404582360ebca7a8041071e00e49da91e7001a054406580450ba6008c045826106ee04c49fb8011025a01cc0118041032616bc2da87c8808b022ca13866300461be45c6864f25322374088813109da064a01cc11b075e09843d691e729ea0d24735831911aa032c9b9874e801b01041d7800d04c2479c08d80450b7200e41a48e6b0632178c14b4039808a14b402085af0b7200e408d800d23ce09841c78579075e4ed46c582a5004601cc077845706ee52b4a1b8d2d0ac21f941228652808b00348f38261071e15e41d794f5284e01142cc8489297e34b426084bf05f619fc92c805b10f648aa022c5790072046c0068261071e0ebca7a9427008a05e402b93b50406008c1bb943700e652b40298d2d18f612fa039d1e704c20e3c2e2946d1185014ea56805280af00e408d800d23ce09841c783af0692191473588d502ae032c9c280539a5a154a01cc00d23ce09841c7857900820ebca7a811b007216642968489297e34b426084bf02522452022c45700e500e6a13817904c215e408d8057271237341bb8fe108ea16e409c8d2d03260ba40949437097d0036a1380f925ba05e40a080f925ba011499383af001a0d741df8053008a03e413494f5019e047401c836105461dbc33240cfaab20a6414a80d900f64b74369832304d20daca138631019e178c04983490d5a07ac09340cf8a124b740bc86d3271a526c09a84b707f6097c0cf89310ec217ac8c691851b0e033a022c05301f24b74a138179001a09a41b5811f024204240d187e5096e0114a4d85e283470ebca7a83c080a703e496e83af001a09a4a7a942700a6068c96e810907820642029c0f906e215e496e9427075e00341ae83bf04ce014c127810907c2068e0bc814180ae4e247f04053917205e41a48053271a178c010807300d219141f0805725022c5c3c18ba681f311d40a0400d8af201041d794f5284e0aec00684750b7216c408d808b01f24ed40d18193022a0a7c12186c0834715e40bc9193037e19fc92c887a81f3022c178819302f250c407981be801b050496e86d305760ebca7a942701f24ed43568179271a003406481d30bc64e1408f400d8af2048410e845d2162168c00640f985760ebca7a81a3041203e49c2821d03a6284c85842098412362c0e983510041068e96e942702f2010415d83af29ea068ca4d848d06de284c9a589450b5e0d4a15dc3af29ea04d40a0847525ba1b4c01289310d8a17aa153c6c50b8d097e3628ad514ea2b1ca288b0a82830ebc15d4041875e0f141ad942700820504153825f090615ec23a893929a60af42a7817908ba04cc0e944a7a46e48e2241c3af29120aeea7a8668854b0a7c121811e84bf0ebc1e28141054e01041ad942704be0a94104857b08ea24e401094d30a9e5652152c25f075e01041e2835d06b6509c1f883ef284a05e4a4d85e30ede) (q (ReplayFast.packedGroup 6 0xd1c0458339103d04b60d0800b04fe04b44d7413186ca09948e4412980161c5c04f40e7818e039a093c4590241039e9278032812b025400e40cf8296033a072c1790405030624684c68133155c24888bb0041000601e806b013200040f0809a813316e43484001880e173c01e81f304924c9c2cc806b2692506401180c10b7a000407380e50b9e176c35f8098818316dc08e80c081cf15e4244805b0d761302000c00124964f94220925081cb00f40f9870304920262070c01d10e2419206ec3f9003902ce059856681b718e400e40d18d8a0f3a014c0b50051030692380c0811302241a1833f06662b32044c3371e2d0216411883081071794346843080fb020c00e407783220072037c7e50039015e2a9801c80a7164403740418a560076122804119c20224020824500fa28e40298bfd003a07fc03b40538082091403e82c114710076020824500fa28e40818b5b0b26021400e869b00a6079c426919100ae337c06880e30aea109ca1e4057848a010402b8c8502360ecc7358085003a1a6c2808053100607248fb40898082091402b8c8500a6201c6749325008209140f340858082091428080530a5a036a02bc2450082140402980570a1214b456d8ce50b1e1b1406e4057803a1a6c0298041048a01f451c805719d233842c982c117fa19840718cdf0e4a15d421387ae80af1a8c00ec041048a021467486f50a02014c2bc80890342166c06d84890ac2015ca7e8c85003a2b6a02bc4890a5a1acc2a5844701c50076098838300ae14dc1d3801c81bb08c40b28130811309140208128810b021412280410a02014c044815519c902262bb838b00ba04c2042c245008201f451c872508fd014e06d8245008214040298b5b0b36068404286f50afa022409894fd074e009427a84e726be158406c84250a0a3382044c041048a1404042857d00a62d6c2cd807d0b7a071423c4085808209146748041048a338c80f8ada80fb041c122804100a606fc5ad4053808209140d781288083097c020805301b6055415e92dc80a7097c020859b00fa03740708b9300a614c40e28d0525e60214524405381ba01f40708b930e6a02c498c813500a6097c0208d4b1aca57b40b880891a0a4bcc6a78a49181607a421d40898082097c09895ed0b36071427a808881c3097c02095ed0b36022c17881c481bb014c12f80411a960ec403e8af11a1e27144138c11016223548c08c5b05662efa029c25f0082352c33681fb02a20a92020c05301ce037412f80350c0215f438b80e500fa01040fd81512a2e051c31e885f08ea535436f404181ce037412f80e10082049c7318155079d049e029825f0e2e0034340826881cf097c029820b04be014c073803501ca4ff2073c0530272097a06ec04123f2014c072807d01ba07ec15880e70cc2302caa28be081bb041c02980e101ca010406e80e7027a087464840e780fa097c90f82b118a6126c60440dd80a60384072804100fa198406e83ad01ce04f47318c9681cf0ac45f082251819037612f87170dea1664342844300464942029c0e1008201f406e83830c2e04f419e81a70162039c1588c11071e049c62d83af04c2056c14081d904f60b2c170879900a604c2093c0e723f20102073c0e100fa037430b8d7d0aea341caa28d0f067a04f4020825f048a07ac1d4815527f6344206ec0e5008201f412f81271936037450f800d1852324c073815c81bb039403e8c9b024e010412f8c9301ba05766c086c5053a325a070c04101ca2b0407089d702062ba2070c07d2a8a2bac456825f020e003455780e104162bc2072c04101ca05741048af115d65124a58813084130a5402040e584be0b8c072415d808201f412f813104b604d498c82090e2e0572104c20904bd096e06d80410262097c8c986b3053a05763c18af08083097c536807d00822dc45c98b6b02ba0a5c06d815516cd0576a12825a808329b403e825f0e2e01045a1880716d62714593813989360392020c25f0e2e29b403e83831afa04f42ba81a716ce198459380b713da0104072407d84be057415d81391a962d0c12f82bb0272352c53687170ed613ec3b39185100e2dac09f852305de27b403e8b1705da099a177cd4b0e2e0104133c267166904e63b391850271039612f871701c90aee3b3918505de0aec8fd8b6885770a5415d42ef85de097c15d95ed02b2166c3b584fb01b64b7409882fd066a07140428409027e539a177c25f010a540c12f82ef04120bf612f95ed05e314c427a808902610bbe12f859b038a0af6042847885771dc4423825f01162bc41c5944b15d6055406d415d84be1dac27d815d2a960aec01a869b0e721d9c8c28d4b057a0bbca608aec85df057412f876b09f6552c15d8739006a1a6c6a582bd0ece46148c688212332342215eca6d079a2db215dc25f15e2344428b88fb02b20584af68b7082bb1dc4423876704be057438b91d7026246148d18d0c82bb0b5c0ae942504bd0a9643c8fb884bf127c1508321010a149409882a50eea097c93742a585420c840058e7707390a860838028853f1c5c14cc00b00510a5e409838b02621c6414b8b27056a53a44f6883b00724614a324297875a0ad401641558b32055214ac783026109a612290950ce222440208ce084cf46940984245848a04c4198837d293a4782122c245010a0df45b48671062e) (ReplayFast.packedGroup 6 0x195c03885610b721974019845f091a122c3ab80a71a5a131406182810226055c05680b506961e5c07240c385ee3c4a056c4751a5a0074063814d05d202b4030860a815b0b6c1da40a789020e5c017800b01761c2c23a865d08be00cc13080a704ee088c0569269019e0d1a056c5b901e100be00580bb003a11d42408397005e030c32e80f30d6602b42cc859b0b62043c13080a704ee046411180e724d257a2087c5b10b36166400e84751a5a13040878131808e039c11940f3801602ec23a958f005e02b42cc810d2a2e0bec07980f0821b007431e84030aa503ce030818c81df13dc30540c38a9e02b6017800b090201e638185be805f00cc00580bb08ea12041cb86f50b5a195c32e802300e212ac347802f0d7a4cc43ab826105f20a0408980ee80e30bd421980ad023100be24080bb001616e401184751c8a16b400e86f5005e0d94131826505aa029c255868f254204640e1810500e21682017c481072e02ec00585b90046197432b84751c8a16b401986f5005e0bcc06180c702260bd413e81572606158434783df2bf201e44368757040e0bac17f40c389020e5c05d800b0b72008c32b85ad08ea1bd4140811905f221b41f18560805f00740178281044634ac21c402f8046044c17a802f03821584255868f254100be01180c305ea1584255868f09261af400883b5005d00ce00580bb08ea12041cb8035025253d432e83651a5a03cc01980c705ea09f4a7a836706c600d438b8d4b003a022c08685bf0b3205e40c982fb021f0534008923b2bd1043601a8717003a1bd42d6856109561a3cad785310d7a57e418087cc80670e5c05d800b006a04a4a7a836501e6195c01c86810e2e352c23a828102320be40988033276e092c11e808b029a4f3c0c985ad021a14b44369517261a21ca086c6d3044614c4318815281e7045c1e3828081830f8400e40bb8cc2002c05d80f3021a03041a581550e06043c18293810c8d043e07980c1021e09840aa8703021a0e5c1a5800b25ba198404580bb028e0074993864502c234b40a5833b06bd055608680c101e60d2c330808b100e0cec824410f8d02030432280fa8183002c07992dd0cc202ec240809324d2030495e837109820c14359953f021e04c43409327003a0f84092c247119a1432087c00b0176030407983970cc2024c93483050d661abc00e810d021e49e41a383390625030600586610176024c07992dd012204340aa80c1016a056c0bc938d067243c400585af0249030605d80f302c61a041cb8661012649a4048848120fe1c0c0a380c102ae0a041ba80fa82c702ec04880930cc2120400586f504c2098c45b848d05aa166c08280a70239055605d955902aa09840aec68101f5055605d809128da002c0798023021a12041cb86f505020bd40ab848d0ac216bc4038346821b002c07992dd017600e438b803502521a0440386a92ab21d5c1a486d3264e090c31840f38902002c079871708ed03ce005848102aa16f42cc810d01e603ec32e863f0c3e009414782c30bed03ce08680fb072e002c05d8661011612040aa85bd0b32043408792bd01e6556412381790d8214340a781311199043e07d8375048e493c05282a2821b002c05d8155090216f42cc876f021a0244978801d24f20f82086c00b017619843b7810d072e022c0aa8481257a16f42cc80f3021e539404d410f801619840458481257a16f42cc810e81e700ec07941558cc2002c05d84810dea14c42cc815501f61a040ae834b011241220b0c0090022026a0aec0930122008c0ad82f30922548a0adc1570bc604720aac00b0b32198405d8481072e1bd432e864506ea18f404980910bb20bcc0ab88e88297002c38b80bb02aa35540a5803d0755055613e8157060e02441a5414b823a35543754147801616bc01186f5095a12cc18682f5027302b408e4133804619141ba809301220a0445b826505e612ac298412d82a256bc16a91cc824b008c37a8017091a2382087c00b0902170c1b887170982043c09282c3178e398c58d410f824a2ecc67d810f16bd04962918d5c821f0d0c23740f3818e024c01e803f0bba0a0400e93270c8a098414181630d0206140929148817702ec09380950cba34c409380bb01e3182c00e40bb8176047a077c65d072e219417f95f728bd02ee45180ba81db0f5c00e40bb81da03cc077802101e202ec33084810dea195c1798530821354142b040f1817603b4079802300160e5c01c8261016a12042a785990b5e1c2c090815704fa03c413f829b02f204cc3cd825104320a3a078c39706c60b3c08740bb81da03cc077800b007202d4093866109020e5c296810900de197431e85d9086605e405d85af0e16201c25c81388177008c09384810dea12ac25980c1017503b609386610016120437a812d0a5a253c037865d0c7a1764078806d03aa166c07681bb024210cc8e4815681e3049c037865d001604b431e85d90cc21bd40788023028e166c07681c3024210cc1b181570966526a0a3c08b0a5a051a078c00b025a1984045852d01e2051e34090791fc204960928161113104b60938661025a00cc0988147041a0414038808b029e00746c68fe103023bfa0a3c0c3024104c600b8011020904b6330800b09020e5c37a81a11a96166c07680f1024217040ab8131025a0d8c0dd870304fa0c3409583090273))))) (q (q (q (ReplayFast.packedGroup 6 0x20a06fc08b0cc2037ca4481d903fa079c1b989e283cf079c16389c883cf0dfc2cb865f058e02120ecc67113b60b1c56f40df8202037c7c441d5842e27541608a9883970d040e541c5838a075426884db1f2107563948f72838b3e4c7ce84cf1eed070e77d810d1e6d07067a7814b1e5906fe0a58efa83770a4401241b1a22a44bc0898f40834f02a40d341ada0ee053482c41ab83563bec781810f1df902ce0598314835706ac82e811320d506ae096814d20ad069e22284328333166492841938362358209dc13b08f90646993894f023d061e2d684aa82df061c1d681911b9e05ba0c3c1870aee0e2c0c8876d15bd064604580cb08ea00e408e80d90c9a46220c3c08b0196165c1db849d157a072c1918287011105be0008ae723ae51ac41d8ae1230a05bc2968ae32982470453580b5155905be045800115ce229c09b816f14d505f60be8b29030e2d7c0c981911705064e539818716be064c5a986c7066a0094a518b47068a036c148904c82fb05f44f982ad030e2d7c2948b39075e0664a7a8b8283470e9c45e4193963605f416289f2832305f44f985290e2e522415c8b3882fb06445a38b53059a0e9c0c98b8302fa2ca41c080a129be0cac363879d0f461ce418e82e5298a0614539419382fa2ca40c38b5f01aa0abc59c417d8a5200040be8b5f00722ce45c1857703222d1c1c28b52832306440c98b8303462d7c9da8b53167246944269191055e2ca42bb84fe834705f40c9c1910a52064c0c38b5e83271c5c6e341919636064c5af8191170603541598b3883230644594819996a607b45bc419384ea0646294800103222ce401c817d16bd06461598b1a830f09d40be8001058e27ca0becb8307420afc59482c3163608045a98e7f06460c940588287168d05c6005846a82c704c406e81ac82b7056c8359081021a41720adc15b024a052c82b415ba0d2043c82d41578af219aa0aac5490345054e06d9080829f066488140bd8b1e1b1405e401d883600720a6c41d0039052e20c801c8103020400e41478a3e0072099c515003904c6289801c825b105c00e412b882a0072092c4130039044e208801c821f103c00e410d881a0072053c41f003901fe053807e81e70cc4a4e40ef818e0d42073c1a91485039627c869281c717f4944404d809a006206ac2e30015000e1c58002819f198418640c3a64e573404a40118022221205dc4710a7e11b2056c5210039029e18f901109b6459204cc0d51ae5024e130838f075e0dda03fd0072266134489d404580fe0072019c27d0ccd00be1a084a280030e5c37a800b090202ec23a8033005e045c08a8045264e01ac20385990bb20bcc04985bf0002167c140870304c60b5445b804709ee00ec1f3834d0355024e00580bb005e011420385cf0bb64c9c0358117004611d424083970dea16e4275852d0e16099435e9243239a026a022c6f5072e120400580bb08ea00bc02285b90e16195c43184750b5a045c09985b901c1011e049809100410116017800b017611d4431801d0116011404886450131011601780450076026c00580bb08ea00bc0458863008e045400e80a704c21a040928098814f002c05d802f072e045c23a8863011600741408375013314ac44f4047805e011401d80bb022e002c23a84810dea166402394e5025a026a023c00b017600bc24085990b7e11d443187030a95011600580bb005e0e5c23a8863022a045c019801d0116011429580cf01c61a0400a9082808b002c05d8475011600bc1cb8863022a045c00e80450a56033a022c0c3001602ec0178481008e1664022839708ea045408b86f501c6029c05680930122092404c82d50501038e00580bb005e12040238599022a11d437a80e28187002c05d8475011600bc24080470b320e5c4318115022e007437a8521019e030c071c1ef2596195c17940cf803a47dc1b2828106ea227a061c00b017600bc23a808b003a148443180a72ab2227a053c00b017611d4045802f0902011c2cc85bf022e008c08a80330dea1b0403380c301261f3c04c80a709fa4f841da827e8187002c05d8475005e218c019801d011219141af40ad85860adc5ce4047808e002c24080ad0b7e166c0bc40ad808e00bc00580bb0b62008c23a925f002e04bc18640a785aa04bc45b4047801602ec23a808b005e007436095590c7214ac8404045801602ec017847510c612040228703098901162df8901272900be022802f008e162c91495cd044e0a3a023c00b017611d4017804700e23fd407840798bc60a8a038c17d0115011e022802f001602ec23a8481072e1bd42dc85ad0e16195c01180710ac212ac34792a1092604ac0c3808a808b00bc00580bb08ea12041cb86f50b3201142dc852d0e16022c32b802305e601c41ef8187247e053c063813105020d944d740458016166405d847509020114244807901c50116240800b017611d4ac78599003a1bd4022801700220bcc42c85d10bb2229431e8552808b002c2cc84810b7e00bc00580bb08ea0e5c045804502fa053c06380470e061fe2017c00b017611d424083970dea00bc38586570cba16c401180710ac2029cac785b908ea02b406785b1003a022c072814f0186031c098828106ca03bc0e140e5803a03bc0c940cfaaf20432056c12b025e0632053c00b01760e5c240802f0e1616c401186f508ea) (ReplayFast.packedGroup 6 0x2c25885110b060e7c100404b80960a84027c00b04ad012e1d78569056611941a28168802703a43228013049e06a2014c019056608742b440138c8a004c02581a903a202ac1a2812903ae0064150800b0052013c73b94a30eea158c0db823280530a8403980290976022c26e94ab089e024a0ebc2a10016075a055c0ab0461075e21680190542002c1e1834503c502ae0eb80ab055e0d1427794a30ae508c6150800b08c20d1405941d78542002c24c82af0acd004e0e882a10016075c0d481d106460064a47883b230a004c1f2919d0a31004e00c80130401078e26b852f1a3212c20e8c5f90542002c0e8944f0cca1944a7b801a83a30a84005936b003506a600d81698542002ca76404b8542002c38c804a81f3188436a401b82d2006c99280f88037006c1e9816906fe00641184171800a4dfa0b4c2a1001601cc0b881a902d214ba0cdc0cd024700fc0cd40198542006403940f9aa42078a02ac001147e33cc0e8866119da2b84679857500aa32246be8767230a468c65a405599e6000451f843d18960ecc02a82d1196a048c06c80f884770b0451f41c1a2a6444c0a5914a82f7029c00e9120827b07047a440839d3a3a840538d4880bb48e408c871b000256fa016c05d027a0e2ca74883b230a020c01689f08107020c1e78b8b145d020e03995ed02b2022c51782890106295a09ec38b29d2210c41487dd10761f842ba84270ce2164ca548689021e11a2016c3ad00590176516805d13de165c3638b9910a61dec937808a80bb28b402e8a2101160ca4166823b147604f40398d4b28f6295202ec23b147601cc516838d0116352c52a857707163594af6806d02b2166c0d0828914a615e402e83cf091214b49ab405d8af2132c02e817b0d3612340a4950b2496131a11dc37d145a03cc52841c7a01213448a241b3a9ca4cf20d1c671228102e605c8a0306fa281c0798a0082830df432f40b981720f3c0a08a0d03460e44a7980728283071c504814113ca28040d994ae828301ccaf68a01028227320e3c07301720f3c0e389e5010715e429692bd0236020c23c41c7853a01ca0d1c0730b320d9c1b48399075e0ec44fe89e51402165c36381a30e2e1c44506884d2322512450485790a5a12242b08425038e281a0d1c073284a28240a383b113ca0ebc4fe919d109a46440d194491419068e1d889e5075e27f48ce884f0e72280403980350d36177c4e640b981722794a6088530ef620844e640b98476280c4e683b1017227fc8c089f70346280211dc991139902e605c8383047628342bb805d140108ee0398d4b140236e44f240b980e61a6c3518035141902de05c80b7182508ce1d28d9c8453019c1144231803610842ae83d0843b15943c1856a8387070c88f821d1e9108be2bc84b7095212d4acd40338c0a00ca114c579012e217429688b4844f082482c420384063cf210bc2171e2902ee05d9116844b177493f41c3838604ac00e910a843b044c89c421980c60ffa10bd0c302264312101c203222104ee2dc813a841b08347978f15275e3cf2106c113040619f4862420b8b6e1b22104ceff0226419a103c0cd0b72056a0edc5cf03b6003c91c4203822644aa0ffcff11de6086c7fc41fda25a3cfc089911283f7446c883812b1e5107ce18881ef8e06501a0f5cf0720ca044c8394037a04e522c01b8f2283d308bc0a887fd1f85079e0968efe83b717441f4843283b3036c84841ad835a3bfa0dfcf01024a3bf20ced14f222e00747a141859e0606fc780417fa342108a005c00b00e5058e022819c828743bc873810f21d104d600c81630a3a002c09a8335074e1b1c06d80190286213442787690e724c640c286f082c700640058135071615dc0af876d084104d61e1815f0a5d04a614c866d02fe05442c28fb8819b419c82c810f20ed02ee7a181132261024e244857f0aee1a8c8eb832b294a210409a87390982036c1144053a37e2aca026c029009a014c57e95ed14e208ec56940538052024c02981d9009a57b416081da80a7024c01486710176466c426884f232247bc1578053019a00348fa8b0b15b2138458340cda3ea2aea029c029011611d401a871701aa04a434d85c3156e0c8c2848052817700a4045847501260134af68a75019a29e401a871701aa04a434d85c301762992066c1ed14d1024e014804d2bda022c04980cd14c6198401c8a790f024d32066c08b0ce2466c426919102c62a8c330948f161502ee19180cc812700a402695ed0116024c330808f0176076e0b189c8817700a402695ed011619840478671020629e49928804812727340818a62805312ec049857309860f4c2c680290ad2097448482ab0b0211941d8918107b61372014c4bb09862e2c42791ef0052161c06e813109c5024e04580930cc212c2049c4c309764c945c5404d809a130c05d83d2809b024c57e804d03b3023c1e78d4b020629d2049c04d0176276c0bc81a10762166c97d82c1153e076441d918503b635d408d809283b7470455941d99a96523c580404d809a05e20e8c10302f902ee09880dd00c205640e8817903b614cc6a58d650b720364338912b0176496c3f181d9225d076e02681db08fa352c6b280d90ce244d405d925b0fc644dc0ecd191291e0cb20e8c0dd00c241ca041cd651a96166c0d092dd0a5a4944217844103a257841ab867f0616)) (q (ReplayFast.packedGroup 6 0x5032021c00712f2008c0ef40198036005c010829f04d649149388669076e04ec08381db003200e406380ef00ba00f41078043204e37c4025910f05923db2010c01b002e101400b813b00360014003805f10c6033432095592092008419c405f84124164ac7817f10b9006600d8017027601440ab92450031012e867828b22a1010e02186870095017600080390525006e00d8017036e032c09d811b00ba02bc032807f0bf2480c8e5864124e21914311826d04d6085402f87030e0e02940d88203042e07f436e80ed0496432401bc0370bea409a052d24b24d211649278d2480ff01fc0454065815e218c00d805d040e019432092710c8a093413580a50e0e493c6e140af8036005c09d8fe1015e218c06685f92406472c93886450c46556401288cd07b2517c1879048815f082477f905927be3ec40c0808a80ff01bc9ef958f24d207342548007021101c617a81392a0901760ab801b002e04ec0ed80cc8037005c09d8277002e155409d805d0be21aac99395cd0d8a006a02ec017027605fcac7805d00d6100493881ac80bb005c0bf958f09ca06dc09d9247247209ac3ff8dfd035a502c06740438d0e444200bc07100860a7c1359271002e0174203809480bb11e400b8043053e09ac93886690daa101c128818e802f010c14f826b24e219a41c7947900e2015c13d818f00461b4402e8039022a022c96880af008e005c281807f1132010406d916080ff01fc0a781330d0e082a02ec04300e20a7c135927103dd010e038804324e2095431080728087030c02181f100e2017404a941902e1017602e8478818707c402e8479018507c602e807103df11e413d405d80e201440ab805d080e081a02ec15700a201c402b830b00b901c6925958f1fea49a4301845910c601c40c68009000a07c40f78023283e07ca0f8c29f077a503433441efab1e05d40f8826503dd01c67fa886300e108b6116818484ab055c23c41f381aa04ec059831103e64d5a128c30b2452095408c418f831e022c1288478831f022c14b864502763c0c840818f045a3fd47da425182760a5c0df864500a20c2c08c8459008209440c242978c8a04ec431847900a2101c0ad414f829e0a5c26684cf20050a5e2268ffc851b061411680a704a30534128422da102007482e41bf837e029c0969068802f02cc00b812f2a0a002a0edc12324d107061168e171e1d00861c9828d0136521401041718382022c020914d0db2451a0abc05124e1020e0418171248d020e14b86ab023612240e88175010615840ed83f1017e00140ab4297a4c20fb431283ef0b9e0b6403b4295868228fa147c1d102ea22d2144c5f102690a1e047866105a5030e0f186ab01850a0e0898f46850344d40fd801d1e6908060f18201091211e412cc44104b1055e0ba81570106001c3eb41a5812606948ee427f83a249c414884f084fb49c4148887480e701cc83a427b840e04d213bc0510da9082e8b0810f2269002e105800a845308a40054207840e002a117c22f0015061e0c3800a84eb577c00541938326002a0abc157001506660cc800a848309040054273a42e002a0aac155001500e601c800a801b003400542699a96002a133d4d3001509961b8800a84c70a74005425fa97e002a09bc137001509763aa800a84b7126c00542598e5a002a12bc6b100150946324800a848b17fc005405b80b6002a121c685001508fe2f2800a847b24e40054233abda002a01ac035001508c6afc800a843b35940054201a84a002a0f8d2d3001507b69af800a83c74b7400541d7a57a002a0e8c599001506de2d7800a835316b4005417f8a5a002a0bac579001505be2cd800a82d311d400541358b86002a094c5c1001504962df800a81e716f400540e78b76002a06ac5b70015032e2da800a816b16cc00540b38b62002a055c57d0015024e2bd800a80e7419c086905880b3419c092907680a31ffc000826a8053002c01480b500b201440398a7115be05bc055407380a2016401480b50ce20e2c2bb8de5291e35fc53540518016016437d802900a2022c23a803904e603ea02cc00b00520144045847500b2035407d8ad923fe036c36391bb22a9016601480b500e601640008a7880e7002c045847500a201cc0498adf0ce22b3406d86c722a248248aa409386fa024c055c2bf153d024e15f80f3152d01ce2cb80290116041c00080cb04c22c04073867106fa197c1618a91239a2b641928aca80c70df418b40518016472c045847520f249c414886450c1a18843118025042a419c81c806325fa19c411f8792809f0144a59404b821e44aa014c00b0c9a1a04045847520f1006e88a8f41029a455200cc12300dd003e00585990c5a18bc283400b80360a84007809300164daa007c2a10016003c059878700320a84005817f0785004e0099238801f006c007804a802701ac0f8400f801e05640278019005211841818436801f003c049839300260a8403981e104b20d1487a80468097013c025400f809e0064007801702ea012e340858900960a8400580730e3204d480d404f80360a84027409381560064049847281570a84039804b026a002c2cb83ad036a1dd43bd919110a6523c8cc842281270064150800b078614740f683d0809f0ebc027404b80320a8400584b10b02024c02584dd23ae20ec8c2919907a5024e00c85810542) (q (ReplayFast.packedGroup 6 0xa6000809c804748a40b3821500460aa42ea402382ce008c10a9229069608aa011c06b02ce018401b84e5080a155410a802303a248a41198095000208f411583bb077a0a7c36a811b010e00a4200956f034a01f408284a706d60d241849347038207e470b86d91e15025601b81672452085404e8395245204ec0514037842a001c04e806b02ce018404a81d1012600da030d229042a4c9ca2e806101f2020400380a9092d03e610a8081009a4c9c91480411e1102a60548f0901f213440a580a71e5501ae10a931f042a01ac914844f021a433c1108896821b08e444b406b80d600fc04d41098082058a050cacb02a2123c3368fb90212289c15c80a0821300045658151091e3ec2050cc83159604243c180a082132b2c19a8c33075e32a4291823302a2123c7d981592bea0de47d8813b0789041e36281ba81f33c240ff84d11e9a437410d90ba81330a4404c40ef838e44e2076c22702ce06b2074c09301e5038693891cb0c4653da010c1bf1e06008484040dd8e36049205ec09304cd000e0018afd19ea072c690400381ba02f453880031601037656f8e6316b902f61a08e63017a0dfc5bf40d9800e11e2015c03f012e01a404e825324964f9406785f1011e1984403802a81ab000423c401989220062068c625019f05fc1474083812a020c03b40a5891209fc05240cb800241fa063c341066a2fb2061c33903d1000e2bb838b0b221b141d68dad23e653046c0884d10a61da4397877b000606d2054cf090152029c0ff40bfa0ce079c83b40b59a8e07d40f6400b9a82002a059c24704de0a8a057c0dd034502a67788eed02963bca052c17f00b902260bc84d301a2084480c4081804614c203ac07526d2049a03ac4050199008e03a817f0112008c01280d1008a02043628a8c8047008c03a809d02fe42ac2aa81aa8047036c0118645027641da044c0750c8a027406d8f028047008c0bf8075011212dc322804d013a036c1d18645013a0184046402383520f74052802310d10226044834b0151022604483dd0352384c43440a9811608bc36740a580ea11e2044c34b011243c2046d157226204b47a1407f869602240a1407580020234052807f005e047408d8023089201d2052c02300fe000408d808d0c8a02940cd8072814b00bc0008111089201ba046c00102fe0642043c001023e0474035935080ff000400b907e80eb000432280cc80e70004379402f800200ba032c0010199002e05a81a927be12dc220800b009256ba02cd1a706d900be0db907e802744948a281131ea5001e0178065264e001c00080590025001e8e58007005e4e0409b806500e635a401f800901c600a4aac818b00ea226400680790292010440e4075805e001c1489381026e01940398d69005e0194425809880e700bc00380e3270201cc2a7934b2ab2000422d813523561c0c32285a3117e19fa039c007005e097c9c04065805e001c0e8806504be1892032c00103c5012e8a78f43025644c2017c001024e001a009c00120e9001e0038075000209ec0098f97228e500c0254013805e01d40098001221a019403985d90c42187c893914d229e0dd4aac902721da1b74afd914b04da1c0ca464073a4e201960008075005e09ec2038001228e189c025c687229100be06c802e803b1e34924842a80270364009804b00020074861814b021a433c9a490c4803b430c00e8f1480970004017804b245209ea025c001271e0022009c001107e004a017c001023d004e000827b01d24332004c0692705001e00080f900e500060b4800100a2004a000c001120201fc0b4805124e20382000c16902ae00bc08c8001000e002402b4001800200bc0b4801304460d642ec83e30095002600380650001001e301816907e2001ca828169017e000401783f1000a021c0468009009605a40c6800102ea05dc0b78017024902360ba81a90952002a000c16900a249c40008169002e4242000c169014a0fb400b80510002004c34380a8800305a49b980010119029603f80a521221a1c3b7807f0b9e0c4400980a9a246043c8a040a58b9e49c203fc169002d01d6020802880e304ec0704013805e004a032c02f02fe088c00dc13b0035012e0e881750912002a017c02f0352116408b81d10096573405981c2809700bc05981a9009501760c2822d029a029c82d402f805e02d406a8459022e017402fc1670385017605a80d50097116408b8033827a05ec8b3814d223d00be01981a70bb2012c09d927108b2045c848802f1e0d012e0d385d9022e1164025927100ad012e0aa81a70bb217440b4811701521164452840300ea5434901828c80870a040fd810d050500de1468124803741cc00d810f025a3cb2019c03302d2055a019c16900a2116408b8033080606aa019c169002e0494019855b0ab2116408b8231035500ce011800a805f0534832400b801615841ee8124804304ac835401b9e9e044c8904019891a14c200bc11b002e04ec06581b700360064934802100a2055c011924500de01c42b092ff025e497a010c01b002e101400c801b002e49fc934813b00de472c32092710c8a188c13685d904d6085414f870303fa00843c69249006e00cc12581e12afa03b4017808a8043085c101820d0cfa3c8a00cc01b002e032c09d811b00420a7c334826b071e49c49228019008601bc925860308b2) (ReplayFast.packedGroup 6 0x2c00980d504b9004e015800f002e00740bf800509e613d400080db0016003c04580290c8a498401683350d8e43fc127801280530004005800f22ee1b1c016401d8032003c045803f024a01042a3827f01b6459a005c00100520004005801d007228c2005c001001e022c005817f01e9002e000800f011603d40008489001e033c13f800a803b00041db801d092e00c4007808b02fe122406d804104fe459c01fc00f002d00c60008039001e022c37787b1230a0dea00ec00f0116059428b839b06820b74ac38031292e00740ee8541090a0d540e786350c6e214415b86872ac2192c0ca4039801e084a01bc001299900ce00c80e8801f0064019800f076e024c06e8001001e0afc33080b880670004019800f076e00e401b829514ae0b7c03140398002003c1db89db0ce2164c0428140806f17bc007403382fe00aa007c001001e00a651e86710b2628a41d38713109e1ce400089d5008200ca007c0390056036c01b8005053e00a4012805b001d00a600082911fca00a43389209211500de00c800102b24b9c01f86c7004a0a4427a840b006e08a4010403f800227ac2338a2e806f0a44460840b07e600da01cc001034208cc13482050072036c0078025052213d4072840b0182424412c8036801f000400786c7146e407c4e9403b8032068497f82e680730064000822902fe08040524033800228a404280db037900be9878202805700041024027868e030a011c3dd030d007607e94d080330744011801d009a05bc00c8b7b0f06334200cc00103a2008c1e7808f02de150c2e3877900320b0433086ca80470744382401d8002074401340198d8a1722008d23d0ac1003e00086c7146100360e880f7039206e4395400b800211e40414009800212240bf80450082036c067827f1e89001e39f8218800300040048007001a02449ba924701f500260058001035a001c0008791023d001e007927100a2001c00792710c46472c006821500160004090903911fe41648338f5d049a35b400e9026800f001c007809324e20034005800900020314064811b01da0244023932b0032112c2b0400f80160192006c645019600040058207010e500c07d400b801600040ed400b800e002c004811b0002048c2ad804e8017046c0758009805e001a002c1d9019600147f5800900160274127800c801741fc0658005013a093c04f800b035202d404e824f013e037c02b400b8116024c092816f00150026002800901960274127803b26b607b404f800b81be0752004c00501960274127824d0076114c9ad80090016027c82a906520e6410c7c490312bf60b04411400da0aa060c7de400b81960034002800b262a00fc04e84df012e4d6c034800f049e00ac011801127be02f49b0402b800a00fc9ad809709be002c984860703260fc423d83cf050e042a011c02321663f348658f95228600ac89e402380463e6c7e890d122ba409c015c0591acd008e8ba8f9f21be42f47eb836d0c364efa007c005007e025c034809d001a002c007824301c6094a007c00f000a003400593151fd6409c00892ef0a62125406b8fd101fe4572008c00b0269003e002803f012e137c005800f01a24f7c011400f8016024c1338005007e025c26f800b00224d8423d400d800a003c006402388f60042007c24901390036002809d049a00ac26f800b08f64bbca0990f080172404002cfeb000a003c00081a90066173c011800b106e09e4045800d01b64244aa681670522188c024864d0ce2351c4ed80df007101267ed90e3228245e43af8f508047008c848816703d5008e002800f0a12008c7834033a4e20762011c14d04ad003e002800f0c6602340118f43029a445c2aa915f0db208d48ae4023801e18cc0468005023618ac7a1814d222e3ac48af88d90b9e176c25a86b70a620fb4055844709d5003e7a180051fd6455c01193131fa21284045806b22620a448af92d90c46003c3af90d08047059c05d4005800a012c0ce8023229e455c0538f42804757340e8824301ce024c9304005800a00cc22780d8800b001c00283f70386017c14291a900924c3c13a80230266018202fc005000e01bc13e805f00c30184148916e80df00140038feb099e09f402fc04d092d00160038feb000a017c79b818904fa013424b829101dd017e0b5805e800b017c00292472271017e02f844f26fd01ae92395cd000a090c987406189b613348094057813a472c05981f6805b00b451b403d800e027401b824f048e00f48e58057075e55a202bc03d006e0184003809d048e09341128ef5000e013423c80570511018601e803723960134003809d048e0934112826f0166015c04783cf0cc21d0a02bc03723960a440038133029e1df40e28089065e1b1416095fb226d00f60038037044a026424b40398e022a7a01bc0cd00e2056a008c5f1011e004440394e48047125c01a808e80374c449808218801b4f14006801b0046015c22780768037003401193c5006e006c0374037889e003a014c9db145e057c4f8400fa78a003401180be801b0854014800d278a0572006d315001a003c01f82150c8a01cc1a58429046d0036007803f042a4c5400683f301361dbc419400f842a1914014809d02c2001c03a8081006e01a40e982730aae003c9134037842a02740118645005205846f8803d00f217b404e803900fd)))) (q (q (ReplayFast.packedGroup 5 0x401a829f00f2019470980d50886008a003c0070006005400b800f00a10076022819e802f2a7c80f8c20802b306c0278d1c801f1dc4423800f0716512c8fa8c1a801f00e4610400780020a7c0028159000e222c3b340078006536c3bb84fb000e00e460d40078136014454f4001800600040038029035e000c0008015002e113c007801d264e00f200ec01d0006000400a8017023609f4010401d835e000c0008015002e113c0078067006d00560158007812602ac3344001800606bc0038001007e023400a4001812600b422780db000a4244202800103d5001e09d801d0996012c3228167239649c410a90670c4640e447f80068097036c83b401d8276000c037809506fa38c404240159ece3d740458045008204ec7af8f0100c62202001c003011600541db839f06fa0d04030896f0772345404187b0802b012c001808b035e1e0c0298681002a0a7c84a86731875005600a801c80a7000c04587830096096c659404b8006022c02d8ceb00ba33e2001c00300a6012c09d809d00e205fc04f8045006233cc09f8eff01223ec204fc03115bd0276001804b0276014c04a837d02da38c45694095899606bc56f80451b4e025477f404b8006014c4d3809d0043054c0498029008204c40a38071013e003c010845108822bec0cc8359009634d204fc08f15f50276001864523960a440b392710c4602740208131028e01c411f8afa813b009410a908320d240ec33986c5000d014e330805300b7028c04e40539602016c02940038cc2027c001803119f1000e330809f035e021c1c58597035e407c0018263000a33cc0ac84bc813f19840d78087013e028e8df878319a9015e0ac8056813f06bc0438661013b016c6358e63203e319c1318c648137011409f80ad032d0266aac809e81130224600400b89ee00640dc40098012002a02bc109001500060008056812f00044bc40958002089200cc0190349024600081b2811f0004067408d816e002a044c0010475021e00080de810b00040ea408380020902022c04500150206081800a80ff0004137407d800207d203cc01904b901de000929680eb0004a1f407380023492038c0010be101be000849680d700040474069800221f2032c0190489018e0008d5680c330b4005405faafa002a02ec2b50015016e8fc800a80b3000400c8dbe80a327ec005404f9b2e002a025cdb5001501267cc800a808f000404e403f8002034a01cc2c1001500c6163800a805b0064094402b80320492014c01901e5004600080190d06004200ec00100160404340886f1f09004e00c809301e6046c010805d09ee4f8a007c0f102ce0172005c019001e) (ReplayFast.packedGroup 4 0x4ed402c4003802a000c047854300020a9a001c003002e0a7c02080030132001a00bc001008200540be801d0122005c191800724e20dd4ab78307203e2d2a00bc01d0122000400a817d008e010403d8003027e271c00b838b070e1d8c0508b2f0ed20d1441380b1117d00760008091002a05f416b833d028a1a9c3368fc32ab2036c7ea401580060874020807d000e00261d880e12ab2558a001c00300de145c0038003020e01ba001c045003a000c06a8efe8007002400e8091003e04fc00480030062005200fc0d51f6100460368010803b0104022801d001f003c783401d801200740018091003e472caac8031007200545ff813f0ce2031c7e0401f8082001a00ec6610007000c000802116ca007402080450e36001c0028f070c8a059c1489271003e01a40b99559047e55bc03b88bf004d008680f8041000e472c148802100121c6c138944519690086022871b003f001404b8f06803b000c00e801f009e0104004800700de059c8e58bff0e3602ba00fc0030072301a00ec0390006300480f8c0680070d0400f87b509f61c6c001401780820072000c0810001005602a8088801f3bfc09d8f00800f036c84880db210204ec025400380ae0012000c0010006001c58040038006003c0008007800e0024731806a801f013c54f4001800e)) (q (ReplayFast.packedGroup 3 0x1fc0bf800f02ce472c017400f80161424003400d8006000410e800b001a04ec043800e801b08740058509001a004c8e580068027000c00083af043a4894007c03914c50036001800114e21a040248a6480170004001800b043a005a005c003009a007404582330236024c0eb800d0d0201cc326807d0016113c021400d803a03dc0068003003a0ec411981a1011601348c08015008e004a006c003001e0074026800d003e09a401c8003154e2a5c54f95471529007e001808b071e235413081e4803b000c000801781b629c40328a790ce2087a007c0030116115400180330115000e02280410006003a00ac3b10c8a) (q (ReplayFast.packedGroup 2 0x19c400d40018006013404580930016000411983b1023613a401d801900b2001c00780090896017a003c00b0a1204ec00380030002022c026800b023608cc27480190762016493891cb286a188c8ed400180060034026800b0116024c08d8001027600142748010800300040018a710ce2003403a804d0016) (ReplayFast.packedGroup 1 0x10006022a000c001000600143308084800b000406d80930e3600ac0029091080a19141489271239641cc10a80250c46425436286c72086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33012 : (runProg 6 (evenMask 217) (s33012,get4 s33012 0) p33012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h100 h103 h118 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,Z7355,(R u1 Z3 1)⟩,⟨Z962,(R Z4801 u91 91),Z962,Z962⟩,⟨Z1811,Z5457,Z1811,Z1811⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6322 u16 16) u80 80),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z160,Z4028,(R (R Z7468 u16 16) u80 80),Z160⟩,⟨(R Z1142 u88 88),(R (R Z4940 u76 76) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,(R Z5593 u91 91),Z2083,Z2083⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6568 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4276 u100 100),(R Z7733 u40 40),(R Z350 u103 103)⟩,⟨Z1354,(R (R Z5034 u76 76) u103 103),Z1354,Z1354⟩,⟨Z2238,Z5741,Z2238,Z2238⟩,⟨(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R Z6786 u16 16) u80 80),(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩⟩,⟨⟨Z567,Z4531,Z567,Z567⟩,⟨(R u29 Z1505 29),Z5293,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6086,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,(R (R Z7075 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R (R Z7400 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),Z4829,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1839 u40 40),(R Z5486 u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2604 113),Z6386,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4070 u76 76),Z7495,(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R Z4959 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,(R Z5626 u103 103),Z2157,Z2157⟩,⟨(R u60 Z2958 60),(R Z6606 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4352,(R Z7758 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1385,Z5209,Z1385,Z1385⟩,⟨Z2257,(R Z5826 u103 103),Z2257,Z2257⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6839,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4590 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5341,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6146,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3574,Z7168,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R (R Z7421 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1019,Z4853,Z1019,Z1019⟩,⟨Z1951,(R Z5527 u91 91),Z1951,Z1951⟩,⟨(R (R Z2677 u100 100) u120 120),Z6442,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z270,(R Z4104 u76 76),Z7586,Z270⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z4981 u76 76) u100 100),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2184,(R (R Z5665 u91 91) u100 100),Z2184,Z2184⟩,⟨(R Z2998 u124 124),Z6662,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z475,Z4402,(R Z7793 u64 64),Z475⟩,⟨(R u60 Z1432 60),Z5236,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2306 45),Z5990,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3341,(R Z6861 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R Z772 u80 80),Z4675,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u88 88),Z5384,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2485 u80 80),Z6208,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3635,Z7244,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R (R Z7450 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R Z4921 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1993,Z5553,Z1993,Z1993⟩,⟨(R u118 Z2780 118),(R Z6532 u64 64),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z314,(R Z4223 u103 103),Z7628,Z314⟩,⟨Z1328,(R Z5005 u76 76),Z1328,Z1328⟩,⟨Z2212,(R (R Z5709 u100 100) u103 103),Z2212,Z2212⟩,⟨(R u60 Z3061 60),(R (R Z6733 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z519,(R (R Z4482 u91 91) u103 103),Z7819,Z519⟩,⟨(R u93 Z1488 93),Z5262,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R Z6028 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,(R (R Z6940 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z920,(R Z4746 u76 76),Z920,Z920⟩,⟨Z1734,(R Z5433 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7369 u64 64),(R u65 Z21 65)⟩,⟨Z981,Z4806,Z981,Z981⟩,⟨(R Z1815 u100 100),(R Z5464 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2557 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z164,Z4042,(R (R (R Z7473 u16 16) u64 64) u80 80),Z164⟩,⟨(R u24 Z1154 24),(R (R Z4944 u76 76) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u54 54) 56) u64 64),Z6576,(R (R u56 (R (R Z2861 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z354,Z4318,Z7739,Z354⟩,⟨Z1358,(R Z5042 u76 76),Z1358,Z1358⟩,⟨Z2242,(R (R Z5762 u100 100) u103 103),Z2242,Z2242⟩,⟨(R u118 Z3201 118),Z6799,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z574,(R Z4555 u100 100),Z574,Z574⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6096,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R (R Z7404 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,(R Z4838 u91 91),Z999,Z999⟩,⟨(R u45 Z1879 45),(R Z5511 u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),Z6410,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4078 u76 76),(R Z7500 u64 64),(R u65 Z227 65)⟩,⟨Z1200,(R Z4966 u76 76),Z1200,Z1200⟩,⟨Z2164,Z5636,Z2164,Z2164⟩,⟨Z2978,(R Z6618 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R Z4374 u91 91),(R Z7770 u40 40),(R u65 Z440 65)⟩,⟨Z1416,Z5215,Z1416,Z1416⟩,⟨(R u60 Z2261 60),Z5855,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3319,Z6844,Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4604,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5355 u91 91) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6158,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3591,(R (R Z7189 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z70 65)⟩,⟨Z1029,(R Z4861 u100 100),Z1029,Z1029⟩,⟨Z1957,(R Z5534 u103 103),Z1957,Z1957⟩,⟨Z2681,Z6494,Z2681,Z2681⟩⟩,⟨⟨Z286,Z4190,Z7599,Z286⟩,⟨(R u24 Z1222 24),(R Z4986 u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2188,(R (R Z5672 u91 91) u103 103),Z2188,Z2188⟩,⟨(R u60 Z3009 60),(R Z6672 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z495,Z4416,(R Z7799 u40 40),Z495⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z5242,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5998 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R Z6868 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5398,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),Z6228,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3644,(R Z7257 u40 40),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R (R Z7454 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z4925 u76 76) u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u40 40),(R Z5561 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R u118 Z2784 118) u120 120),(R Z6540 u40 40),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨Z321,Z4230,(R Z7697 u40 40),Z321⟩,⟨Z1336,(R (R (R Z5013 u76 76) u100 100) u103 103),Z1336,Z1336⟩,⟨Z2219,(R Z5715 u100 100),Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z525,(R Z4490 u91 91),Z7828,Z525⟩,⟨(R u93 Z1492 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R Z6951 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z926,Z4771,Z926,Z926⟩,⟨Z1755,Z5438,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3706,(R (R Z7305 u16 16) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7377,(R u65 Z25 65)⟩,⟨(R Z986 u91 91),(R Z4814 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1822,(R Z5471 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z173,(R Z4056 u76 76),(R (R (R Z7478 u16 16) u64 64) u80 80),Z173⟩,⟨Z1161,(R Z4950 u76 76),Z1161,Z1161⟩,⟨(R u109 Z2122 109),(R Z5608 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R Z4331 u100 100),(R Z7744 u40 40),Z380⟩,⟨Z1374,Z5194,Z1374,Z1374⟩,⟨Z2249,(R Z5777 u100 100),Z2249,Z2249⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6805 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z581,(R Z4564 u100 100),Z581,Z581⟩,⟨(R u93 Z1530 93),(R Z5317 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3503,Z7138,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z1003,(R Z4842 u91 91),Z1003,Z1003⟩,⟨(R u109 Z1917 109),Z5516,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2626,(R Z6418 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z247,(R (R Z4084 u76 76) u100 100),Z7537,Z247⟩,⟨(R u24 Z1207 24),(R Z4970 u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2174,(R (R Z5653 u91 91) u100 100),Z2174,Z2174⟩,⟨Z2990,(R (R Z6626 u40 40) u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),(R Z4384 u100 100),(R (R Z7775 u40 40) u64 64),(R u65 Z452 65)⟩,⟨(R u60 Z1420 60),(R Z5223 u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5962,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3325,Z6849,Z3325,Z3325⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4627 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5363 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,Z6172,Z2469,Z2469⟩,⟨Z3614,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R (R Z7441 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),(R Z4868 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6504 u40 40),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z295 u78 78),Z4202,(R (R Z7611 u40 40) u64 64),(R Z295 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z4993 u76 76) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R (R Z5681 u91 91) u103 103),Z2199,Z2199⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6696,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4442,(R Z7804 u40 40),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1469 29),(R Z5249 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6008,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z6880 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5419 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6242,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3652,(R (R Z7271 u40 40) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R (R Z7459 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z1098 24),(R (R Z4929 u76 76) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2002 u40 40),Z5570,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6548,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z331,Z4247,(R (R Z7711 u40 40) u64 64),Z331⟩,⟨Z1344,(R (R Z5019 u76 76) u100 100),Z1344,Z1344⟩,⟨Z2223,Z5723,Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),Z6772,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z551,(R Z4506 u91 91),(R Z7839 u64 64),Z551⟩,⟨(R u93 Z1496 93),(R Z5275 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6062,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3458,(R Z7021 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z932,(R Z4776 u103 103),Z932,Z932⟩,⟨(R Z1761 u100 100),(R Z5445 u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2526 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3712,Z7314,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,Z7393,(R u65 Z29 65)⟩,⟨Z991,(R Z4818 u103 103),Z991,Z991⟩,⟨Z1832,Z5479,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6362,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4064 u76 76),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z190 u100 100)⟩,⟨Z1190,(R Z4955 u76 76),Z1190,Z1190⟩,⟨Z2150,(R Z5612 u100 100),Z2150,Z2150⟩,⟨Z2942,(R Z6598 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4343,Z7748,(R (R Z400 u80 80) u88 88)⟩,⟨Z1381,(R Z5200 u103 103),Z1381,Z1381⟩,⟨Z2253,(R Z5791 u103 103),Z2253,Z2253⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6812,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4572 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,(R Z5330 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,(R Z7148 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u65 Z62 65)⟩,⟨(R u24 Z1008 24),(R Z4849 u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1942,(R Z5523 u91 91),Z1942,Z1942⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6428,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4094 u76 76),Z7554,(R u14 Z262 14)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4974 u76 76),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2178,(R Z5658 u91 91),Z2178,Z2178⟩,⟨(R Z2994 u124 124),Z6644,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4392 u103 103),(R Z7781 u64 64),(R u14 Z465 14)⟩,⟨(R u60 Z1426 60),Z5228,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z6856 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R Z750 u13 13),(R Z4643 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5374 u100 100) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2478,Z6196,Z2478,Z2478⟩,⟨Z3619,(R (R Z7199 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3974 u76 76),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),(R Z4877 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1968,(R Z5546 u100 100),Z1968,Z1968⟩,⟨(R u118 Z2770 118),Z6518,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z300,(R Z4215 u100 100),Z7619,Z300⟩,⟨Z1321,(R (R Z5000 u76 76) u91 91),Z1321,Z1321⟩,⟨Z2207,(R Z5693 u91 91),Z2207,Z2207⟩,⟨(R u60 Z3054 60),(R Z6708 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z512,Z4462,(R Z7813 u40 40),Z512⟩,⟨(R u93 Z1484 93),(R Z5256 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6020,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R (R Z6936 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z883,(R Z4742 u76 76),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5424,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,Z7287,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,Z4016,(R (R (R Z7464 u16 16) u40 40) u80 80),Z139⟩,⟨(R u118 Z1131 118),(R Z4935 u76 76),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z5587 u91 91),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u63 Z2807 63),Z6560,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z343,Z4260,Z7720,Z343⟩,⟨Z1348,(R Z5027 u76 76),Z1348,Z1348⟩,⟨Z2231,(R Z5730 u103 103),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4516 u100 100),(R Z7851 u64 64),(R (R Z561 u76 76) u91 91)⟩,⟨Z1500,(R Z5285 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z6070 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R (R Z7069 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z941,Z4785,Z941,Z941⟩,⟨Z1770,(R Z5449 u91 91),Z1770,Z1770⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6314 u16 16) u80 80),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3719,Z7326,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7360,(R u1 Z18 1)⟩,⟨Z968,Z4802,Z968,Z968⟩,⟨(R (R Z1812 u100 100) u103 103),Z5458,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6324 u16 16) u80 80),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z161,Z4030,(R (R Z7470 u16 16) u80 80),Z161⟩,⟨Z1148,(R Z4941 u76 76),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5596 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6570 u40 40),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4294,Z7734,(R Z351 u103 103)⟩,⟨Z1355,(R Z5036 u76 76),Z1355,Z1355⟩,⟨Z2239,Z5745,Z2239,Z2239⟩,⟨(R u118 Z3195 118),(R (R Z6787 u16 16) u80 80),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z568,Z4534,Z568,Z568⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5296,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),Z6090,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3491,(R (R Z7076 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7401 u16 16) u80 80),Z35⟩,⟨(R u24 Z996 24),(R Z4830 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1840 u40 40),Z5501,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2605 113),Z6390,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z218 u13 13),(R (R Z4074 u76 76) u91 91),Z7497,(R Z218 u13 13)⟩,⟨(R Z1197 u88 88),(R Z4960 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,(R Z5627 u103 103),Z2158,Z2158⟩,⟨(R u60 Z2959 60),(R Z6608 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z406,Z4362,(R Z7765 u64 64),Z406⟩,⟨Z1413,(R Z5210 u91 91),Z1413,Z1413⟩,⟨(R u60 Z2258 60),(R Z5830 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6840 u40 40),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4591 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5347,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6148,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3575,(R Z7172 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨(R u118 Z1953 118),(R Z5530 u91 91),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6444,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z276,(R Z4114 u76 76),(R Z7589 u40 40),Z276⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4982 u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2185,(R (R Z5666 u91 91) u100 100),Z2185,Z2185⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z476 14),Z4403,(R Z7795 u64 64),(R u14 Z476 14)⟩,⟨(R u60 Z1433 60),(R Z5237 u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5992,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3351,(R (R Z6862 u40 40) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),Z4687,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),Z5385,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2486 u80 80),Z6210,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3639,Z7245,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R (R Z7451 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R Z4922 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1994,Z5557,Z1994,Z1994⟩,⟨(R (R u118 Z2781 118) u120 120),Z6534,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨Z315,(R Z4224 u103 103),(R Z7629 u64 64),Z315⟩,⟨Z1329,(R Z5006 u76 76),Z1329,Z1329⟩,⟨Z2214,(R Z5710 u100 100),Z2214,Z2214⟩,⟨(R u60 Z3062 60),(R (R Z6749 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z520,(R (R Z4484 u91 91) u103 103),Z7820,Z520⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨Z3433,(R (R Z6942 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z921,(R Z4749 u76 76),Z921,Z921⟩,⟨Z1735,(R Z5435 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6278,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3682,(R (R Z7300 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7370 u40 40),(R u65 Z22 65)⟩,⟨(R Z983 u91 91),Z4808,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1817 u103 103),(R Z5466 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z165,Z4043,(R (R Z7475 u16 16) u80 80),Z165⟩,⟨(R u24 Z1155 24),(R Z4945 u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2115 109),Z5602,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2907 49),Z6578,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4320,(R Z7740 u64 64),(R u24 Z356 24)⟩,⟨Z1359,(R Z5045 u76 76),Z1359,Z1359⟩,⟨(R u60 Z2245 60),(R (R Z5763 u100 100) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3207,Z6800,Z3207,Z3207⟩⟩,⟨⟨Z575,(R Z4556 u100 100),Z575,Z575⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5313,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6098 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,Z7088,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7405 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),(R (R Z4839 u91 91) u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1886 45),(R Z5513 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2615 113),Z6412,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4079 u76 76),Z7516,(R u65 Z232 65)⟩,⟨(R u24 Z1202 24),(R (R Z4967 u76 76) u91 91),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2165,Z5638,Z2165,Z2165⟩,⟨Z2979,(R Z6620 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),(R Z4376 u91 91),(R Z7772 u40 40),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5216,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2262 60),Z5954,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3320,Z6846,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4622 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5356 u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6162,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3594,(R (R Z7191 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R (R Z7437 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1030,(R Z4862 u100 100),Z1030,Z1030⟩,⟨(R u118 Z1960 118),Z5535,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2705 u54 54) u61 61),Z6496,(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4194,(R Z7604 u64 64),Z289⟩,⟨Z1254,(R Z4989 u76 76),Z1254,Z1254⟩,⟨Z2189,(R Z5674 u91 91),Z2189,Z2189⟩,⟨(R u63 Z3011 63),Z6690,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z505,(R Z4422 u91 91),(R Z7800 u40 40),Z505⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5245,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2316 109),(R Z6000 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3366,Z6871,Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4735 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨(R u49 Z2498 49),(R Z6232 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3645,Z7263,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4002 u91 91),(R (R Z7455 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1091,(R Z4926 u76 76),Z1091,Z1091⟩,⟨(R Z1999 u40 40),(R Z5564 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u118 Z2785 118),Z6542,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z323,Z4231,Z7698,Z323⟩,⟨Z1337,(R (R Z5014 u76 76) u100 100),Z1337,Z1337⟩,⟨Z2220,(R Z5717 u103 103),Z2220,Z2220⟩,⟨(R u60 Z3072 60),Z6766,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z528,(R Z4491 u91 91),(R Z7829 u64 64),Z528⟩,⟨(R u93 Z1493 93),(R Z5270 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6046,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3454,Z7007,Z3454,Z3454⟩⟩,⟨⟨Z929,(R Z4772 u91 91),Z929,Z929⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3707,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7382 u64 64),(R u65 Z26 65)⟩,⟨(R Z988 u91 91),Z4815,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1826,(R Z5473 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z179,(R Z4058 u76 76),(R (R Z7484 u16 16) u80 80),Z179⟩,⟨Z1167,(R Z4952 u76 76),Z1167,Z1167⟩,⟨Z2133,(R (R Z5609 u100 100) u103 103),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6590,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z383,(R Z4332 u100 100),(R Z7745 u40 40),Z383⟩,⟨Z1376,(R Z5196 u91 91),Z1376,Z1376⟩,⟨(R u60 Z2250 60),(R Z5781 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6809,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z585,(R Z4567 u100 100),Z585,Z585⟩,⟨(R u93 Z1531 93),Z5321,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6114,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3505,Z7143,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R (R Z7412 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1005,(R Z4843 u91 91),Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z5519,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,(R Z6420 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z249 14),(R Z4087 u76 76),(R Z7538 u64 64),(R u14 Z249 14)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4971 u76 76) u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2175,(R (R Z5655 u91 91) u103 103),Z2175,Z2175⟩,⟨Z2991,(R (R Z6628 u40 40) u64 64),Z2991,Z2991⟩⟩,⟨⟨Z455,Z4386,Z7776,Z455⟩,⟨(R u60 Z1422 60),Z5224,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5968,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3327,Z6850,Z3327,Z3327⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4631 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5366,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,(R (R Z6174 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3615,(R (R Z7195 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R (R Z7442 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z1037 u88 88),Z4869,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u118 Z1964 118),(R Z5542 u100 100),(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨(R u113 Z2719 113),Z6508,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4206 u91 91),Z7612,(R Z297 u78 78)⟩,⟨(R u93 Z1299 93),(R (R (R Z4994 u76 76) u91 91) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,(R (R Z5682 u91 91) u103 103),Z2203,Z2203⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z6698 u64 64),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z509 u76 76),Z4450,(R Z7805 u40 40),(R Z509 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5251 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6014,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,(R Z6883 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4739 u76 76) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6254,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3653,Z7274,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4010 u100 100),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1106 24),(R Z4930 u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2003,Z5572,Z2003,Z2003⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6554,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z332,Z4248,Z7712,Z332⟩,⟨Z1345,(R (R Z5021 u76 76) u103 103),Z1345,Z1345⟩,⟨Z2224,(R Z5725 u103 103),Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),Z6773,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4508 u91 91),Z7840,Z556⟩,⟨(R u93 Z1497 93),(R Z5277 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6064,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7059,Z3460,Z3460⟩⟩,⟨⟨Z933,Z4777,Z933,Z933⟩,⟨(R Z1762 u100 100),(R (R Z5446 u91 91) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2530 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3715,Z7318,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7394 u64 64),(R u65 Z30 65)⟩,⟨Z992,(R Z4826 u91 91),Z992,Z992⟩,⟨Z1833,(R Z5481 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4065 u76 76),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z191 u76 76) u100 100)⟩,⟨Z1191,(R (R Z4956 u76 76) u100 100),Z1191,Z1191⟩,⟨Z2151,(R Z5615 u100 100),Z2151,Z2151⟩,⟨Z2946,(R Z6600 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z402 u88 88),Z4349,Z7750,(R Z402 u88 88)⟩,⟨Z1382,Z5201,Z1382,Z1382⟩,⟨(R u60 Z2254 60),Z5802,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6815,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z589,(R Z4582 u100 100),Z589,Z589⟩,⟨(R u29 Z1554 29),(R Z5332 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6136,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,(R (R Z7151 u40 40) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R (R Z7416 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1009,Z4850,Z1009,Z1009⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z5524 u91 91) u103 103),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6434,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4095 u76 76),Z7555,(R u14 Z264 14)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4977 u76 76),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2179,(R Z5661 u91 91),Z2179,Z2179⟩,⟨(R Z2995 u124 124),Z6648,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z470 14),Z4394,Z7785,(R u14 Z470 14)⟩,⟨Z1427,Z5229,Z1427,Z1427⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R Z6857 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z767,Z4656,Z767,Z767⟩,⟨Z1639,(R Z5375 u100 100),Z1639,Z1639⟩,⟨Z2482,Z6198,Z2482,Z2482⟩,⟨Z3620,(R (R Z7200 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3975 u76 76),(R (R Z7446 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1042,(R Z4878 u103 103),Z1042,Z1042⟩,⟨(R u118 Z1969 118),(R Z5549 u100 100),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2777 118),Z6520,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z308,(R Z4216 u100 100),Z7620,Z308⟩,⟨Z1322,(R (R Z5002 u76 76) u100 100),Z1322,Z1322⟩,⟨Z2209,(R Z5696 u91 91),Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R Z6710 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z513,(R Z4470 u91 91),(R (R Z7814 u40 40) u64 64),Z513⟩,⟨(R u93 Z1485 93),(R Z5258 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6022,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R (R Z6937 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z904,(R (R Z4743 u76 76) u103 103),Z904,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5425,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6262 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3674,(R Z7289 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,(R Z4019 u103 103),(R (R (R Z7465 u16 16) u40 40) u80 80),Z141⟩,⟨(R u118 Z1139 118),(R Z4937 u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5588 u91 91) u100 100),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6562,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z347,(R Z4265 u91 91),Z7721,Z347⟩,⟨Z1349,(R (R Z5029 u76 76) u103 103),Z1349,Z1349⟩,⟨Z2235,Z5732,Z2235,Z2235⟩,⟨Z3158,(R (R Z6783 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4522 u103 103),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u29 Z1501 29),(R Z5286 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6074,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R (R Z7072 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z957,(R Z4789 u100 100),Z957,Z957⟩,⟨Z1788,(R Z5452 u91 91),Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3722,Z7330,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7362 u40 40),(R u65 Z19 65)⟩,⟨Z969,(R Z4803 u100 100),Z969,Z969⟩,⟨(R (R Z1813 u100 100) u103 103),Z5459,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6326 u16 16) u80 80),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z162,Z4031,(R (R Z7471 u16 16) u80 80),Z162⟩,⟨(R u24 Z1149 24),(R (R Z4942 u76 76) u100 100),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2095 45),(R Z5598 u100 100),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6572 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4296,Z7735,(R Z352 u103 103)⟩,⟨Z1356,(R Z5037 u76 76),Z1356,Z1356⟩,⟨Z2240,(R Z5754 u100 100),Z2240,Z2240⟩,⟨(R u118 Z3198 118),(R (R Z6791 u16 16) u80 80),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z569,Z4536,Z569,Z569⟩,⟨(R u29 Z1507 29),Z5298,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6092,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,(R (R Z7078 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R (R Z7402 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z997,Z4831,Z997,Z997⟩,⟨Z1871,(R Z5509 u91 91),Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6394,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4076 u76 76) u91 91),Z7498,(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R Z4961 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z5630 u103 103),Z2159,Z2159⟩,⟨(R u60 Z2961 60),(R Z6614 u40 40),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4370,(R Z7768 u64 64),(R u1 Z408 1)⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R u60 Z2259 60),Z5838,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3317,Z6841,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4595,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5352 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6154,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3578,(R (R Z7173 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R (R Z7434 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1024,(R Z4859 u100 100),Z1024,Z1024⟩,⟨Z1954,(R Z5532 u100 100),Z1954,Z1954⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6446 u64 64),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z277,(R Z4115 u76 76),(R Z7597 u40 40),Z277⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z4983 u76 76) u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2186,(R (R Z5667 u91 91) u100 100),Z2186,Z2186⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6666,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4404,(R Z7796 u64 64),(R u14 Z478 14)⟩,⟨Z1450,(R Z5239 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z5994,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z6863,Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),Z4688,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5392 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),Z6212,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3641,Z7246,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z4923 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1995,(R Z5559 u103 103),Z1995,Z1995⟩,⟨(R (R u118 Z2782 118) u120 120),Z6536,(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z318,Z4226,(R Z7632 u64 64),Z318⟩,⟨Z1330,(R Z5007 u76 76),Z1330,Z1330⟩,⟨Z2217,(R Z5711 u100 100),Z2217,Z2217⟩,⟨(R u60 Z3066 60),(R Z6756 u40 40),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z522,(R Z4486 u91 91),Z7821,Z522⟩,⟨(R u93 Z1490 93),Z5266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6034,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z6944 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z922,Z4769,Z922,Z922⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6282,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3683,(R (R Z7301 u16 16) u80 80),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7371 u40 40),(R u65 Z23 65)⟩,⟨(R Z984 u91 91),Z4811,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1820,(R Z5467 u100 100),Z1820,Z1820⟩,⟨Z2575,(R (R Z6340 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z166,Z4044,(R (R Z7476 u16 16) u80 80),Z166⟩,⟨(R u24 Z1158 24),(R Z4946 u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4322 u91 91),(R Z7741 u40 40),(R u24 Z359 24)⟩,⟨Z1368,(R Z5049 u76 76),Z1368,Z1368⟩,⟨Z2246,(R (R Z5766 u100 100) u103 103),Z2246,Z2246⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6803,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4560 u100 100) u103 103),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5314,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6102,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3500,Z7100,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R (R Z7407 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),(R Z4840 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1905 109),Z5514,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6414,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4081 u76 76) u100 100),Z7520,(R u65 Z233 65)⟩,⟨(R u24 Z1204 24),(R Z4968 u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2166,Z5641,Z2166,Z2166⟩,⟨Z2982,(R Z6622 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),Z4378,(R Z7773 u40 40),(R u65 Z446 65)⟩,⟨Z1418,Z5217,Z1418,Z1418⟩,⟨Z2269,Z5958,Z2269,Z2269⟩,⟨Z3321,(R Z6847 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4623 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5357 u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2466,Z6164,Z2466,Z2466⟩,⟨Z3596,(R (R Z7192 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z3882,(R (R Z7438 u16 16) u80 80),Z87⟩,⟨Z1031,(R Z4863 u100 100),Z1031,Z1031⟩,⟨Z1961,Z5536,Z1961,Z1961⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6500,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z292,Z4198,(R Z7605 u40 40),Z292⟩,⟨(R u29 Z1255 29),(R (R Z4991 u76 76) u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z5675 u91 91),Z2197,Z2197⟩,⟨(R u63 Z3018 63),Z6692,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4426,(R Z7801 u40 40),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5247 u91 91),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),Z6004,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z6872,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4736 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5410,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3649,(R Z7264 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4003 u91 91),(R (R Z7457 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z4927 u76 76) u100 100),Z1095,Z1095⟩,⟨(R Z2000 u40 40),Z5566,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R u118 Z2786 118) u120 120),Z6544,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨Z328,Z4235,(R Z7705 u40 40),Z328⟩,⟨Z1341,(R (R Z5015 u76 76) u100 100),Z1341,Z1341⟩,⟨Z2221,Z5718,Z2221,Z2221⟩,⟨(R (R u60 Z3074 60) u64 64),Z6769,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4492 u91 91),Z7830,Z531⟩,⟨(R u93 Z1494 93),(R Z5271 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R Z7010 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z930,(R Z4774 u100 100),Z930,Z930⟩,⟨(R Z1759 u100 100),(R Z5443 u91 91),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2524 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,Z7311,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z7386,(R u65 Z27 65)⟩,⟨Z989,(R Z4816 u100 100),Z989,Z989⟩,⟨Z1827,Z5474,Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4061 u76 76),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z188 u76 76)⟩,⟨Z1186,(R Z4953 u76 76),Z1186,Z1186⟩,⟨Z2136,(R Z5610 u100 100),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z386,(R Z4340 u103 103),(R Z7746 u40 40),Z386⟩,⟨Z1377,Z5197,Z1377,Z1377⟩,⟨Z2251,(R Z5789 u103 103),Z2251,Z2251⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6810 u40 40),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4568 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1533 93),Z5322,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),Z6118,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3506,(R Z7144 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R Z7413 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),(R Z4844 u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1924,(R Z5521 u91 91),Z1924,Z1924⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6424,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4091 u76 76) u103 103),Z7546,(R u14 Z258 14)⟩,⟨(R u24 Z1209 24),(R Z4972 u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2176,(R Z5656 u91 91),Z2176,Z2176⟩,⟨Z2992,Z6632,Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4390 u103 103),Z7778,Z459⟩,⟨(R u60 Z1423 60),(R Z5225 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5970 u16 16) u80 80),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3328,Z6852,Z3328,Z3328⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4632 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5368,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2473,Z6182,Z2473,Z2473⟩,⟨Z3616,(R (R Z7196 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z4874,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u118 Z1966 118),(R (R Z5543 u100 100) u103 103),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2768 118),Z6510,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R Z298 u78 78),Z4210,Z7614,(R Z298 u78 78)⟩,⟨(R Z1304 u91 91),(R (R Z4996 u76 76) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2204,(R (R Z5685 u91 91) u103 103),Z2204,Z2204⟩,⟨(R (R Z3049 u91 91) u124 124),(R Z6700 u64 64),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4451,(R Z7806 u40 40),(R Z510 u78 78)⟩,⟨(R u29 Z1477 29),(R Z5252 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,(R (R Z6886 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5421 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,Z7280,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4012 u100 100),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z1107 24),(R Z4931 u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2071,Z5575,Z2071,Z2071⟩,⟨(R u56 Z2797 56),Z6556,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z334,Z4254,Z7715,Z334⟩,⟨Z1346,(R Z5023 u76 76),Z1346,Z1346⟩,⟨Z2225,(R Z5726 u103 103),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4514 u100 100),(R Z7841 u64 64),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1498 93),Z5279,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6066,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3462,Z7061,Z3462,Z3462⟩⟩,⟨⟨Z934,Z4778,Z934,Z934⟩,⟨Z1763,(R Z5447 u91 91),Z1763,Z1763⟩,⟨(R u49 Z2531 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3716,Z7323,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7397 u64 64),(R u65 Z31 65)⟩,⟨Z993,Z4827,Z993,Z993⟩,⟨Z1834,(R Z5482 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6368,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4066 u76 76),Z7490,(R (R Z192 u76 76) u100 100)⟩,⟨Z1193,(R Z4957 u76 76),Z1193,Z1193⟩,⟨Z2152,Z5619,Z2152,Z2152⟩,⟨(R u60 Z2949 60),(R Z6602 u40 40),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4350,Z7752,(R (R Z403 u80 80) u88 88)⟩,⟨Z1383,Z5203,Z1383,Z1383⟩,⟨Z2255,(R Z5821 u103 103),Z2255,Z2255⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4583 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1555 29),Z5333,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R Z6138 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,Z7156,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R (R Z7417 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1017,(R Z4851 u103 103),Z1017,Z1017⟩,⟨(R Z1946 u40 40),(R Z5525 u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6438,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4096 u76 76),(R Z7556 u64 64),(R u14 Z265 14)⟩,⟨(R u24 Z1215 24),(R (R Z4979 u76 76) u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2182,(R (R Z5663 u91 91) u100 100),Z2182,Z2182⟩,⟨(R Z2996 u124 124),Z6658,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4395,(R Z7786 u64 64),(R u14 Z471 14)⟩,⟨(R u60 Z1429 60),Z5230,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),Z5980,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z6859 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z768,Z4666,Z768,Z768⟩,⟨Z1645,(R Z5376 u100 100),Z1645,Z1645⟩,⟨(R Z2483 u80 80),Z6200,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3632,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3982,(R (R Z7447 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4889,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R Z5551 u103 103),Z1972,Z1972⟩,⟨(R u118 Z2778 118),Z6524,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z309,Z4218,Z7621,Z309⟩,⟨Z1323,(R Z5003 u76 76),Z1323,Z1323⟩,⟨Z2210,(R Z5700 u91 91),Z2210,Z2210⟩,⟨(R u60 Z3056 60),(R Z6712 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z515,(R Z4471 u91 91),(R (R Z7816 u40 40) u64 64),Z515⟩,⟨(R u93 Z1486 93),(R Z5260 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6024,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R (R (R Z6938 u16 16) u40 40) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z906,(R Z4744 u76 76),Z906,Z906⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z6264 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,(R (R Z7296 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z158,(R Z4020 u103 103),(R (R (R Z7466 u16 16) u40 40) u80 80),Z158⟩,⟨(R u118 Z1140 118),(R Z4938 u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z5590 u91 91) u103 103),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6564,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4266 u91 91),Z7730,(R Z348 u103 103)⟩,⟨Z1350,(R (R Z5030 u76 76) u103 103),Z1350,Z1350⟩,⟨Z2236,Z5733,Z2236,Z2236⟩,⟨(R (R (R Z3179 u54 54) u61 61) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z3179 u54 54) u61 61) u64 64),(R (R (R Z3179 u54 54) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4523 u103 103),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5287 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R (R Z7073 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z959,Z4799,Z959,Z959⟩,⟨Z1789,(R Z5454 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,Z7353,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7364,(R u65 Z20 65)⟩,⟨Z972,(R Z4805 u103 103),Z972,Z972⟩,⟨(R (R Z1814 u100 100) u103 103),Z5462,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z163,Z4032,(R (R Z7472 u16 16) u80 80),Z163⟩,⟨(R u24 Z1151 24),(R Z4943 u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2107,(R Z5600 u103 103),Z2107,Z2107⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6574,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z353,Z4314,Z7737,Z353⟩,⟨Z1357,(R Z5040 u76 76),Z1357,Z1357⟩,⟨Z2241,(R Z5759 u100 100),Z2241,Z2241⟩,⟨(R u118 Z3199 118),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z573,Z4546,Z573,Z573⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5301,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2384 45),Z6094,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,(R (R Z7080 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z998,Z4836,Z998,Z998⟩,⟨(R u45 Z1873 45),Z5510,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),(R Z6398 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4077 u76 76),Z7499,(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z4964 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2162,Z5633,Z2162,Z2162⟩,⟨(R u60 Z2962 60),(R Z6616 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4372,(R Z7769 u40 40),(R u65 Z434 65)⟩,⟨Z1415,(R Z5212 u100 100),Z1415,Z1415⟩,⟨Z2260,Z5845,Z2260,Z2260⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4602,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5353 u91 91) u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6156,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3589,(R (R Z7188 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R (R Z7435 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z4860 u100 100) u103 103),Z1025,Z1025⟩,⟨(R u118 Z1956 118),Z5533,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6448 u64 64),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z285,(R Z4116 u76 76),Z7598,Z285⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4985 u76 76),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2187,(R (R Z5670 u91 91) u100 100),Z2187,Z2187⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6668,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z483,Z4414,(R Z7797 u40 40),Z483⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5240,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2314 109),Z5996,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z6865,Z3357,Z3357⟩⟩,⟨⟨Z776,Z4704,Z776,Z776⟩,⟨(R (R Z1657 u80 80) u88 88),Z5397,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,(R Z7249 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z4924 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R Z5560 u103 103),Z1996,Z1996⟩,⟨(R (R u118 Z2783 118) u120 120),(R Z6538 u40 40),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z320,Z4227,(R Z7689 u40 40),Z320⟩,⟨Z1335,(R Z5010 u76 76),Z1335,Z1335⟩,⟨Z2218,(R Z5712 u100 100),Z2218,Z2218⟩,⟨(R u60 Z3067 60),Z6760,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z524,(R Z4487 u91 91),(R Z7822 u64 64),Z524⟩,⟨(R u93 Z1491 93),(R Z5268 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6038,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z923,Z4770,Z923,Z923⟩,⟨Z1737,Z5437,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3684,(R (R Z7303 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R (R Z7376 u40 40) u64 64),(R u65 Z24 65)⟩,⟨Z985,Z4813,Z985,Z985⟩,⟨Z1821,(R Z5468 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z167,(R Z4054 u76 76),(R (R Z7477 u16 16) u80 80),Z167⟩,⟨Z1160,(R Z4947 u76 76),Z1160,Z1160⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4326,(R Z7742 u40 40),(R u24 Z365 24)⟩,⟨Z1370,Z5193,Z1370,Z1370⟩,⟨(R u60 Z2248 60),(R Z5772 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6804,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,(R Z4563 u100 100),Z580,Z580⟩,⟨(R u93 Z1528 93),(R Z5315 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6106,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3501,Z7130,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R (R Z7409 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),(R (R Z4841 u91 91) u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R (R Z4083 u76 76) u100 100),Z7532,Z244⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4969 u76 76) u100 100),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2170,Z5645,Z2170,Z2170⟩,⟨Z2989,(R Z6624 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),Z4379,(R Z7774 u40 40),(R u65 Z447 65)⟩,⟨Z1419,Z5220,Z1419,Z1419⟩,⟨(R (R Z2291 u76 76) u124 124),Z5960,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3323,(R Z6848 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z724,(R Z4626 u103 103),Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5358 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,Z6170,Z2467,Z2467⟩,⟨Z3613,(R (R Z7193 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R Z7440 u16 16) u80 80),Z88⟩,⟨Z1035,(R Z4866 u100 100),Z1035,Z1035⟩,⟨(R u118 Z1962 118),Z5537,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6502 u40 40),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z294 u78 78),Z4200,(R Z7606 u40 40),(R Z294 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R Z4992 u76 76) u91 91) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R Z5680 u91 91) u103 103),Z2198,Z2198⟩,⟨(R (R Z3046 u124 124) u127 127),Z6694,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4432 u100 100),(R (R Z7802 u40 40) u64 64),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5248 u91 91) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6006,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z6873 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4737 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5418,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,(R Z7266 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R (R Z7458 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z1096 24),(R Z4928 u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2001 u40 40),Z5567,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨Z329,Z4246,(R Z7706 u40 40),Z329⟩,⟨Z1343,(R (R Z5016 u76 76) u100 100),Z1343,Z1343⟩,⟨Z2222,Z5720,Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z6770,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z536,(R Z4496 u91 91),(R Z7832 u64 64),Z536⟩,⟨(R u93 Z1495 93),(R Z5272 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6058,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R (R Z7015 u40 40) u64 64),Z3456,Z3456⟩⟩,⟨⟨Z931,Z4775,Z931,Z931⟩,⟨(R Z1760 u100 100),(R (R Z5444 u91 91) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2525 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7313,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),Z4817,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4062 u76 76),(R (R Z7486 u16 16) u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨Z1187,(R (R Z4954 u76 76) u91 91),Z1187,Z1187⟩,⟨Z2144,(R Z5611 u100 100),Z2144,Z2144⟩,⟨(R u113 Z2939 113),Z6594,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z392,Z4342,(R (R Z7747 u40 40) u64 64),Z392⟩,⟨Z1380,(R Z5198 u100 100),Z1380,Z1380⟩,⟨(R u60 Z2252 60),(R Z5790 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3306,Z6811,Z3306,Z3306⟩⟩,⟨⟨(R Z587 u16 16),(R Z4571 u100 100),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5328 u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6130,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3546,(R Z7145 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7414 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u24 Z1007 24),(R Z4847 u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1931,(R (R Z5522 u91 91) u100 100),Z1931,Z1931⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6426,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4092 u76 76) u103 103),Z7550,(R u14 Z261 14)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4973 u76 76),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2177,(R Z5657 u91 91),Z2177,Z2177⟩,⟨(R Z2993 u124 124),Z6640,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4391 u103 103),Z7780,(R u14 Z460 14)⟩,⟨Z1425,(R Z5227 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2297 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R Z6855 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4642 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,(R Z5373 u100 100),Z1606,Z1606⟩,⟨Z2475,Z6194,Z2475,Z2475⟩,⟨Z3618,(R (R Z7198 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R (R Z7444 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),(R Z4876 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u118 Z1967 118),(R Z5544 u100 100),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2769 118),Z6512,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z299 u78 78),Z4211,Z7616,(R Z299 u78 78)⟩,⟨Z1307,(R (R Z4997 u76 76) u91 91),Z1307,Z1307⟩,⟨Z2205,(R Z5688 u91 91),Z2205,Z2205⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6704,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4452,(R (R Z7807 u40 40) u64 64),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5253 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6018,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4741 u76 76) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6258,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,(R Z7282 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z130 65)⟩,⟨(R u118 Z1128 118),(R Z4932 u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5579,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u63 Z2801 63),Z6558,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z340,Z4258,Z7716,Z340⟩,⟨Z1347,(R Z5024 u76 76),Z1347,Z1347⟩,⟨Z2230,(R Z5727 u103 103),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4515 u100 100),(R Z7842 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),Z5280,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6068,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3463,Z7066,Z3463,Z3463⟩⟩,⟨⟨Z936,Z4784,Z936,Z936⟩,⟨Z1765,(R Z5448 u91 91),Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3718,Z7325,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R (R Z7398 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),(R Z4828 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1838,(R Z5483 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4068 u76 76),Z7494,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1195 u88 88),(R (R Z4958 u76 76) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z5620,Z2156,Z2156⟩,⟨Z2952,(R Z6604 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4351,(R Z7753 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨Z1384,Z5206,Z1384,Z1384⟩,⟨(R u60 Z2256 60),(R Z5823 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6831 u40 40),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4584 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1556 29),Z5335,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z6140 u40 40),Z2435,Z2435⟩,⟨Z3572,(R Z7162 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R (R Z7419 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1018,Z4852,Z1018,Z1018⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5526 u91 91),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6440,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4103 u76 76),Z7582,(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4980 u76 76),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2183,(R (R (R Z5664 u91 91) u100 100) u103 103),Z2183,Z2183⟩,⟨Z2997,Z6660,Z2997,Z2997⟩⟩,⟨⟨(R u14 Z472 14),Z4396,Z7792,(R u14 Z472 14)⟩,⟨(R u60 Z1431 60),(R Z5235 u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2303 45),Z5986,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,(R Z6860 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R Z771 u80 80),Z4667,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5380 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R Z6202 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3633,Z7241,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R (R Z7449 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4892,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1990,Z5552,Z1990,Z1990⟩,⟨(R u118 Z2779 118),Z6528,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z310,Z4220,(R Z7622 u64 64),Z310⟩,⟨Z1327,(R (R Z5004 u76 76) u103 103),Z1327,Z1327⟩,⟨Z2211,(R Z5708 u100 100),Z2211,Z2211⟩,⟨(R u60 Z3060 60),(R (R Z6716 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z518,(R (R Z4475 u91 91) u100 100),(R (R Z7817 u40 40) u64 64),Z518⟩,⟨(R u93 Z1487 93),Z5261,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z6026 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R (R Z6939 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z907,(R Z4745 u76 76),Z907,Z907⟩,⟨Z1723,(R Z5431 u91 91),Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3677,(R (R Z7298 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z159,Z4023,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z159⟩,⟨(R u118 Z1141 118),(R Z4939 u76 76),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5592 u91 91),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6566 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4274 u100 100),(R Z7732 u64 64),(R Z349 u103 103)⟩,⟨Z1353,(R (R Z5031 u76 76) u103 103),Z1353,Z1353⟩,⟨Z2237,Z5736,Z2237,Z2237⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z6785 u16 16) u40 40) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),Z4527,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1504 29),(R Z5290 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6080,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z960,Z4800,Z960,Z960⟩,⟨Z1791,(R Z5456 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2552 113),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,(R Z7354 u40 40),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33012 ok33012)
