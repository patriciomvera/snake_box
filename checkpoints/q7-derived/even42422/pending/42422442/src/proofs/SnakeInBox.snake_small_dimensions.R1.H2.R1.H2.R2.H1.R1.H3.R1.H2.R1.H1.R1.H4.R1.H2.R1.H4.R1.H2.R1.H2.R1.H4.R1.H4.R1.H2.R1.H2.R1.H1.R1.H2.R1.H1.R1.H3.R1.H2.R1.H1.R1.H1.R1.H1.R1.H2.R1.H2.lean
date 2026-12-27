import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 112163071557696) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459221260487196676) (lf 138003206504528) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 15638233256) (lf 9003056034351061729318) (lf 15638233256) (lf 15638233256))) (node (node (lf 92918464454791) (lf 918813493921644560) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452171) (lf 138003205914632) (lf 11745452171) (lf 11745452171)) (node (lf 44535523123217) (lf 9002758780282980319240) (lf 44535523123217) (lf 44535523123217)) (lf 1135041812513980596)) (node (node (lf 44531361898505) (lf 7896017198347805163550) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 1130494775867523092) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687640) (lf 972891878251429902) (lf 123159866687640) (lf 123159866687640)) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 7527082324569524437036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 1071946881670430756) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153045214564909264) (lf 108863999754296) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 783718705347707014) (lf 639048) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535120453641) (lf 16846340312) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 140753058463792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 756688305114120216) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 738675560435449868) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 1044953869933412360) (lf 14430134419) (lf 14430134419)) (lf 2056427)) (node (node (lf 114358941221000) (lf 1134993975838097438) (lf 114358941221000) (lf 114358941221000)) (node (lf 101716973740181) (lf 738675561106538518) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 16509992980) (lf 2056415) (lf 2056415)) (lf 3408159)) (node (node (lf 101715094462613) (lf 11543363628) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 1071947981182058534) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 16510484560) (lf 1990891) (lf 1990891)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 1597512) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 1008923970718318670) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710733) (lf 17181884571) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503516619794991923246) (lf 135254427353158) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 8265006119719660945432) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810447) (lf 1071941932861472780) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098997070630109332) (lf 134149814779916) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 25636487262)) (node (node (lf 3556941829) (lf 95668786282536) (lf 3556941829) (lf 3556941829)) (node (lf 9002857885867424645268) (lf 11141341222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1024093) (lf 101165136543766) (lf 1024093) (lf 1024093)) (lf 3457325)) (node (node (lf 156134677839884) (lf 11677532206) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 138004547862576) (lf 1024061) (lf 1024061)) (node (lf 16443580645) (lf 16510779508) (lf 16443580645) (lf 16443580645)) (lf 3228003))) (node (node (node (lf 11208417415) (lf 6420223621556246741008) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 1130484879457419272) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806791) (lf 127552476479496) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679253) (lf 135256306548852) (lf 7852679253) (lf 7852679253))) (node (node (lf 96216999387275) (lf 138548666662936) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365777) (lf 118757658837006) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415255) (lf 9529851918) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)) (node (node (lf 1677910035) (lf 7822338313941447966760) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 16375832692) (lf 3825541145) (lf 3825541145)) (node (lf 15101321431) (lf 17181212708) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 303139) (lf 12080185396) (lf 303139) (lf 303139)) (node (lf 175926222979120) (lf 138005219573816) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638257831) (lf 1044953871812460580) (lf 15638257831) (lf 15638257831)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 107212047974416) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 12885540928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504451858438) (lf 1071971070926241872) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906726091) (lf 1062950674377408560) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325701) (lf 9664315408) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131685) (lf 1071941932593037320) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 1044909887320358920) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1135041811574325428)) (node (node (lf 44533509398541) (lf 7896071241543333707806) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 891797948303196180) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 1108016359747207182) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 963857191810515078) (lf 7896071249239915102252) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 91269867372582) (lf 499755) (lf 499755)) (node (lf 827427) (lf 17181376568) (lf 827427) (lf 827427)) (lf 3293511))) (node (node (node (lf 106501) (lf 13087653934) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 14362001480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028745) (lf 1130537662458789992) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598604) (lf 7674737348549831868472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 7527046284777389129752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 85221546786828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 140751984984072) (lf 64327135158293) (lf 64327135158293)) (lf 1711436585662906428)) (node (node (lf 14161191059) (lf 9298167906335885885470) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 828747553654112278) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728667) (lf 7305739396888977145876) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 101715094446217) (lf 116559775957036) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 138005219426342) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 15973679214) (lf 1990819) (lf 1990819)) (lf 3490135))) (node (node (node (lf 1543626759) (lf 15033172003) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 16912449614) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315496973) (lf 8559928836122088685576) (lf 7315496973) (lf 7315496973)) (node (lf 16040935598) (lf 1108016363505303622) (lf 16040935598) (lf 16040935598))) (node (node (lf 7527046280383705464964) (lf 8265060162915189489688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842871013457934) (lf 135250333237260) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 47834326425623) (lf 828739301008605196) (lf 47834326425623) (lf 47834326425623)) (lf 17249042624)) (node (node (lf 117108257235091) (lf 8264952085320225423400) (lf 117108257235091) (lf 117108257235091)) (node (lf 170428060811302) (lf 12349300792) (lf 170428060811302) (lf 170428060811302)) (node (lf 14832804045) (lf 127553416003606) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 1279072875734794252) (lf 11677581358) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 16510050352) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 6789149506826970382372) (lf 16443547813) (lf 16443547813)) (lf 3228009))) (node (node (node (lf 1122313) (lf 6420241635954756255760) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 1130493675550572552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 43435743043599) (lf 16509894664) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566565) (lf 140753999036520) (lf 8389566565) (lf 8389566565))) (node (node (lf 96217938911371) (lf 756691604051656734) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605737) (lf 1130533258372415502) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571270) (lf 134149948997646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 2080563219) (lf 11274928168) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 2097307) (lf 4362543157) (lf 4362543157)) (node (lf 193520556818524) (lf 130853024677926) (lf 193520556818524) (lf 193520556818524)) (lf 3350935)) (node (node (lf 1351843) (lf 12080234548) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 118760544624710) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 118758396264486) (lf 16577781959) (lf 16577781959)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 783718705078321192) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8265105220901695832128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661100425350) (lf 138005219770448) (lf 117661100425350) (lf 117661100425350)) (node (lf 9224444023324234301610) (lf 118761215098928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 138548129792016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350181) (lf 138005219180552) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329734800) (lf 7674674271766769500168) (lf 123159329734800) (lf 123159329734800)) (lf 135805928259798)) (node (node (lf 79724190736521) (lf 963857187447832606) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 138003206012948) (lf 64325255864357) (lf 64325255864357)) (node (lf 1558297154291384394) (lf 90169885884436) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3490073)) (node (node (lf 31337759301641) (lf 954857684640268332) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 1130512369261789222) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 129755660517446) (lf 1925349) (lf 1925349)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 107215269199936) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 13690847308) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181279307) (lf 1130534364192292972) (lf 7181279307) (lf 7181279307)) (node (lf 9298226494919463764140) (lf 135254427238456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167521805) (lf 783709903281045528) (lf 5167521805) (lf 5167521805)) (node (lf 8707709974640019669132) (lf 891797947766325260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 81373255860236) (lf 119311307530389) (lf 119311307530389)) (lf 141304224719037)) (node (node (lf 7748434236364146507923) (lf 7527046293573482151976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1130517865746268182) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321749) (lf 7674737328758622568468) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 828746454143238280) (lf 138550008840236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 138001057775664) (lf 4362575917) (lf 4362575917)) (node (lf 860261) (lf 129757942218856) (lf 860261) (lf 860261)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 5829855753602429288464) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 123159664394326) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 1098997070293794896) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 1008889885857792024) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 738675560569667598) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996332616565440534) (lf 972886380558991372) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 141304157438144)) (node (node (lf 117110136283269) (lf 105564391079976) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 16846028880) (lf 1515577) (lf 1515577)) (node (lf 6510338127) (lf 1153035863883120662) (lf 6510338127) (lf 6510338127)) (lf 3391797)) (node (node (lf 157236471259150) (lf 123156980039726) (lf 157236471259150) (lf 157236471259150)) (node (lf 12953575583) (lf 936849887965347896) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 1107976778804412452) (lf 7047274567) (lf 7047274567)) (lf 3244397))) (node (node (node (lf 40134926082057) (lf 774698305979777040) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962452104) (lf 137997836484616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852433461)) (node (node (lf 783705509597364358) (lf 7895981169550786134046) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91880723694654925561987088) (lf 138005219229710) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061472918) (lf 8560027918612425900046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 87421443301523) (lf 117659019165736) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 90170355744804) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490641) (lf 13288128560) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 1351717) (lf 8265105214304626065460) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1130533262130511942) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 140748628820006) (lf 1908841) (lf 1908841)) (lf 3441021)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087604776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 138551351017536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 138004548747372) (lf 5436416071) (lf 5436416071)) (node (lf 13429788191944845590572) (lf 130856380121136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1006739467) (lf 8264852997332330070040) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 698139315498287116) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 1153030365385375752) (lf 14430150867) (lf 14430150867)) (lf 25233883192)) (node (node (lf 79724123619464) (lf 112160789856286) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 1071941933398343700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 14496727060) (lf 2056413) (lf 2056413)) (lf 3473693)) (node (node (lf 1261038683667218452) (lf 8265060173910305767468) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564851) (lf 138003206160422) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 14497218640) (lf 1925351) (lf 1925351)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 112163272884296) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 123158993305676) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246155) (lf 138005220016238) (lf 15772246155) (lf 15772246155)) (node (lf 7449960495) (lf 8560226107782356140102) (lf 7449960495) (lf 7449960495))) (node (node (lf 95117487743115) (lf 810731500642664472) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 118757658820620) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771093) (lf 108861046964236) (lf 134704738771093) (lf 134704738771093)) (lf 9445872513899808129212)) (node (node (lf 5704425491) (lf 783718698971414568) (lf 5704425491) (lf 5704425491)) (node (lf 9002857885867424759972) (lf 1130534358420930582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369941) (lf 1153049057888632852) (lf 8389369941) (lf 8389369941)) (lf 3309863)) (node (node (lf 972878684850651272) (lf 98967723868206) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499765) (lf 138002668585008) (lf 499765) (lf 499765)) (node (lf 958565) (lf 130857722298476) (lf 958565) (lf 958565)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 6198817656675055681552) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 698134917183275016) (lf 128104447402149) (lf 128104447402149)) (node (lf 990906280989769868) (lf 101164197019656) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16309182643) (lf 1062977069904658536) (lf 16309182643) (lf 16309182643))) (node (node (lf 43433863667727) (lf 8265105198911463276568) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 891797947900542990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653084887) (lf 1062968268711362572) (lf 135804653084887) (lf 135804653084887)) (lf 3219847)) (node (node (lf 7822230218758660702340) (lf 963862685005971496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466997) (lf 16846225512) (lf 466997) (lf 466997)) (node (lf 6376054815) (lf 114360215797796) (lf 6376054815) (lf 6376054815)) (lf 3408183)) (node (node (lf 999886538786652302) (lf 8265006135112823734324) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187618913452080) (lf 1130531062167699512) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6912794663) (lf 1098968476816900132) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 783705505234534416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7181017131) (lf 1130512367248523272) (lf 7181017131) (lf 7181017131)) (node (lf 1712209) (lf 747672308155727880) (lf 1712209) (lf 1712209)) (lf 139104664461525)) (node (node (lf 1187857) (lf 783713201815928862) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 16845537300) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 118756785651726) (lf 123709622509721) (lf 123709622509721)) (lf 3457291)) (node (node (lf 118207768879239) (lf 6641611587432091074604) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973658265) (lf 138003206144036) (lf 101716973658265) (lf 101716973658265)) (node (lf 141302345441489) (lf 15972810800) (lf 141302345441489) (lf 141302345441489)) (lf 3178821)) (node (node (lf 88255274414894044026257412) (lf 138550545711156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221260487196744) (lf 135253219041350) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 128108541542568) (lf 8560226090190170095654) (lf 128108541542568) (lf 128108541542568)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 954868679756595264) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1044949473161969744) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1153049059096592422) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325703) (lf 79170072281104) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016811) (lf 1044920334828765192) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 1153012773199069192) (lf 53331750412305) (lf 53331750412305)) (lf 1135041812513849524)) (node (node (lf 44533509398543) (lf 8264952079822667284510) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308936883) (lf 85222083657748) (lf 16308936883) (lf 16308936883)) (node (lf 123159866671256) (lf 1044953870336065550) (lf 123159866671256) (lf 123159866671256)) (lf 3211535)) (node (node (lf 963857191877664914) (lf 8264952087519248678956) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105565532782744) (lf 1098968479434702884) (lf 105565532782744) (lf 105565532782744)) (node (lf 1153045214430691536) (lf 14497022008) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3162439))) (node (node (node (lf 73733) (lf 107214061240366) (lf 73733) (lf 73733)) (node (lf 1035923583082487970) (lf 138546787237960) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729259986953) (lf 1130533264412213352) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 140753461166128) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 7822176175558769311768) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 1130493675819008012) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929188018558074372242) (lf 1062968268442927112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2072701)) (node (node (lf 1543675923) (lf 116558836432926) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 747682760361295894) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826971) (lf 17181081620) (lf 1826971) (lf 1826971)) (lf 3440927)) (node (node (lf 101715094462601) (lf 1135001672419491884) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 1098969578946330662) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 17181573200) (lf 1925315) (lf 1925315)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 13690830883) (lf 1543577607) (lf 1543577607)) (node (lf 26940786647049) (lf 14362001486) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529805) (lf 17181925622) (lf 7315529805) (lf 7315529805)) (node (lf 16040935654) (lf 140751985492038) (lf 16040935654) (lf 16040935654))) (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 1130534357749841932) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 16509927436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 25636487262)) (node (node (lf 5704687637) (lf 810740296735686696) (lf 5704687637) (lf 5704687637)) (node (lf 3825623063) (lf 16845684774) (lf 3825623063) (lf 3825623063)) (node (lf 15101305045) (lf 108861718052886) (lf 15101305045) (lf 15101305045)) (lf 3359023)) (node (node (lf 156136825323532) (lf 112161863598126) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 130852286480432) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 17181868148) (lf 15638241445) (lf 15638241445)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 7527028265980833103888) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 10402988040) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523106831) (lf 129751499767816) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679221) (lf 17181884632) (lf 7852679221) (lf 7852679221))) (node (node (lf 87420906365063) (lf 6346436652957855711262) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 138003205963790) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 114358739402766) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 2080579607) (lf 8265060171711282511912) (lf 2080579607) (lf 2080579607)) (node (lf 466985) (lf 16846323828) (lf 466985) (lf 466985)) (node (lf 15101321375) (lf 11140464678) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 319523) (lf 1135006070465953844) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 140754334187576) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 9003056033251550101540) (lf 16577847527) (lf 16577847527)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 918813493921341456) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 7896161332227578953792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504854511622) (lf 1130534362313244752) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726059) (lf 1071957873766367280) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001391241) (lf 116557896908816) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 1130534357481406472) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1098953083654111240) (lf 123709085556881) (lf 123709085556881)) (lf 135805928259798)) (node (node (lf 44533509398537) (lf 8265006123018195828766) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 1130512368053829652) (lf 29140480991253) (lf 29140480991253)) (node (lf 778323) (lf 1153052356020912142) (lf 778323) (lf 778323)) (lf 3277077)) (node (node (lf 1253401) (lf 8265006130714777223212) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 137999849750566) (lf 417835) (lf 417835)) (node (lf 843811) (lf 114362497499206) (lf 843811) (lf 843811)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 918841538447507508) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 15033172040) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 135255500742760) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 972886383511781432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 774702704026288152) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 137998104920076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7852433429) (lf 1153049057083326472) (lf 7852433429) (lf 7852433429)) (lf 1711436585126035516)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 891797948437413910) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056395) (lf 7674674278363839266836) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 119307280490633) (lf 117659287601196) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056347) (lf 140748629696550) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 16376332404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 117661971955796) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 81372987424776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040902830) (lf 1044953874765250640) (lf 16040902830) (lf 16040902830))) (node (node (lf 918828891648401546) (lf 112160387203096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11142328842871013425166) (lf 698139315632504846) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1540282755446358086) (lf 135249325850636) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 141304157438144)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (node (lf 170428060811286) (lf 13288824902) (lf 170428060811286) (lf 170428060811286)) (node (lf 16980353237) (lf 129752439291926) (lf 16980353237) (lf 16980353237)) (lf 3211569)) (node (node (lf 1302559) (lf 8265096203806836424750) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 16846340144) (lf 16980091061) (lf 16980091061)) (node (lf 1099008067021611172) (lf 972868789983297572) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3309929))) (node (node (node (lf 22541666230281) (lf 6641602564839673528336) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468516) (lf 747682759421771784) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61029271330887) (lf 17180983304) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389566549) (lf 1153052362329145452) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938911367) (lf 7822176178857304195102) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055115281) (lf 1071941932995690510) (lf 26941055115281) (lf 26941055115281)) (node (lf 8191327264458147414166) (lf 16509943822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 47830836371475) (lf 8265096200508301541416) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825639465) (lf 2097403) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348688) (lf 16510140454) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425)) (node (node (lf 1368227) (lf 7896161325630509187124) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 138003206422598) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1044926379994775590) (lf 16577781927) (lf 16577781927)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 92369916067880) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 140754334384208) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 135253889515568) (lf 1941613) (lf 1941613))) (node (node (lf 756688309476966532) (lf 6420178589958019465240) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 140747891343368) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097808) (lf 7674737322161552801800) (lf 15034097808) (lf 15034097808)) (lf 16577773782)) (node (node (lf 114908697059469) (lf 10603790366) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 1044920335634071572) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 9932505108) (lf 1827037) (lf 1827037)) (lf 3375389)) (node (node (lf 31337759285257) (lf 11543314476) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 936839992360697894) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 130855172161606) (lf 1990885) (lf 1990885)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 1008913531800387648) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 8265096220299510841420) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 1130537662727225452) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413527748780) (lf 8781713129760258621496) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42334217707533) (lf 8264925054926368129048) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 1130512367516958732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319253) (lf 90169349013516) (lf 134704470319253) (lf 134704470319253)) (lf 141304224653533)) (node (node (lf 1220629) (lf 774711500119310376) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 138003206029334) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389402717) (lf 8560181044298291658772) (lf 8389402717) (lf 8389402717)) (lf 3162407)) (node (node (lf 972861642219094152) (lf 810743595673223214) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532541) (lf 108862053597232) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 134155988795496) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 6420151563962208682000) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 9298167937122211463254) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510062301325) (lf 90169080578056) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662515) (lf 135254427435088) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603766799) (lf 10201186328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 747682759824424974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 972891878117212172) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 810731505810817156) (lf 918826688061177896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 1769627) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 1108016360284078102) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 1288081172555022350) (lf 9298167915131978907694) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 1130517868027969592) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 1153012775078117412) (lf 7047274535) (lf 7047274535)) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 94567664025616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 828747552714588168) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9002749773083725561864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727329169461)) (node (node (lf 783713206245908618) (lf 8264916051025648255006) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11215841098488869093392) (lf 698140415546802196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 972868788506902542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 118207768879251) (lf 123156577386536) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 828752501791981604) (lf 3825541145) (lf 3825541145)) (node (lf 123709890961617) (lf 1769520) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 1071965573368102982) (lf 1663171) (lf 1663171)) (node (lf 7047028777) (lf 8560118003799113007142) (lf 7047028777) (lf 7047028777)) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 783720904101576748) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 112155421147208) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028807) (lf 130856380489838) (lf 7047028807) (lf 7047028807)) (node (lf 13429720636300764741676) (lf 16510550064) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9814001136676590682123) (lf 86871619387416) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 90671650296583557193433100) (lf 1130484879725854732) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309199059) (lf 972891877848776712) (lf 16309199059) (lf 16309199059)) (lf 25233784888)) (node (node (lf 936828446616682632) (lf 963857187447881758) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 138005219278868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 127553281785876) (lf 1810587) (lf 1810587)) (lf 3490077)) (node (node (lf 1261038683667218440) (lf 112161729380396) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564843) (lf 1044926383417786406) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 127557308317776) (lf 1990887) (lf 1990887)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 10939383880) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 138552156323916) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 140753461534830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927759) (lf 1107999870830641222) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787531) (lf 98966247473176) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 1044920335097200652) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269854716114) (lf 114358605185036) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9335178535360133824700)) (node (node (lf 3556974613) (lf 7527055300772736909352) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 138005219295254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761941) (lf 1153055654958497812) (lf 761941) (lf 761941)) (lf 3326247)) (node (node (lf 1302683) (lf 8265006131814288850990) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 16846094384) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 16510713964) (lf 7852564517) (lf 7852564517)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 711647910793822224) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 1130480481410842632) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062963875027697804) (lf 108860778528776) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224480056519836713138) (lf 1099005866923688040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81604190059559036492267526) (lf 117657945423896) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 1130512367651176462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 1071975467966119948) (lf 122610110881943) (lf 122610110881943)) (lf 3252619)) (node (node (lf 954862087049461892) (lf 1008898681950765096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 15838961772) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 127554355527716) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 999903581552459926) (lf 105565196386356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187618913452080) (lf 1130533261190987832) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040927463) (lf 140748494602276) (lf 16040927463) (lf 16040927463)) (lf 3482023))) (node (node (node (lf 79791760605869320014209030) (lf 95667175669776) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745468587) (lf 936833943771676680) (lf 11745468587) (lf 11745468587)) (node (lf 44535523156041) (lf 7674593206973476683784) (lf 44535523156041) (lf 44535523156041)) (lf 139104664461493)) (node (node (lf 9346855575561) (lf 7895990176750040891422) (lf 9346855575561) (lf 9346855575561)) (node (lf 434227) (lf 738675560972320788) (lf 434227) (lf 434227)) (node (lf 123709622493337) (lf 1071934784022118414) (lf 123709622493337) (lf 123709622493337)) (lf 3490059)) (node (node (lf 118208171532435) (lf 8264925065921484406828) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288604825) (lf 1044925283906158628) (lf 106115288604825) (lf 106115288604825)) (node (lf 1013431976714764496) (lf 16375513136) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195205)) (node (node (lf 99517413531813) (lf 12885491776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270788) (lf 138005219688518) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 128108541542568) (lf 1153035864956862502) (lf 128108541542568) (lf 128108541542568)) (lf 3383707))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3539327) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 99517413499013) (lf 963875879145553984) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1130531063778312272) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 1153052357631524902) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 9664266256) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 1130531058946473992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388905489) (lf 891787497708060680) (lf 44535388905489) (lf 44535388905489)) (lf 1103514964915290292)) (node (node (lf 26939175837705) (lf 98966650126366) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308920467) (lf 137998641790996) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 1071975468100337678) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 963853893275631750) (lf 98967589650476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 864792845361676440) (lf 135250937339940) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 843877) (lf 127555697705016) (lf 843877) (lf 843877)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 95668451000366) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 14227767368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1071984265065775208) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 135256305729584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 8264898033328603856920) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 747682759690207244) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 1071975467697684488) (lf 1744981) (lf 1744981)) (lf 1711436585663037532)) (node (node (lf 10134659219) (lf 117658348077086) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 85222217875478) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 6789149498030877360148) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 119307280507017) (lf 7896161321232462676012) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056371) (lf 1130537658029604902) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 15571026024) (lf 1925283) (lf 1925283)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 1335374) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 15033172046) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448781) (lf 6051171642093026263048) (lf 5436448781) (lf 5436448781)) (node (lf 131407344877742) (lf 1108013064970371142) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774698310208405636) (lf 954846689523990552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142049619144025096206) (lf 1098963530625744908) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1098999269854716052) (lf 17181016076) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 141304224555201)) (node (node (lf 83418980840614172431630340) (lf 7527082322370501181480) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825524759) (lf 1269808) (lf 3825524759) (lf 3825524759)) (node (lf 15101305037) (lf 114359276273686) (lf 15101305037) (lf 15101305037)) (lf 3408175)) (node (node (lf 156136825651220) (lf 963865983540903982) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 134150821412912) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 2097398) (lf 16443613413) (lf 16443613413)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 756683907470262288) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 16845438984) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 130851011411976) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415253) (lf 1108016365787005032) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 96216999387271) (lf 6420223629252828135454) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189333009) (lf 1044920335231418382) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116164759) (lf 14496677902) (lf 135804116164759) (lf 135804116164759)) (lf 3449251)) (node (node (lf 47830836387863) (lf 112161460944936) (lf 47830836387863) (lf 47830836387863)) (node (lf 466969) (lf 2015387) (lf 466969) (lf 466969)) (node (lf 14967038111) (lf 101166210285606) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 352291) (lf 112162266251316) (lf 352291) (lf 352291)) (node (lf 141300197728441) (lf 936857584546742342) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1153049058962374692) (lf 16040911047) (lf 16040911047)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 918841536031588368) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 8265096213702441074752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 1130537660848177232) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 135252278706224) (lf 16040943819) (lf 16040943819))) (node (node (lf 6198790635083801870468) (lf 117657408552976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 1098963530357309448) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097868) (lf 140746615554056) (lf 15034097868) (lf 15034097868)) (lf 16577872102)) (node (node (lf 10035244958226898321416) (lf 105563719991326) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412517) (lf 936833944576983060) (lf 64324987412517) (lf 64324987412517)) (node (lf 778315) (lf 140753998299150) (lf 778315) (lf 778315)) (lf 3408153)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (node (lf 172627352502314) (lf 828753601303609382) (lf 172627352502314) (lf 172627352502314)) (node (lf 13060808272824844976162) (lf 14497136710) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3375437))) (node (node (node (lf 172037) (lf 1008913530995081268) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 16912449608) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 138005219967080) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1153035866164822072) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3020005387) (lf 8264916047727113371672) (lf 3020005387) (lf 3020005387)) (node (lf 1062944631225090188) (lf 828747552983023628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879316) (lf 140753998249992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14020088509751603462204)) (node (node (lf 14161207443) (lf 6420241649148895789096) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1130512368188047382) (lf 101716973625493) (lf 101716973625493)) (node (lf 1663131) (lf 8560117993903508357140) (lf 1663131) (lf 1663131)) (lf 3227941)) (node (node (lf 119309428007061) (lf 123156845821996) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 140754334040102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 2015448) (lf 1876069) (lf 1876069)) (lf 3391835))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 123159530176596) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323595) (lf 7305577260705321746440) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 1062968273274765392) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891447050372) (lf 9298077831044803428376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 698140415144149006) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540282755446358038) (lf 8707691942095406694412) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141304157438144)) (node (node (lf 117108257235077) (lf 9297969753449839362088) (lf 117108257235077) (lf 117108257235077)) (node (lf 170428060712982) (lf 16845946950) (lf 170428060712982) (lf 170428060712982)) (node (lf 16980353229) (lf 16510009366) (lf 16980353229) (lf 16980353229)) (lf 3244337)) (node (node (lf 157232243326990) (lf 116559910174766) (lf 157232243326990) (lf 157232243326990)) (node (lf 16980091053) (lf 891813891691561016) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 8560036937906308562980) (lf 1892455) (lf 1892455)) (lf 3342697))) (node (node (node (lf 40133852274697) (lf 774698305577123856) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 1130494775062216712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 52232104501263) (lf 738665108900970504) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566517) (lf 140753999085678) (lf 8389566517) (lf 8389566517))) (node (node (lf 6420178585566483398790) (lf 8264898036627138740254) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416605713) (lf 1130534357884059662) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798002144061571222) (lf 17181032462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3383707)) (node (node (lf 5838659603) (lf 116559507521576) (lf 5838659603) (lf 5838659603)) (node (lf 3825639449) (lf 747687708499165220) (lf 3825639449) (lf 3825639449)) (node (lf 123710025179345) (lf 17181229094) (lf 123710025179345) (lf 123710025179345)) (lf 3408193)) (node (node (lf 1400995) (lf 8265096207105371308084) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 1044943975603830854) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 1098969576328527910) (lf 15503777959) (lf 15503777959)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 107213658587176) (lf 1204363) (lf 1204363)) (node (lf 3154452519) (lf 123158187999296) (lf 3154452519) (lf 3154452519)) (node (lf 1035945575395639430) (lf 127557845606504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 140751447654448) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 756688309946753158) (lf 7526983234382605828120) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59926672416805) (lf 140754333794312) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 972886380290555912) (lf 1728595) (lf 1728595)) (lf 135805928259798)) (node (node (lf 114908697059465) (lf 7896125284738862252062) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 1130531059751780372) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 101165002326036) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 10330428896601853558792) (lf 918828887218683948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548443) (lf 1130517866820010022) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 16510402630) (lf 1876163) (lf 1876163)) (lf 3539277))) (node (node (node (lf 11074084997) (lf 112155286896675) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 116561923440716) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 1099009161364930670) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1108016362565779512) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 95667712540696) (lf 5167751181) (lf 5167751181)) (node (lf 1433647) (lf 936833944040112140) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 9395634188) (lf 134705007239381) (lf 134705007239381)) (lf 9445872513900345131196)) (node (node (lf 1677893651) (lf 8264916056523206393896) (lf 1677893651) (lf 1677893651)) (node (lf 134702322458773) (lf 1044920335768289302) (lf 134702322458773) (lf 134702322458773)) (node (lf 794717) (lf 8560226080294565445652) (lf 794717) (lf 794717)) (lf 3211559)) (node (node (lf 972878684850667668) (lf 7822230230848925761582) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389140541) (lf 138001997414448) (lf 8389140541) (lf 8389140541)) (node (lf 893029) (lf 16510681192) (lf 893029) (lf 893029)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 684626313432203280) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 138552827412566) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323533) (lf 91268592222216) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 1108013065641459792) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789811215) (lf 1134990677303214104) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071952929991475342) (lf 85221681004558) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748119) (lf 1153035863212032012) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 954846693886673028) (lf 92364211814440) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639465) (lf 2056408) (lf 3825639465) (lf 3825639465)) (node (lf 6376054863) (lf 91270471270436) (lf 6376054863) (lf 6376054863)) (lf 3506485)) (node (node (lf 105014031999119) (lf 138550143057966) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565935485086) (lf 138003206307896) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449927751) (lf 828752495148138532) (lf 7449927751) (lf 7449927751)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 783705504831881232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 1130504670667014152) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 1107975677413720072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664576213)) (node (node (lf 783713206245908614) (lf 94568603549726) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11215908654132681310224) (lf 1130485979774369812) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709622509781) (lf 8560036925811680657422) (lf 123709622509781) (lf 123709622509781)) (lf 3293449)) (node (node (lf 87421443301511) (lf 9298167911833444024360) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703145) (lf 891802896575283236) (lf 106115288703145) (lf 106115288703145)) (node (lf 141302345474265) (lf 15570108464) (lf 141302345474265) (lf 141302345474265)) (lf 3522881)) (node (node (lf 88255274378863047984037892) (lf 123157382692916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1130534361642156102) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 972886382303821862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 94568939323436) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 13690830920) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528713) (lf 138004682965102) (lf 4899528713) (lf 4899528713)) (node (lf 13429788191944442740780) (lf 17181638704) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9597722763) (lf 6641584554839210524696) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 698140415009931276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 8560226073697495678984) (lf 14295916691) (lf 14295916691)) (lf 2072827)) (node (node (lf 114358941237388) (lf 1008893184392675358) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025196665124454420) (lf 140754333892628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827027) (lf 129752305074196) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 1261038683667202056) (lf 963864884029276204) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564827) (lf 1130531060959739942) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 129756331606096) (lf 1892547) (lf 1892547)) (lf 3211601))) (node (node (node (lf 738671712145571973) (lf 13086867528) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57728185999399) (lf 963886874261880910) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 140754334629998) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 1044953874094161990) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743109) (lf 7527136356769936703512) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 1130531059214909452) (lf 61026184060943) (lf 61026184060943)) (node (lf 990910679573217428) (lf 127552744914956) (lf 990910679573217428) (lf 990910679573217428)) (lf 3129454)) (node (node (lf 5704458261) (lf 783718699374067752) (lf 5704458261) (lf 5704458261)) (node (lf 9002839869819446395028) (lf 11007123492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 90170020102166) (lf 8389369933) (lf 8389369933)) (lf 3375405)) (node (node (lf 1269907) (lf 105564793733166) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 127553751547952) (lf 499757) (lf 499757)) (node (lf 827429) (lf 16510730350) (lf 827429) (lf 827429)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 7526983229984559317008) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 698136016694919176) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970472097464460) (lf 114358336749576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 135255501242472) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 123155503644696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 936833944174329870) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415303) (lf 1153051256375050252) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 954862087250813060) (lf 11274879016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543129) (lf 15973179502) (lf 4362543129) (lf 4362543129)) (node (lf 6375989279) (lf 129753378816036) (lf 6375989279) (lf 6375989279)) (lf 3506487)) (node (node (lf 999903581552459918) (lf 918833285130944564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223011896) (lf 1071957876786708536) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577798375) (lf 8560118002699601379364) (lf 16577798375) (lf 16577798375)) (lf 3252619))) (node (node (node (lf 79791760605869320014209028) (lf 98965710602256) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611234443) (lf 1130517864806744072) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412365) (lf 972868788104249352) (lf 53331750412365) (lf 53331750412365)) (lf 139104664330421)) (node (node (lf 26939175854093) (lf 8264925058224903012382) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717953587) (lf 1130493676355878932) (lf 7717953587) (lf 7717953587)) (node (lf 123159866687700) (lf 140747018207246) (lf 123159866687700) (lf 123159866687700)) (lf 3195149)) (node (node (lf 118208171532423) (lf 95669054717996) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532881064) (lf 1130531060825522212) (lf 105565532881064) (lf 105565532881064)) (node (lf 1153045214564942040) (lf 2015280) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227973)) (node (node (lf 95119098552453) (lf 7896125303430559924288) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259950292996) (lf 140754334302278) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 128108541542568) (lf 1044953871946678310) (lf 128108541542568) (lf 128108541542568)) (lf 3408255))))) (node (node (node (node (node (lf 1106053) (lf 89619861930000) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 1008911876090347584) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106405347334) (lf 1130533262801600592) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040960235) (lf 1044936275599491120) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454789) (lf 112159850332176) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 1130533257969762312) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 118756382998536) (lf 53331750363153) (lf 53331750363153)) (lf 9298262528114529304756)) (node (node (lf 44531361882121) (lf 864777995108745246) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089970077883973778) (lf 828747553519894548) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761939) (lf 140751985033230) (lf 761939) (lf 761939)) (lf 3408145)) (node (node (lf 963857191877664902) (lf 9297969755648862617644) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499763) (lf 138005219409956) (lf 499763) (lf 499763)) (node (lf 876645) (lf 16510287928) (lf 876645) (lf 876645)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 107214061289518) (lf 2483134469) (lf 2483134469)) (node (lf 1035920284480454790) (lf 1135023662652096584) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416009) (lf 1130534363923857512) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 17181884464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 92369177608216) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 1130494775330652172) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433491) (lf 135254426845192) (lf 7852433491) (lf 7852433491)) (lf 1711436585663037500)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 137998776008726) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056403) (lf 828743699055116308) (lf 2056403) (lf 2056403)) (lf 3490079)) (node (node (lf 119309428007063) (lf 8265096202707324796972) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 135251071557670) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 15839461484) (lf 1990851) (lf 1990851)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 1597518) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 1135030259721961550) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 6124958618387998687240) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 1153049061244076102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918813498284261508) (lf 10201137176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328842871013457958) (lf 1130537656284774412) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1761367) (lf 6789140486433576091660) (lf 1761367) (lf 1761367)) (lf 17249042656)) (node (node (lf 99516071190675) (lf 7822230227550390878248) (lf 99516071190675) (lf 99516071190675)) (node (lf 3422871575) (lf 2056240) (lf 3422871575) (lf 3422871575)) (node (lf 16980386013) (lf 14496743446) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 156136825651212) (lf 1008901980485697582) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 138005084799024) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 747687701318516772) (lf 15906676901) (lf 15906676901)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 738675560167014408) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 134149546344456) (lf 61028197556295) (lf 61028197556295)) (node (lf 64329148440629) (lf 1153052362060709992) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96217938927759) (lf 756691603649003550) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622097) (lf 1130531059349127182) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116066455) (lf 130851414065166) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 5838675991) (lf 1008898681950814248) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 2056438) (lf 35737953542169) (lf 35737953542169)) (node (lf 123160269340830) (lf 127554489745446) (lf 123160269340830) (lf 123160269340830)) (lf 3522875)) (node (node (lf 417827) (lf 1008905279020580916) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 1130517868967493702) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 828753594659766310) (lf 16040911015) (lf 16040911015)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 774711505823563816) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 116561118134336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121538) (lf 135253890130000) (lf 126458200121538) (lf 126458200121538)) (node (lf 15772246187) (lf 1044943972181000240) (lf 15772246187) (lf 15772246187))) (node (node (lf 684626317392527492) (lf 123154966773776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 1130537656016338952) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027423888) (lf 7305739390291907379208) (lf 14027423888) (lf 14027423888)) (lf 16577872086)) (node (node (lf 10035389090457605750796) (lf 86866653675550) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 1130517865612050452) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 82473304375316) (lf 680011) (lf 680011)) (lf 3424537)) (node (node (lf 31337759301653) (lf 918828887084433452) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 891803996086911014) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 127556637229126) (lf 1892581) (lf 1892581)) (lf 3391821))) (node (node (node (lf 303109) (lf 12080021539) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 1008918473160114252) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 140754334580840) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930401964) (lf 1044953873154637880) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3020038157) (lf 94568200896536) (lf 3020038157) (lf 3020038157)) (node (lf 1062952877763674252) (lf 1130504670935449612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771155) (lf 78074720927756) (lf 134704738771155) (lf 134704738771155)) (lf 141304224719085)) (node (node (lf 14161436819) (lf 774711499716657192) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 936833944711200790) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956932425629850) (lf 8781478922788425629716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861)) (node (node (lf 119309428007049) (lf 9298167914032467279916) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 101165472088112) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 2097368) (lf 7315726437) (lf 7315726437)) (lf 3440987))) (node (node (node (lf 2617434119) (lf 1135030264486920288) (lf 2617434119) (lf 2617434119)) (node (lf 57728186064937) (lf 138552693194836) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082829) (lf 7674512142180183867400) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 1071975472529522768) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891648401540) (lf 963853888912998424) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458745999) (lf 10403037198) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540282755446259734) (lf 8781478918390379118604) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 17248813248)) (node (node (lf 117110136316053) (lf 8265006128515753967656) (lf 117110136316053) (lf 117110136316053)) (node (lf 170427658059798) (lf 13959913552) (lf 170427658059798) (lf 170427658059798)) (node (lf 1826911) (lf 17181098006) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 157236471259158) (lf 117659421818926) (lf 157236471259158) (lf 157236471259158)) (node (lf 12953575599) (lf 1130512370469748792) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 9002758795676143108132) (lf 7449944167) (lf 7449944167)) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 7527046280379342618640) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 85221278351368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197523471) (lf 972867688592605192) (lf 61028197523471) (lf 61028197523471)) (lf 7852564533)) (node (node (lf 711647915559436422) (lf 92369580261406) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416572945) (lf 135250333253646) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076770979996205891734) (lf 6125057700878335901710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 5838725143) (lf 9298113868637915480104) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 1130494776941264932) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490649) (lf 12348489776) (lf 141302345490649) (lf 141302345490649)) (lf 3440961)) (node (node (lf 1466531) (lf 116560312827956) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 1130531063107223622) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870068535266164902) (lf 135251070681126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 918841537642201128) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 9298167925027583557696) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 138004280311912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792233005) (lf 127557845188656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 756688309946753156) (lf 711652309242986520) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59926672416781) (lf 698136016963354636) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 8560181037701221892104) (lf 5839167571) (lf 5839167571)) (lf 7852597305)) (node (node (lf 114908697043081) (lf 8265060166213724373022) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 1130533258775068692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 114359142055956) (lf 1810635) (lf 1810635)) (lf 3440925)) (node (node (lf 1261021641035644936) (lf 7822338316140471222316) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056381) (lf 118758397141030) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 17181491270) (lf 1876131) (lf 1876131)) (lf 3408207))) (node (node (node (lf 10000375941) (lf 112161125400648) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 117661435084876) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 135255903395950) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 972891882009526342) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017446539126980612) (lf 7084360455804573614104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 1130517865075179532) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510599237781) (lf 101164465455116) (lf 121510599237781) (lf 121510599237781)) (lf 9445872513900345000124)) (node (node (lf 3556941843) (lf 94569274638376) (lf 3556941843) (lf 3556941843)) (node (lf 6936804533563976614036) (lf 1130531059885998102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820749) (lf 1153035863748902932) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 972878684850667656) (lf 8264952088618760306734) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 114359611818032) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 17181769832) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 138553498501216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298815690) (lf 9127198728) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577880243) (lf 1153055658985029712) (lf 16577880243) (lf 16577880243))) (node (node (lf 43433863553039) (lf 116558433779736) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664260750) (lf 828747553117241358) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881991) (lf 1044953870201847820) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)) (node (node (lf 954862087250813074) (lf 954855485617012776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639449) (lf 15570526312) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 11006246948) (lf 778327) (lf 778327)) (lf 3359031)) (node (node (lf 855771350710796430) (lf 7896071253637961613364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1044936279022436408) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1044925280483147812) (lf 7449927719) (lf 7449927719)) (lf 3211631))) (node (node (node (lf 79791760605864921497911300) (lf 7527055287578597376016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251147) (lf 891797947497889800) (lf 3020251147) (lf 3020251147)) (node (lf 100949364644900102929432590) (lf 1153011673687425032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104664576181)) (node (node (lf 783713206178758790) (lf 783713201413275678) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11215908654132547092496) (lf 10403086356) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311441764505) (lf 1153012773601722382) (lf 119311441764505) (lf 119311441764505)) (lf 3326217)) (node (node (lf 118208171548823) (lf 138549740404776) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 1130512369127571492) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474257) (lf 15838576688) (lf 141302345474257) (lf 141302345474257)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 9298167918430513791028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704884297) (lf 1098987171132375110) (lf 5704884297) (lf 5704884297)) (node (lf 15638249700) (lf 972891879862042662) (lf 15638249700) (lf 15638249700)) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 107213927022636) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774343) (lf 116553870327880) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874311) (lf 138005085618292) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 1099005860212703280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 7084306412609045069848) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 10403020812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 1153035862943596552) (lf 16309215443) (lf 16309215443)) (lf 2056435)) (node (node (lf 114358941237384) (lf 10603839518) (lf 114358941237384) (lf 114358941237384)) (node (lf 101716973740197) (lf 10403102742) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 134150351650836) (lf 1827019) (lf 1827019)) (lf 3359007)) (node (node (lf 84122774184073) (lf 1008900880974069804) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 1130533259983028262) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 130855843250256) (lf 1892515) (lf 1892515)) (lf 3244369))) (node (node (node (lf 1105927) (lf 1335368) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 14227767374) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996941) (lf 140754334679156) (lf 5167996941) (lf 5167996941)) (node (lf 7449731119) (lf 1071975471858434118) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787525) (lf 864774696573861912) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810471) (lf 1130533258238197772) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834406036) (lf 129751768203276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3129438)) (node (node (lf 46732801155093) (lf 8264925063722461151272) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 16845668388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761933) (lf 10066722838) (lf 761933) (lf 761933)) (lf 3391789)) (node (node (lf 1269899) (lf 95662746697774) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 138004279394352) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 17181818990) (lf 15906709733) (lf 15906709733)) (lf 3195235))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 698139315229851656) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815628) (lf 14496628744) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8389566579) (lf 140753059381352) (lf 8389566579) (lf 8389566579))) (node (node (lf 87420906365067) (lf 9298167903037351002136) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622125) (lf 1130517865209397262) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 91268994875406) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 1237015) (lf 1134999473396187176) (lf 1237015) (lf 1237015)) (node (lf 532537) (lf 16846274670) (lf 532537) (lf 532537)) (node (lf 778271) (lf 16510124068) (lf 778271) (lf 778271)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 954862082686779444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011888) (lf 1130534360702631992) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257863) (lf 8707691955289546227748) (lf 15638257863) (lf 15638257863)) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 118757658787848) (lf 15772000427) (lf 15772000427)) (node (lf 44535523155985) (lf 8560036922513145774088) (lf 44535523155985) (lf 44535523155985)) (lf 1135041812513980628)) (node (node (lf 26939175854089) (lf 95668115193886) (lf 26939175854089) (lf 26939175854089)) (node (lf 942131) (lf 747682760227078164) (lf 942131) (lf 942131)) (node (lf 119311374647448) (lf 972886380693209102) (lf 119311374647448) (lf 119311374647448)) (lf 3244301)) (node (node (lf 711652314142883974) (lf 810742495758942252) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105565532881048) (lf 1130533259848810532) (lf 105565532881048) (lf 105565532881048)) (node (lf 1153045214564942032) (lf 2097200) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293509)) (node (node (lf 125905692598437) (lf 8265060184905422045248) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487163908) (lf 118761215713360) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15638249640) (lf 1071975469710950438) (lf 15638249640) (lf 15638249640)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p29596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc0634f9b813a03ba190c32102a53e660f6827d00311e0e02387829f2f176c3214f95879e0f9a730c5d9080d38c673086971c613e4e2f286429f2301442044f8f872a0e9c1544f8d83d6179c2d54f8b9d321bba7c4c12d09aa128a7c3c5e70c853e1613082a89f070ad43244f8180ee1cae3958f7f8fd21bc23a6c7dd0e993df62fa82191ef73a643e247498fce1d223c1c40700ee1e0c3f386ee9ef3004400a80ee9eef09ec1684f758cda19ac4a346558b561a7c32a852e9ee7176c2fc4f718be625427b7c7f10fc71a64372c6e50fc5356e3f387829aab3dbc6aa8d67045a356a6aac245047235527b7cd571aea08cc6b14f6d8a3614b422c41f583c207d27b5c055011d3da616886469ecf086c3234f658bb617da7b1c1eb0bce16ac00982269eb71a7c7ad4f61910a17cc4334f5f8b6210941fe4f5d8dfe1cb27adc6510a5d3d6618785b3005607da657ccaf021203f46714caf995e040c65d4f578cfa1ada067c12502a9032e0658009019d3d560b181ce9ea703640e846758cf219d42d546d9877e185c35541db8376076a35cc4cd07df3bfc391415d8a9a1ae20abc157001605721f6c1e9006a17241978261041d025e1f7838f07d9025604b800701291b5e00286d90dad3d46306843a882f018c20b47b79cfe1eda387c7e50e1d105e1f884e70bd2105a7a7c2590bf53d2e0f5825d044d35c602381051e9635c27a6c5b303e93d2e0828045007e3d2a79dc3f11e753d2e7908d629e9300540c0441187e210427a3c4990a5d3d1613d82a88fab1f9c3ea4aed95da2bac2974f439e821f1a3bfc7b50efd3d063f4872a8d23193c3484f3f86120dfa208c4df08213cf62ef8f309e77137c20a4f39824e0eb279bc03b066a0562398c4dd0d211b8e3718730815306fc0544f35814a03ba799c3f108213cc61f884129e5f1794796c5ed05a53c861f88f209e570e2456a4f29802a0622793c63505ad3c962398e958dce1c923ccce950f313c8e30386429e4317b42094f1f8bd6089a78ec1eb04513c6e095817e9e3304940bf4f178292053400c4f1584f60b5a789c54909793c461f884169e1f07ac2f682288fb3184c14e46ff8fba1bfa385c7d90e151f463ee87d09e1b193c33f4f0b94ae189c4d64f098d3a1ae2783c7e90ef53c162f682269e071c543dc46e78dce1e6239fc7ef0e7d3c063f687b88f471e8c3fd87ea8f531eec3d44eff8dca1e9a77ec7a90f761d723fcc77f0f6a1cba3dec54d08b91d1e1e2861c8ddb1d4c3f287168a131dec3f487c6871306ec0df80ee821f122c23c87bd021e221451089c101ae156c31f86c10ff2200437686e70ed61fac3a3879908ea142477e89fb05ce0b241c483de9dfb1b145168efb13c239ec4ae82e5042a0b2a77dc66d07761aa277cc6070c553bde1a883e69deb1d4c3f287f09de71fe43fd874e9de309ec1694eef8bba17da776c27b0c4a07fc1554eeb8b821a042cd85f68c03163c34645ff9b4a1a5c6c141dd8bfe163c300410f821e1b143de848b0af215c42a281dc9dd3166c2d086429dcf163c2c886429dcb39c43fa4ee38e261fac767c1c70d5602ac309861c9d6b178c34641dd944228b42ad81dd1d9e1c9c48941dd8376076c0ee80e91d6a3b7c1e08841107e3a84760865d0cd627845128ee1003204b409284be9dc305442624ea386b23a8a76fc6bf1dbb39fc3f54edb8fda3b0276cc3c507cd3b061dc8ec09daf0f1476ac37b07cd39e61bb8e789d9707b40f783ac821f27ec24583b3021e3b2c7688a2112ba156c75c89e106d23b4e1ee87718ed61b6e37687f90d7d1ac676a83dc821f15142b8857909161ef43648ed31af61ac43578885021e02ac05789930c3b09ec157410f968a1a7421e8479196a113c29786511aee16d45a286a30d3a043c30e89930fa209ec15586db075a17243be83270d0a12941fc410f8766221405783df0ee21b9c384810f01a23a2c7674ed59ce61b02769c65d1d9235cc768c88505da264a767c885144203544894ecd886e14ba765c2ef11093b2634e83cd0c4e1aea763c1b3064206da762c053012200240774ec38dda1d5c1a54ec18a8219b43544ebf9d4a0f7275ec76d0e2b1fbc38a4ebb9d4a0f6a75cc3c904f607ec75b845505553ade0fd83c905513ad607581dc9d6704b40ed47518fde1d42404c3f307ea14ba403c809100e0062758c2fb06353abe24b84cc9d5b0c7c7544eab838a1aa4099865d097d3aa613d83c907593a9e2a081c49d4b1fb43b6485b9106036442d4ea385f60d2a750c5410d513a7e0a781b89d3b17042fb4e9b8e523a663f387328f7b122c44287bd1d320f4c51089c106be0b9c325c55b0d7e39cc1f046498c9216643254e999442244c74bc0d50aba1c9e0e886e98e4e1ba440186be8f7b27ec51083d1079e244c07989c10c7e03546738ceb01eb178c32540f381e6003c07a4775900a0f6c375c6eb0ee91b5636a87bd0b193a563ed88009d271b0416488011d231f6c3a34e8f8abe1b023a1c7fb0e853a3609280189d1706ec0ee4e89893212fa3f6c7ef0fd93a1e3b5871f8ff61c7a742c1d11d07200c740c7bb0e4d39fe3fd87f89cfb1fe440086ed0dce1fac3cc86ab0a1211d273dc3751cf30f0c1f34e7787920aaa73ac3df1ce71fe43fd876a8ee70ecc16f83df015e1dcc0e38e718dd21c6a383c7150fde1c1a737c5510ad5) (ReplayFast.packedGroup 6 0x27a7fdc029088a12243ce879b1e0e356c7ed404d809a400c15e8ffaa0e30a0c2d5506f82620062836c2bd10f10a162cc8628813f027c142506b87a20faa829d0531b9941a625d8158a0cf176c831506588863d7a831c5bf0bf141862a184bc8fdf012c3f7505f8a8a115a6e6c0291b9941762dc83fe9223059c0b18910a0b7059c20450598b621f0282bc2b90431415628f857e8e6f0ae439b4ff987a2075a6eec5dd1ff137260b789c48d231774348423d847a37746e482391ba9414e3cf877ca0a3158c0ec503380b23cca5bbcb7516ee14ba36fc6df0e71408622283fc9fb70ff42c284069fab14247a64fc59e9a16c401687c71e0e0ffa7dbc5d31eae3a643e28f4c9efb17442034f5780960ae42e982189e9b16c42fa4ee18b7e17da6e6c4451ebd1fee02685d905721cee39d8e608fdf413c2ec82b90e751fa67738f648d173ba434547e78ac63a2a3f2c5db1e451cde06e873704311cee3c5873b043108f611e8dd7046a373211ec23d049e371a385c5e70449001638580048fbb17147ea4321837e0c823edc5eb0d191f0e0258fc48f83174c7be47bb8b5e40ca3dac3bf1f6d17fe2ff8daa8f6706b47ed47b18082408230cc0450c311eb60f08f4c8f271a747ab47778a923b820fcc1e103f107de0f081f68433078c10c471d8eee1c723b0c7bb0ec1026e3dd809a8ed31eec3c947118f761c42370c7690dc11bde3b486f68dbf1ed436f47898f6a1e2236ec7db0db91e463ed87908e131f6c38447538fca1d4a37dc7ef0df51be63f786f88f1f1fbc3c747638ff61d8a3abc7fb0ead1e7e3ee879e8dfb1fa437e46d38fce1b4a2c6c7c30b191eae3e0858c8a231ec428847638f5614423b0c7b30a211bee3d68510871b1d8c1c646f98ec20e3204dc6fb01351b7637c809a800b1b7400246d38da6001236fc6df00091b8637080049fa71abc2e28fd2a09f17640288463080d41362f2840ea00701348014fdd835a3f727dec4f51f793f060d78fc086830fc41a04f8987ea3e22730c0511cc13d461f98f5082bb1a740ae4f538aba3d4a7acc2491eb13b661e78ed88823018c2084f3b80c63cea098c1bd0261196e34f865a850b07b4142422583d60892111c1eb044510ee1f9843a842307a4108420f83d2083a105c1e9041508360f4820c844307ac11046118d42184235bc69d0d6d1ad634e86b4860f07bc18344a387ea128a104c1e9041107660dd81d883bf06ec0ef41d78376075a35dc69d0d753a861e08ea0a097018478f4f4b80c23d2a824c0651e1d3b262a68ec8a08f01340288ceea08b1264274504382e200622c3c0df00310ace2c38640855b0ab41c982b2a08317a47984f7d84723df281fc059207b1794798441587e2137420a47658c0e18a238dc71b071a1eec3b2503b84b640e602b822783d6179c11350378612056281ac05704b63c7a39dc7690e7540ce12785f48d17178c3454f7d83c60aec7be4f7b9ef617d23d3c5110f4e1332818c08d205f00240784fd99fb217d2816c1eb0bd6088a78fc1eb1e3d1e863f787a0a0573af41ec50298bd61a42813c1290a5d409607d80769fc717147f14fd783c63f5a811c4cb0f5f14443d3c7a70fca1eba810c5d30c31407e2d885cf0be940760828076a037182429750198c0e1abc31447cd8dee1f342fa50178f9a1bda80ac1a920093fce0318ff2a02712c429750118bbe104e1f8805908251f3e3f487ce8e031f9c380500f852e16d4224861aa01b1ccc179500b856a0bca7fbc1a71fed402600a80f6a00f06ac802c03301251d7e3fd875f07193f7e2ee85fd0b261a3230cc1e3046e3f7a302c6050c3101f62df807ca00717542378406a00306ac7ffc033011d3c16327868c898b07ac78244c1898214542624ffd880e3fee06e87050f0d1d262ee85f88e671d243994ff98bfa164c3454ff789c2060a7fac33109721a1230dc6050c353fce2ef8f3a9fe316742cf80189fdf0ad407847bf8fd21efc2c64fed83d6089a7f5c015019901f6303862c80f701ec000807c9fd3008c1ff4fe78bb6191a7eacfd50d5e09ec75b86329fcb13c43144fe38c9e1abc33f4fe18e2a1c827bfc28307591dee7bf877a9e9717847a54fdf857208627eec00700223f6e25c833102b1136e2f186950b42193226ac4db09aa14ba7eccd5b0f893f5e15d82189fab1abc7e9c62b09e3168433f44ef89de14742784fd180ca3c827e7c4f71f9b12642764321806e005404f832107591bd63da86f49f97069402a8092882b17a402c84149f9300c40888faa9f8f17042fe4f5983c23d627e2c1e30572086406d87378e6e1c163ee87049f87002c003817e881f0fc42074fc184ce02521a0c05f08250cf61a0839106793efe74181ce9f7b150c2b0857a9e0b01947824fbb82ee159427641879b06064c68c4183830e00440c14fb983d200e410446899a32360c0c78d468d0704940a946338d12164c341462f8c6616443174fb78a7a02cc36c8617053e1fcc3a0c7db0e813ed630386449f6702740624fb18c9e1a027d7c5a900313eb609281808f9b1da43e64fab813a0322349c69d0d951a3e347859b0d253ace0dd8eb30a5d08a60f585eb04513ea61e78f148b070e6c15545818b06144c2c04767900a0e343bb87669f4f0d2c3ff875b8fca1d6a7d2c58f0c893e8e15582b304fa031a7d0c5630af53e7e04e80c69f3b)) (q (ReplayFast.packedGroup 6 0xefc31f85390cd61b0c76e86a88ec31d84887913d22870fdc527513d8c2e268445789a90ab6442c1b2866b0d8644e634c912f8dca1ffa887c62f0c9239ac724853d1cca268451f88d30db219ac1b28f6e9ccb14f42ad910b1dbe1b62724ca490c7e27523b0c6490c5e28744c98a2d0f2a185c73546db87861a7435b8f090cee19ec31685990c12181c34685f70db615842be84f90ec228745108a250f2a10bc29b855b186e1b0c29787fd1c83125437d47619c821d841fb89c3119618fc1b28e651c6a0dd48874761939a235c31f83651cca38d41ba91188db7103c36d8a1d144228a45128795085e156c29b84970d861d8440146db8db6390651887e387ee28fa36dc6db14960fdc51b46db9c82270c1fb89cc851f0a3c36283c70916151c35b8f090b8a18b42d08685051e1b142a39131051e0f1c36285470d6e3c242e2848b0c5a16643b1840f0db6273c4d58a4313e618fc13a855b076e0bec89746db851e0f1c36285470d6e3c242e2848b0c5a16642d0868d0ec6181c304865d0d3a155c3f1874f1c921b6c4f0899313821e541db82fb04ea44be3b386c28db7390436d4e49934227a41db82fb06b20c6c18c81f312d204ec04b837b11a5390631f84051c911f8e2ab828f078e1b142a386b71e121714245862d0b32168434687630c121a7473f86c30f2a1f8c36dc6db13911f8e2ab8e7f0d8618fc4d089e904ea0edc89e4795944218fc4e04763879e0faa36dc40517f21b6c2b68e408db715f4257c4af0a5d0c7620284ce851f122c897831d1462279451d855b051d1a9e2ad8405092e132a147c3b705f60d6433686bf0ffa1d443f683190d4e0a3c37c431da25e1f8c21786db13f2156c1db84790a7e02d489c8a4f0a861e54225831d0e260724099813b11c213ec25e84950df61ff435f431d8a860edc17d87570ec61d7c24a828f063a15e427d84f5012e238452a835102ce0d2a18ec4bd097604cc32e81c90dda0c723cac543076e1e343ca87630e3a12540e481330276238427d84bc8db71f8c217912f08f214f430b855b016a112c36d878ca283156c35f513f8a3a12ea89ec2fb0ebd1f8e8978a490a7a27a436c87f106b219b43f151318ac244c289cc537076e44ec30b86730d5a1fd47389138a2770fdc5165139876e14dc05a8143039144de07387e6a26b13ec2a1857ca2670dec04b513189ea15f2897c48b133626844d889850a7a156c896cedf1df544ae07382d6a253084c1694e959d2a074a893c5e10445449637287f0a24700d40495121811604623d4c7a91005447e2f484128ed31da43fa510d87763bec09d87f51ce207126d3c62f223e3694886910f0c2e369a88fca2d12ee17cc6d2511d887614ba88dc7150e19446651285f312d943be01d90eea22f171434091158b4218a2889c03b0411444605a844aa21f28742f98964a21b24dc2f98992a21718fc4be5109949203644ea51078b86082a882c9a1016a28c2881c5f3144144062f989c0a1ff018c7994fad83ba28844698fad12d143f60ee89c1116a25047d6c0710be632aa42ac5bd213d214e0cf8fac90a3215442980d910a143ee2e190f9806a083236ec241213d10ce02080ff00e50e360c9909d0e5601ea148c1e10de21bbc7a08d5b03ea101c204829105120d1c0b6838d0dae10cc36e4e8d80b63a3287bc5d9043143d684f81051f0143ce0938306a1e3017478e4f3789723cda804c05b20120622877c12902a543b601081051f02433a6b8c0791ae201ea875c5b30be943a602f903ca1cf0484431505d89564172872cf07008a078c01185b10dae0ffc1fe84330a6e144623a86e70a211c2e02e870aa1c705a436b50e180c613b286fc039041942fe01d90bea06f16f481b50dd8aca3a2a86dc007041d3fae7f5815aa1b3194c18350d7806e056a86ac0611fd9434e01d85c9066a083a868c57902321242867c5b3213d43363b683dca197174421180210f9b16cc3e650c9804601e2863c5a10b221a12862c5b30b9e41fc84f5025803a010481247cd8f9a01da26bc4d709a614ba861c5b121813f662e784611fb13eae2de83fd03ea10f41438faaa1830ffc1fe8537092e112c3c885109faf175c7eb50bf84c6170c85ec32d041d42ee2eb86188b770c442dd50b980c63cf285bc43d216316f41fe40fb8bae007407d90b08b7716ec0fb50218b7a4082083c5d5003a041c2308782a16b10d430850b38bbe0d02858c2c3215f01dc856cf8b043142ae11581dc8bfb177c2fe50a98bc217f2853c5ed0449429620f85f49ed706947b550a388321fba850c44512a53f667ec8406a10342041fe4fef80a6044404e8feea13f009c14981f4a13b00b418781f6a13700d41328fcaa133137c81950978b92083a84ac51309d9424e2c78f30a1230f2430e508f8182116a846c1730261422e11c82b91271422602a81a30125421e1e78e7aa0ff3d0483f50858a3a15ea841c0510bb23f5a840cf0720ff1f1c2fa507d878a0f9c83dc39b055d41e602a81a3011941de01785b30bea1f1c7838f4107fa07d421e82871f9140de01783ff03ee129481b445f8ba608fc10c445b88b6145c22f50759fde41ce00a81848e77176402882bb08c21cea7f7c5d900a23a647f782189e3b0b342f38f1c8e170b343854fd59faa3732809c5d10f8e1f147838d5b1ebe11fc20344b7896e404a04fc2a30c16) (ReplayFast.packedGroup 6 0x3bee3f686a89deb1fac77d4e958552171c10747f186361d4c3f886a89cd70dec04181b69cd307ec7208e498d5e0aaa720c1fb067136e61e287629aa712642754d3b8ce21a62684c2150691337617d821506921d6c3ff86be99b70a3c2c04ca58ac213e42be496987821aaa422c05d00311e6615183ad060e164c88a47978cd619b44ef478d856e0d223aec11d02420aa402986db84c2448a356c0c1055d1a9629c8efa8b070cc431944cf878e1d8a238c3d3226d0b062f4840e851f160c245828f05821b1429f8a3a8583122c36d828f058214fc81142c18a7e14ec51a428f851e0f1436d8583091611e435686a50ec641ac1608a3f146a2734491842f0ab603643cb42c1851e0f1424585830db61ab435284790ec641ac3c6809706a21e4c811913108e2247c4e489e91486157c1dc82fb02de0d2c3ac875d0eb61be474087ff03a60b043614471885e133c48988ff124a156c31f840508e1133e2ae879901b227044dc89cf05f605bc202834b1dfa133a3ccc55d0f2e27043cc89ce8f2f18fc6d3478d949228ec5168a4f13aa24ac217913101b21e6452a46a5878a11e42bc86c5149228ec527855b085e1afc3fe88010ea21bec3738495097612f43c683e71db20f444ea8e490d4a24aa3c6c1330cba0d4419889f907723ac2356c28f078a160c245878d07d61b14356478d87a20f3c2c1848b08f21e343628a491b7228ea3c7c55b085e369a3c6c3d1079e122c3c7878d12320fdc489478f8f2a1e3c31f83f713851e36245878d14421e3e1fb8a308f1b157c1478097078a0f3c1e8839d07361b6c2c1848b08f22114055811312d210bc3c791091e12184c225878d1cfe1b0a3c7c42f08ea0fdc3cb8a2d0f1e3c24309844a92d319244e180d919cd21162af84a505520abc2e388451b4e10b42178a3b19ba1adc2b0832f1eb61a12422c0d1221204641f686b68db7160c24585430a8e293c356d13b1475160e2c185770ae636ba2c1c48b0b061ab42bc85710db61504422855b13d2247c17d8efb06b20f440ed87eb02be3b0a423c63f0d811b6e2a0855f0db521162a086db908a1b6c89689e8908b44b44f246db885e150435f87fd0fda3bec36d8ea10cd627ba356c583051e0f1424584790ec641ac35647998aba05bc2028f2503a51ab604b86ad108e33744228913123e23fc4928405085e156c31f84718f3211c2423c6a30ac244c42be863309f222ec46b81570cda050c69d48458c923374422837b0d1e07744b4884702de28a44e789710c7e17cc733484783ba25a44238941220239a24b4c1dd12d2440c73448478c7e03646a990091a1121162af88d3116a236c217863f01b205bc74a84748d5b1ab404b47f382760712356c3510a821ab23f1c5bf0c5216642fb46ad8d5a1ba62af86e91ea91ab648282fb077619b477d813b1dea0c6a307c7fd0fda3bea2c1c28f078a160c3b180970c920dd430787951b7d183e14783c50ec607743248dbf1b6e17cc2c3c9690c7e25022c1c6ad051e15e42b885830b0e156c35f87fd0ffe200437286e70fda1ab414785790ae2160c29e83c11d421aac335860e8d4b036423a460f944a184c23c828f085e112430781170d4a0f3c76c8e7b06a2446434d46a58ab619244e6863f08e21074652460fa12219244e6863f19b5029e15780a70c1e10ea2c3c7e31441160e2c18847108a1a942ab855f1486247c24c83d103b605ec2c3815109791a961e0853d0d7e1ff438a87ed0db63a8435584410cba072409984c08b0f0f440ed87e700b6161a2c1c42f0a7a0f142ad86bf0ffa1fb43f9865d0d4a184c37d8495097a0cc419a858307cd1fce72084ba8db71fb429e8ea11cd61bea356c48b143a28c435686db0ab61afc3fe87ff0fda3bfc3f95023851e0f1424584790ec641ac8988cdc8db70a3c1e2848b08f215e427a876320d63372356c48b146228d4335855b0d7e3b74750428f891611e414785790d8a15dc36d86ad1462266c1df855b0d7e1ff43f69023146a43f629c866b0d51408e2ad86bf0ffe3bfc3fe87ed143a1fce750865d0976125424c8a37080a132a356c53d0d5a408c30b86d90fd61fcc73f879121fa4414286c6bf0a1a112a87ec6170a7a10bc88850238a7a268421783c10ab61afc3fe87ed0df61aa4735c4950cba12ea356ce6b134228fc8828617077e1ab2735ce6b0fd63eb673f91409cd714f436c89a91ccb19ac75046db949228ec51689b1085e156c35f87fd22861c5429f83bd016a1bec0e484950d4f04cc25e428f851e0f0c24584790ec61a9c2a18793226241ac3248cdd0db629246dcc92b1c9210bc2ad91091b4f11d43ccc7990d85337650e8a31138628dc48c855b0c7e101406c86c30f3211da36dc48b0d4e150c14783c30f2618bc898876319ba045c04b837706ea1a3c6d386170db5369e6dc8fad0c7e43f266ec62f0d1e1b6c30b8e6b19ba399488246db9342442c73646a789160a3c35385730a8e1b6c04b4761939a0fdc4e046db86ea07746d346a7851e0f0c3b1848b0ec21b6c50e8a31138628d451b85550c7e1a9c3d486c28db7122c14783c30ec61b6c3b0910f0a7a18bc81186170d1e36ea811c993134226ac4d4842f0aaa101424b90228d5b14f433586ad0fe61e44225842f07ee2882887d14314591d86245828f07861d8c36d85610afa13e43b08a31133628ec4e18a350ab6))) (q (q (ReplayFast.packedGroup 6 0x1bd46b880770a23062c021817f165510fe78e843f14c62d1455c8105003a32bc128903d1e4617342f38b8f008a42bc03b8ad90dde3a643d8443f94c62d148e68f1d15720414128801d0ba21e0c02380770dde356c8e485550de23c1c23c85b107fe0ff429b8497087a10fc2888b5321a22da2288c63501a2144255ccab9168a32bc8e98ac49e3b2d1453182510be2463400e8105234e3c744ae8f2104d946365a2825115722a842d98021231a477c8e9c0f90712476a8c6cb4504a240f45608f0f0b9e03e42fa9017231947365a28a6304a232bc8f191e7157247945628aa10b6600848c686f50f9617d42e691d32399479e5a28a6323ce47b4296851b037e06f48f38459195e171c0f48a63168a09441f8801923d2181c31681fd12b947a6296851b23ce11645a28a6323c647a42228a1ca3d347a45ff51e7968a298c8f191ef1e3a2cf48f391eaa3df007412881bf03761744023878321da3564083846317022b4485780f7059a2db278ec2510a5a148c28d852916ee43b4862804500822fcc5c78f1d15b147b68f182510a5a146c22c801d23da2f948d3c5d1234d47b60f4801d037a06fc6e684451faa1e0441c89530ba21bdc00c82011ae200ec4ee813b161147ae12890ed218a01140208c1b172e46c457051e987e2007412891eb0f8e1f2c78386f523d237346b880730316470c59751eba03e3d342e691d3186d47a60de81bf03d2006401d8dcd1619479e00e82510526433c876872d0e5e0104021874d0dea0bcc6b882b50316470c8cf8acca31b463403b818b0086479a562c25123ca0fc40de81bf03d2171c00c801b00762a64562918d00e6062c8f3d1c315392b1637886f51e0e1f2c82e901f1e9a2b1456085d30c0e2b24552864f1f19479655885d1008e008c8d251e38216041455a51e1820a2a7a8efcaa11562432e02390caa3bb01dc0238b4a9e1f0e245a283a7073a0b5c8ed88751e1e46828edc0ff020a2a5a8ecc1210711475e02887c0809b026407e846f009947562f18f22a3a7137478851d1848a433a8e7c4dd205147361288ac9170a43b48628045008230dc5d391b115dd472e8e585e70bc62e9a8e5cc370bd62e828e4c047081140660de803b02a9310601d815a987730ec7918c349877171461d8c372032310261dc5c50c9e3f8c61d8bab238f181c7c651c584662dc28e1c1bd0376137c0c051c1840a0aa28dfc047008a2ecc2628b88a37b08ac129824b175e42f45b84faf837a06fc2d38fae9fe306f40df8ff0a3730e9c1ce81bf0376176c2f082d301ed32be6578b4490df0424222886e995f46e45ad4073808606340394997813203f405b49818af20faa454cb4b08362d5a044c08903f3021c4378109169d0226044898f006a006c49891970e162604454813b027a10043c086e30be607e45bd4981810a32bc4374089806a00cc4c085db01123f1a4c0c3950a360e8c294833f098626040a18996811300cc01a83950746022413388a9066e04ec4c051b9a3722a7a8ddc047037e06ec07b82cd154a08dc2ec90aea3730e541d382af052e14b428d845d0892266a8dbc42b21d22fb28dac579091946ce3bd8076a36306fc0dd82cd01ed1f4e3e9877f07f91d2e7a0874aa35f06f40dd818b031a05fc59051ada33e04628c9c1bf0376464a8d5c2bd01fa0bca8d4c0f715d9469e02391a580ee405c7a651a38a5a146c22e51a1a3420af415c8ba0a34314b4291851b0a522b4c15d8aeca33f06fc0dd80f6a33706f40df919aa15f06fc0dd80f707120ad407c90aea33b3e2c03b519b841a07a42ca8018a32316748c85199a33208b41218a6aa3332db411b8a66a32f465c122823916d9465e5bd822d1735465608a8388a327045407651918b46190a8c7c24520fe1eb28c6c1bf037601ec21980f901de2a5a3c9c54b07961e4a8c5c32f0415462605a81c6a30f171425d51858d421834297518383da07ac168417d82f605f400c42d9866a0b6289ec28105ad1ede2a9913d0f6e15a2781c27501ae3c0a8c0c59b0b1e1a128bfc56502ee07628bec56502ee076a781c2e11d2718fc749456b8906154429a91791e0615aa8bdc5250a3e13b28bcc3bd015e071a8bbc3d10d9d38e664e841d1c7145d620c8427191d3c961c9838f04363c928b9c08b02410b662e4821085ab0b641cd82d4a2e3156435f516f821e123a69dc6bf225e0da469d47a58f4a45b63f68e64a2d718fc16451698ac213e42bd4a278cda19c4513515b8a8e456a71ac63f1c691ed613a82e10f69459e2508130a2cb0f3c76a5163878e1b141f54e838abe3a0a8b0c05d0441457e3638096a2bb0f3c73c515b8d8a3c228acc2fb0ece1afa8abc289062d43ce32b90f2a2ab3dbc75051538d3244bc35f4e8382de1b0c74181d29e4f034479351318a8644c28a8c5e30c89453e1bb80968db314f436c444b885e112a8a6c4ff229715842bf5149810a04828a3c5570d7d451632e8ea0a2871fdc73247a98f52133289ec5530d7d3b7e2ac8edf1cc944ee24585450af544b605e912ca26f17842fb512d81720062892c1fb04d13aee75d86a8a24739fc88cc55f0d7d445629c8699224a1aa2888c77107b5443e1ed910b9d4a1aaa884c48b018204823f8c2fb0fe1440e10983488fe30eec3f851018bce088a835c05d05ad408e24e8130a01308c46f54f2581ca0b4277ec117055d) (ReplayFast.packedGroup 6 0x20a46578135049a01dc08386f10de61bf43a6899702720b6612c81e9037a06fc4ee86070bb601f432381fd03f60ad400c882b06d20bc209cc52d0402146c22c8caf168a10fc86788290b7e218c08d91b90bf104d6023801d026a04e440b82d91fb61184231906713bb14b41d38523073a146c29481bf03760b4c8d44817a17e011c3c086f700ee01d411b881703762bfc0c68b23172e3fdc5d34817826a0b662df90a88273011c00e8139046e2e3416c86f10f3a01d440b877d0dfe265c56b870b17ba25162308488902f062c0de81bb07fa0fec2c284a5239240642638b070302063459442d99e0e1bf41fe89970b0a2b5c203870b08c22f7209cc1bf037a07a403b8931102e1bc400c8f07007608141fd8b070286251209ac047045609641318b8d209e17648578ad6815b00745a2820123c632bc21f90cf105216fc296851b050e0a4c09a86f10dde1bcc7838d5b0f3e04e416c845900fa27741158263179a011c05649dda33600ec4ee848908c22f34584918b20ba2fda4eec83517ba41748c58c3485b314b4291851b0a522ddc5b982d904ba210e78f8b8485b3011c8cc82d8827304d43788b45052600741008caf087e433c41485bf049a210c09c8107015a16267b28b8085b32db482785d9215e2b42056c1071e0e0a1c00e852d0a36116403e83fd0b1216e461a82d9015a2c6209ccf0705260a1c5ba83fd0b1216e45fb82d9161202b6056813890872d14126820123c610fc86788290a5a146c0238045171e2dd412c845921cd04d65a28293050e08048f1843f219e20a409a8047008a010c5c78b75165609648cd8f4b00762f34584824d032601ea09acb450526007410091e3087e433c414807700ea08dc1268135171e2dd45e68f4b217e2cac0c68b08826b2d14126820123c6210c244879b1ab6101c2ea813490872d141268461026b2d141498287087e08048678829195e14b428d845900fa04d441acb8117ba42fc58c4135803a02b409e813507f61de442186d2905314b40de851b037e06ec55d8a8318062fb400e91e30842011c22289dd05262dec0f48459106a20e4056801900762c4c09c86f100ea062c0c6882882733c1c36b813907f5277655d8a8318062fb48f18445008e108400e852d037a146c0df918d16f607a422c898f1072006401d82051626277409d814300ea1dec1fd518d888a011c210801d037e06ec121810700ee43d461286f10b0a1bf44cb8ae5215e03dc1668b9aa19f10fc79e8b569527109c5498f1ca0430aa43174f5d88b218b25ebc0771f163f5a546c01d151a2e4c5b6885515271fe48104a8d803a011403b86f10dde3d0474c8fd710aa2e02539cb9316da11144dac293131d261e08c8860840310fc1008b56930306f401d832d035a054a4bcc24d17ad20a67e18b34840332bc1d383950b7e080415485f71fe207f40ee4737954a2e845c7804d15a51006169919e84032d1410091e114fe32bc2df83a7073a100489b82d28ccb10745a5440194fe32bc10085bf168a19948d6919f072a0e7420088750e6e1f762ef85f68e6f0e541ce90cf1302124a36ec26303b919968cf8b450232180e43d887f0bf70b7c4394401a3421784112825d07cd0c462ea8782840329fc5448a59195e16fc5a283a7037a0e740df82010c5618bc30185a30b4a166400c8311080229ac16985d7233e297404c80fd009617ec39b822b046a46648c58a728bf711bc79e8a7688032d1453f8caf0b7e2964100862f0c56180c2cc81bf037a16942d18019062210042fd81bf037a32bc2df862b0b4a168c00c85a104b200f454987dd02a21a02200c43d005208948cf825904ba29745338a73013203f414985bd0dba3d7405b431195120e9c1ce88290622297416b82bd12f10c4621e90b314ee1754188825d0bf50c46188825923990c465398a8d0b7200a41ca83a314ce0ce40f0829306221b744c387290e5e1b543bf8665080125e654683950746089412c825d14ce29cc19c8293062225e2414ca8d0b722a241d38395073a146c1d1852914d60b4c15d919f14ba012c8c6803b1052297c261833b136a29ca8c6ca6b14ce466484f8e9b1fad20a613185fa84032a242df83a7073a146c294918d1e9e29ac16982bb0402098c8c590bf151a297c26184ab139908062df8f4f14d60aec54986af14e607a428d8529151a4734414803b0402297c26189b589560c4c4da4829837a06fc4148018a39b0e541d19107233600ec19d4f4f8bc23d3a8c6ca89231a3b828d3c25d03b9463653385cd0bc2177c535919914ee0aec028885521a33a6c10c50cf883a2fa2796c021003a2a8278ec24310a90b6601d82d894ff32bc21f8a7f1e46178c6154a7f8fca32ba21fc43f14fe40f4562c42915893c3e214842514f529fe21f842914fe10fc5a28a591512299c1498245219e1cb43a691ab14ba2ae4562c41b14ed29fe21f8b45074e0e742148a89083629dc53f8ab914ba0b5c15e8ac5045608e48538a6a958b06fc0de81e907e2006401d8a5f128208044dc81430276273445a84f71e652ae61d3839d037e06ec07b8f2d068110fe5a28a6304a23c7455c801d020a10fc7878ac5008e01dc37a87cb203e2d72787c43f14c60e9c1ce81bf03763c3c79885ed05a603dc08c4c1ba03e306a570c04100862b8479d8acc958b041400e81bd04a206ec5f9901f0f96)) (q (ReplayFast.packedGroup 6 0x2245a281bf037a006440c8239016d04d620d8b74816f3fc47f68b40811307745ab4003826a022405b80ad026a07ac0448ab5195e000c303852d0a3611645a283a7037a0e540df825b04ae0aa43ce81f90032165431641f99ab22f441ca83a30066021c586833703f20c3c058886a811314b428d80ad026a07ac22c8b45074e06f41ca81bf153e0424044822b04be095c154822507e20064043843f084a2dec149886e844b08945bd8bed088a00a414985bd03ea1064244c7f907f9089629685230a3614a42128dcd1faa1e042e886e323a22dda09cd1d10b6641fa044c089084a06fc0de813503d604e400c8b4500061c2c54f81090a5a146c22c8445023a203209cc139168a022409a80ad00061c2c54f8109006a11146e6877d0f021e7c371848923a22b442318b7482732d140448135015a07ac54f81bd037e0fc400c80351b9a1e0437191d11679022665781350a5a146c05681eb08b2000c833870b168a2a7c1d381bd072a06fc222813907e2006401a803305522dec58982930b7a022209ccae517da10642318a1a800702b409a8b45037a1e6c001822b04b6095c112813915422aec5608aad005e16cc212901f0f8e3c1c7a083ff03ee3d642528309153200cc0ad4139968a02b409a879b000608ac12b8225072a0e9c154852d0a3611647908817027211ec21287d4827314b45a280ad026a146c0f584590f36000c1ca83a704ae0aa411582251e4204246578825010e04e4438481797da2dec6128461052611144ca4225956a30246018d59218a106c5ff8be5082a303a001cb4f168a02b409a879b102e07ac1d381bd073a06fc0dd8829006a3fc400c822505ae03bc07c83f1000520a65a280ad026a1e6c40b83a7072a0aa4790852d0a36116409c8995126611145508245157504e609c8445131e10642128bec904b06f40df80190b2a168c3164817850e207440b879c903b00d48cd4817902e109440dcabb05262dea40bc8171e4211ea40bc4030faa2a8455d8139048a25523eac109052611145bd8b8120a625123cecab5052635623cdc1350bc202b412f9063195d000e5a78a9f16962d74230844500050ace59e8241169104d609a82d9026a0acc8748b4a88f714b4291851b0a522ac41498b7684032d0415d8b5c826b0e9c1008b4f168a32bc1ce82d108f604d48d082f10b121bf48e8872f0efe373237ecae505722e6a2c4cb6d05722b42178c6071fcd04d65a2847b073a0e9c16882b3072a080415481350b3e206c1498f3116e904d65a78b4508f604241ce83a705a20acc1ca8201055202b40de81bf0b1204d400c82f1232e1bf4149842516f51bf6434808712590bc629685230a3614a41788f3d0df916265a78b4508f604241ce83a705a20acc1ca8201055202b429681bd0a3606fc22c813500321e6c2c446fd8dfa2e3a3cdd1970a5a148c28d85291e7a29cc37ec22d16ed162621f8087127111ee1ce83a705a20acc1008b4f015a2d145588aa5152e2a84116810305720bc4200cff11e610bc6296851b08b20bc443b887908f621d2178c087127a24e423d893a856708045a780ad168a0e9c0de839d037e0acc17882d108022a9454b8aa1045a040c23182b9127a209443c8087003110061d382f10a5a0e5410082a9169e2d1428d841908b211144da810916da411c56885d908c6026415c8ffc85e30acc1ca83a704020aa45a780ad168a14b428d8a9f05e2116420c91970212100421f8087214110fe44080b510d910060de81bf003220741498b3c85e332bc2df91b90bed0b661d3839d08010ace1ca83a704020aa4657852d0a3616542d18f5c84032d3c0df81bd0a5a146c22c81e9015a00d400c8135153e06fc0de81e9006a00642228419107104d61f88b4a820f0aa431640ad968a0e9c1ce81bf0376080486780ad14f62f948f18a7f1812041c1698b9301ee0aec08d8add08de21e2083c201015a29ec8678be5008e008c5a28ab5020e04d46ac841d0b7a43d209acb45040210fc86788290bc229fc1d3839d04b208948ec82d6820f08ac05bcf1f181d02b605b8023015a2d14867813508f611145588107027304e45584135816e433c09a8ab108422d1410091e3195e10fc41482b30b9a17547918ac08567011c3c18407046e090c126878b154a2a8455686f7217e3d2c03a8a99031a2a7209ac445015902de056844514b102b66578b45087e08048678829015a29643f281348007106401484891ff61e7400186fd016d04d653b8419005204240df81bb151211842ea804d128a29743ce879b01ee3c1c3ea82b505660ff2056c427168a08048f18caf087e433c41485bf015a2ac409a822b046e42a4552413988c22b0209ac047168a008c03b86f10de63c1c3cf83fd128a16145608783020f118c8dd8a96815b2d1400e8a93168a080421f90cf105232bc29685230a3614a40568b77020e08ac4219198820f16fc0838588815b02b400e8b450402478c657843f219e20a42df852d0a36116409a8139045609641318b8f179a011403b86f10dde1bcc37e8e990e9a265c7eb82d88273254c11b90a9171d04d629682010a361164056801d168a478c21f90cf1052011c09a87850f163c1c37e86f7132e01dc03a822b046e09340c58a1b08c20fec252813d203220d457f870b159504d6023852d0402146c22c80ad003a2d148f1843f219e) (ReplayFast.packedGroup 6 0x2b9455d800300e601a40af804d00cd1c0615a8fb4809b10740268c250bce11ee7918b5a81b701cc001803f011201d41d3839d03763e3c796881b00ee1bc43778f411ab611ec38282b505a2018410d80db177a2dec55d8ae5166a078487a829301321b5c2c288e302d6102206dc089000600fc03a8f2d00ee1bbc3808d5b0ba2102442c8ad115422c8404c816f01b521660448075219511ee5f68bb308f61eb45ba470580061c14034826d043e022401f80751e5a01cc40d80770dde356c42c88652196201a432cfb516b521660018089007e01d47968073103601dc3788f41177a2dec42a8aba903710742148bec900f2b448018b808f0f11bc3c1470580ea0224034811910cd01ce034800300ca01cc136839d00be0e9c168803f00ea2d6c056870517362db45c4878715491c16001803f0e0a2f0c6128b8115821e1e21490ec8e0b3cb47c78003007e022407d87390dea01dc38282c3125a1e1c214881a8f0f10a45de40fb8bae3f5c10c80dd85862b52039c39d0006017c1d3806505a2018c01f808900d201d45ad80dd04de02b40398bc317122b545de8aa9085203ea039c07500e61e1c5758ae520b22b4a3c3c2350dde1bd474c87cb0dfa1ec485d8c248dfb2e6c80f8ba080e701d4214870500462aec59a8b9b0dfa0264039470588522b92039c169182a1bbc4c080731625162e56e8b2f156a2e4c11a801d01320ae44324235a04a2a7a06ec235177a2aa4001805f15aa01945c4803f00ea10a407d80dd178508d6001839d00be0e9c03282d1011201a403a80dd2342261a06ec39d0006017c1d3806505a202b45ad407596b608ac8558235061e162c159800300ca08ac85582350b160acc001830f00ba01d41288ae50e0a037449d8c2a8e0b2fb42378703184901d68558235061e08ac2c582b3000601740308bb315aa01d42378bc30e07179c791458b8b162ef41258b708b1709441218b7a846b08d453140dd8c0e42ac11583a30a520c3c2f3896921aa01d4128824317da2b9459a8b7b008e03fc2e382b300062aec0098007003a02647c6820f065a0cbc589865b024640b415a80dd0e061c1436b87870b16216203ad0ab0456201c5928bb3177a46fc12585d116e2101c2e382b30f16000c0448aa90dee001c00e8075237a0634581496992d2094c1288bae92d325e45de49458e6e2e22159c039056524ee1d3839d205a41ac78f481da3322e245b8823114dd1d7640e875d1505207640e8b9b04622dea40ec23f04962db23aeca6b0466299a159c5c7054e083211ac2351682015c3ae822b168a000c40e82b2846b1d745a4823516891d763ae81af16a524ce22a8f9c91030e2443bc111000521c6161846f1b9223e2437c03101252076153881c8ebb1d74436c0070062000a2d2c3950a3618bc31685c50d6d168e0de81bf0b46169400c475d8eba08ac437805703ba21b2437c22b012521b68cb8bbd238a2e223aec86d0456171c10682a704560e9c1ca875d012921b643681170006015c11581dd087d21b6115809490d70ad474c821890cb05a437745fd84c617f2431c3a7072a06fc06380cb00720aaa42cc41d080d210e01b80c49073045c0188090906b06f40df81eb00ca0062418c5bd005e3e040fa46d3846201da0b4c1e30e02036c0b486d2905713e420747cd846210ac2e987cc90530ae443b48278abe0742412c421236d208e00380f6903f16bc11f85f49033017407b48179e1e4692409cbb718123f5c5c948118a8225a2407cbb708c22eca406ce8707b9201e5de842317651f564aa893901b2239a3cfc48908ca118c5f9479d80ca429a3cdc5410d551cce2328ac0891314b4291851b0a522b74576846115b110fe5a28b5704722d02187c30f171209445cd430f846e08fc5de41f98376216429683a70a460e7428d852905ae219443080d915aa2b7457691a108c2019456c4145a3a21d2c17940b7857640347eb4005800a0512056c5e51f6902260018b45153e03f40828acf00a6298a001ccaf015a02241ca83a700060aa40fe8ff103fe07a47d780b70c4216ac1f8826511522102001ccaf015a000c0448b45037a0e740df81f903d2171c01a825704ca084400c83f1061e39ec454883105da207a187c3f1037a06fc18788a9100d0c3e1d3839d022a2b3c16888a916820ae44e041f9968a02b40018089045602dc54f843d00522cf414988550e5a1bfc4cb81f8844b00bc2de848910a907e68ca8ace826b0f9c30140b7815a02dc0018089010e123a083cc1508362fa205bc1bd037e02dc2ca8597003102de65780ad01120e9c0de8395037e02dc00c85a3026a09940834135837e06f405b80190b4632bc3168a9f037e06f405b80191fe232bc0568003011208ac5a283a7072a0a1c154825703f20e9c1ce813507e22fb45cd83a7073a0b4c612919305762b94237882683f30fc41d3839d03f20b4c8c991a11046106c5c78ad917e63d5c39991aa83f33fc41d3839d026b46541688fb4816f32bc1d3839503d2169408340898112077400180ad168a0e9c1ca80b703d207ac1549197101e04d4149919503d62a941ce9183152e0ae440841358b3e07a47988135102502de0fc8395074e02b405b8035055202240ee8b45044a2a7c14991d10e5a1d3449788a9207a2ae45ae91ab159d089601a8b3c83f302b405b803501122d141228b3c816f)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc03d81810b9e1f1c3e58fc51e821bd4345807907122b8232dc0652079169607f8adc871b01d40b683f1106a013401b80390b621c0c032800d207a01941d3839d071a0b5c824438d81a2060680f807b8a5a148c28d852915da036c604400d82da013403a80230302001c01b8039001a16945a2865b236216c4381901f17022c641c68c3717ba08a415a872b0efa1e043a686f70dc60bd403d81f707ae062c79f472ba03e417461a91cf18351c0e00381bb0f8e1f2c7838f410dea0ffc03b807b0086062c3458fc315e51a2e09f91ae8cb7001c2d28039006e11e41f8806900ea2d6c3458f5f087a047c06582870e061bc437a8f410f961eb480f8afb20ba196a381c07700822b3a345c1bb0f021bdc03b807b0082010c0c58fc3159904fe09f81f68cb72e045c28b830c0e193c2e28f8c8b4b06ec07c810b02023e6c56a400d8302001c00680f902160404795400d8302001c011816d00ea003403b807b008a010c0c58b2323862e5a006c04d030200e401b800d004605b403a86f50f96169432d80450f99196e37a87cb0de23c1c1f8807516b61bf457f86070bca41745d185c5174e193c2d545a596da16c4288c5d30be9060602680230302196c0b683f1106a01d42d285108cb72d6c0df80f90216031438187f9101d169621e86f11e0e3d7a0c0c16d07e220d4011804d00ea06fc0668f9d050e03e40c087ad0e5e1bd4288c07708cf01145a041819f3a03e45ad81bf019a0a9c1f8883500ea2db402285d3234905b60268b5b08ce181c288802300ea2d6c0df818102da169407c80c7126603143958287054e1e043458d588b4b05b40c0865b0b491cae21e87048b4b01d45ad81bf17ca11544998113019a2b6414382a700822dd403b872b0f5905b60c08075021605b437891dc82db042c055807516b614b4291851b0a5206fc7838f411ebe10f40668287054e1eb40b68b7683032d6c3038075000e00dc40d85a5087a02fc0c08f070e09206e01c8037000e01d414380bd03023d043d68b3c8303206c0de81bb0de21e1403b807901fe062c5a585d10812131c1c4818115960634566481b837e06ec023804500822e3c56c82cd01d9169601b80ab00ea06ec06580f90b4a1bc403b807b008e010c0c58fc3165516967838b5b02da2c2482e8bf70b8a18b20b6c075008e174403b87830dde1bd40b6451180ea2d6c0df8bb3008e144401180770de23c1c7a08703101e033401b85b116060ffc82e84a5178a3f4c2d2480f887a11547af8bb68e0701d45ad8287054e1eb45b84511808e008c07c807516b606fc28880c71266031421e8bb7050e0a9c7af8b710f021a2e37187ac8a2303e42e880ab00ea00e42d88b710a22032c14387ad0e521cbc6ad877f080e10241fe842f0aaa11fc86145118ba201d45ad8455176e404c7a64467809a2d6c28880f90d162ecc5e180470e06006c2334703978624cc4078a2088cf1744055807516b600e42d88b711fb22edc22a80cb050e1eb4394872f1ab61dfc233468b81f22d6c29685230a3614a407f810b0d161c0c5768c0912661cde00383888e07174402380ab00ea008c80f87c70f8a3c1c6ad8467880e1024235846721851a2e03a8b5b17e62f9422a89330196006c01c828716ea407c7a187ac8a23013403a81bd0376008c32d8bf3203e1f2c37a807700f600fc288465b815601d402385d10f0601dc37886ef0dea3c1c0b6cd5b0f9605b420444c9850e03320b6c5550ba216c485283fd085e430206dc113071101ce15380cc809b01d40018089007e01cc026805d01b6206c0b68aa5003a01dc37a87cb0df905b603a8003009a017406d8073103605b401185d3000600fc0448075234905b6001803f01122ef455d8b9b184a00745eb40db80e6206c0268b5b0c0e000c02e8073007e022403a865b01b62ac45c7801d00ee1bbc74c845f056a45445fc40db80ea0224001803f00e6013402e805b16b6181c06d865b02da4754564416d8ba2034403a801d00ee1e0c37886ef1d32356c0b68b231f06117a0b6c5d10812155423c863509921a2c0b690e48d1718d45ad91cb1e45196e5f68abb173600742ec807718561bbc4359150846b1ce437a802300ed036e039804d046a196c5ad86071f6a45445fc8003007e022406d465b800603940448884846b2094601842317c9036e03a8ac9003a30ac2e6842323490136039804d17da2b645d9807515622d6c21490250dde3a647ab8b8f0e062ac456c8bf3085201d481286f50f96407a026c0db00e6000c01f808900ea013421185d10e6e08d400e80770f061bc437786f51e0e356c3e5868b0cb6407c575465b8c6a196a345c00308de196e2e8803f0812131c10991cb16b6171c0038013074614a42d883fd07fe10f4252886510b20954107832f0d16196c8e38c368d171a2c49d4865a3962d6c34b8c3a90b33c8c5ee42358ba2108c03a8a97046a1bc43778f071ab6101c204846908da118c01190c28e6f008c1ce83a705a2000c211803f011201d45ad852d0a46146c29480770dde3a6439b8ad515a63f5c5768aef0bc63ed239bc423000600fc044807500ee1bbc6ad8e99073a0e9c1688b5b20061cdc5e1860722a22f2239bc07508463d5c32487368e0b16c41fe404d800600fc0448075177a2aec572801d083a01dc3778e99009a2cd40308b9b0c33176430c404d977a) (ReplayFast.packedGroup 6 0x2edc56a841f08c61f544df890f0102034c441401b90da03ec00d8b5b074e0e740fc807b0006015c02982d1046a04d45a2423580a62b3a09ac05711522d0484582b9010221d207dc01b16ad020e0df82a7018900fe01784c880372d6c2df913716b616fc7b28b5b0b7e003403a83a7073a0b4c04180fb02da014c8d0801b007e08d404483a7072a21a44308265055100fe0448395073a0a1c0ee808104ce04d200dc0fb000e05b40df801b050e08d4062401b96b603ec0038075001a16fc041803f02da07e4029801b046b02040ee401b80ea08d45ad81bf018a0a9c00d42358a5a148c28d8529174230245f990a315d9006e8d083a7073a0b4c00d823502361ca474c8fd71026040c56942359ab2040c56841f9822e24ca0b6c00d14c5046e01785bd03e903ee03a800d16b616fc041800301f600c40b6811a81f72d6c2df80fa81070e9c1ce82d314de2ecc5c486e30106000c01880fb9fe217da041cbb300a22f0c0dd805300aa2b5407d8b2508de0b0c39c88f9127a1e24041840b02ca22c208dca7714f62a2453584190e75006e0dd80f310f21e7c244846f17c9003600d800d0cc901ee07c8933011100365ad80db0019006e5ad800d0b7e1f745ad800d0036046c011807b168a01d40fc8003011200fc03b86ef1d3211ec291807b0a3614b42948b5b001a006c08d81f915622d14011808900ea000c01f80770de23d0478e8b770dde3a642df86fd17e603ec7a78b8e83f301d45ad81bf08aa24cc08980cd01f22b64153804103f22dd208dc07b02362d2a0fcc02100ee1bc478381bf08d620c208dc11b003601d41f88835046a07e41c480f908ce0fc441a81bf037a00640f482d9004601dc3788f07215e16141fe843d019a0a1c4188b3c83f30fc400d883503f201140208ad283f30e741f8801b106a0e9c1688b45037e06f411a801903d2168c08d800d0bbe01d432381f885b306fc5b682d9080e20c211ac11b001a2d6c1f8801b106a2d1403a83a7073a06fc01f805f0b4a0b4411a91a103f20a9c066843d004601dc37886ef1e0e3a641fd83fd071a12942c28fd304322eaa1c6c02307fa16142dc8219174508d62ef8fb483f316940fc81bf170200844188077050e1bc40668f07216d07e60df81f9050e033421e82d9046a3f5a16ccb6d004246cc85841f9816e20c45b6411b80f62d1400d8b5b001a01a403a83a7073a000c044801305b23db41c6883500be07e4168811b1f1e01f48d08a8d10f21ccc54b438d80ea006c5a2807b0006022416c803f16b600340348ab1003a01dc3778e99071a11ee02e8b8f1fae1f945f9438d81120e9c1ce8ad902361bf45f9879f05ae41b20fcc07500362d1403d800301120b647b6803f0026003403483a7073a20d4031805f05a2046c01180770de207e41c68aa5153a0d14556438d83760e345918ad3088a026440590e310b90e3623d8345071a2b320fcc003011201d45ad826320ce07e223dcad7071b111441442d9807e004c5f2883500c6017c2c5407b8046011c00d807516b606fc32d847b00f611544998113019a03e414382a700ee1bbc6ad8831100d01ee23d865b008e100c5a2801b001a01d45ad838d0b120b642d280770dde356c403807b09121e7c8018c0880f7011c03a80770de23c1c0df807b08d70a1c85b80cc85b32d6c2c480ab00ea06ec02e8f9b01f20b64023807500ee1bbc6ad86f11e0e30246ac85d5216216f43c18409085e11ac860458984b20aca1c6c047074e0e740dd82d3071a03cc07c80770dde3a642c4438d8dc6100c2d2878309121e7c1c68b928b4b042c2d2447b801a176c23d46fd8bb6181c1d3839d1ed2419c2ed86071ece000a371c5d50bb22e8232dcb5b001a1f940238075011201dc3778e99168a16fc32d9137080625148d090f68cb7011c04480770dde3a64001805d0b132d747eb8b4089930ff43fc81f4880f10f4264401b80362d12188c5d50b1101ee37886ef1e82356c20385850baa07d45c0401b96b6003403d801a85b32d740c0c461062101ee2f08ee08037060403d8b5b001a01d43f28007171e107400d8ba105b21754569858981fe1e1a0c0c07b16b6003403a818102da1f94109801b000e0b641c68ad915ba1cec575438d808a084c07f80770dde3a646ad8fd71026413c5f9416d800e000c2df816c8303001c00185bf030205b622a8ee10b3218b405e816c830310742138be482db115424740dd8b7a427206dc5df1dc101ee0038f3d001b00342148b56809b07a401c8018801b2d5c011800d02da013403a8b5b074e0e740df818100f6001c01f805f05a2036c22a80ad1266033407c8287054e01dc4188b710b12196a06dcbb7071a2e4a03dc181001a05b40268b5b00f6036c5c9804501b9036e1d3839d015a036c16840dd8ba603721c6cadd01fe46743d840dd80ea2d6c1d3839d015a42bc168407b830216c4006816d07e201340348075074e0e74169807b17122edc5e18045071a00e41368ab901ba24e21c6cb5b08aa01d40de81bf1266006406680f903d20a1c4188b7080f70e348d0807b0082196c345c0ff00ed196e37786f51d321f2c22f86fc80f72b4c03d80450f810e3603480d1071201ec07c81130b9e2e4c0228816830300340b683f1009a019441a8037071a03e45a280ff03020e2456541818cb603e41f88835007217b403285b100ea)) (q (ReplayFast.packedGroup 6 0x30ee47686e911492bae1e08aea971b0a841d64b1998760dd41bb8b8d00b62c6261dc37706ea30ec5c6c9d1130e2ffc4528b8d11d930ee07c817f002a03b458cc9d1130e2ffc58c8ce0986f076c02d8e8a986b1fac615ce7f228d30966b18ce1058635e260dc3c9182b1b1c1f54c0f8062023253acc0914ea093c5424c0994e22ec41298bbe980701540bf4bff85ca25ca5fcc3a105512fde31f8dbc97e7084c11188790bc2094c6ba4bed8062023a5c9cb9319052f265e2907900aa00240058bc903092fa6035836118b12f962ee868c97bb0f04753871d22852f5e251852e8e0f102c383810c97a315648a3816f1f7d2f3631f8a44979315944714bc583ae014c8184b8987920154046820517112f0e1b288c0977b00c41544bb787920faa5d9c3d107cd2ebe16b903905a12eae02b8fec974f24a439380d5148d2e8e1b88d6e95db0f5c5764ba19f8641e25cdc16306952e5e2af8f54888f14f422386aa972731dc1198caa95db2b6453f884510b2295c13d8eb70c260ed45764b8f86ba0f725c6c1631a7d2e260198336970b0ecc1ef4b8387420cfa5c0c3b50d512dee479897912f52aee55d886916e92666203917913312dde2ad899e95772dd455d8a7f108a216413d86130c4e0ecc75b8a390156101c29f87190f22112e2258a4496eb1b3c6bf42bf857e1af25b9cb07038d271e2ad89c696e305dc0da42b187920ac419b4b6d83f60ab255dcabb07660d7c1ee876b1cfe1afc2ad8a4696bb11fc52241cd81a607325adca970b092d261e58e68967b2a5c2034b35815e32d2597c9ad0b0a2932595ca470ed61c7c4354b298766101a592c53b038d2aee3518abb06f21b2c4228d7e908f156c4234b23a282259a590c04f21a12c6649f80d311d92c36029805b03652c260d381da960f141435f4b0390d6267a57dc5150a4a1172287c71505da143a579c1f1067907be0f7834695df3a3c793882695d715045754aed8a8202ac575c6ab1dca102a572c7ed0e2a150420586ab01562b86309909095bb0e6419b4ad98d9a35fa56bc6a104fe0eb20e6c71f0e8607343af4ad5900e2472569d11911e525e62af897895a3448c3f54acd82ea410a565c05301212aee35186cb06be3622287c76d07bd134655d84050a1e1342564c82911e52b06414897a95771204202847295331d5c3a1821506b62a6255ac1b9036a0154048438b85f21d7a15fc38b057e0d22558c7ed0d552ab60de83011d510d3e162838b069d29de0758a76955308140a5833c954b37ec6a883451c591da6335911481671b643b480b2954303545034a9f9dca3a8254ec7410e312a66684838b05892a5e75e83de95270dc44068488951b0dbc1b888a4816714f430b80b2951305f40ed4a7f85ce274250dc3a107260e9c50d4a7b87420e4c19c4a7781d20062539c1470031299e01d820c94bb0d744564347860200620e6c2c5068e073252cc76d0e2a20a2519c2d313820b5a50dcecb20e20eb24eec2e705da25ea4e0c05d1fd926d675e83e090630bb441849959376253c1728ce1129e26ec8b08987842a0b946b1498186060eb24bcc0d303a125a62038a3292c70ac419f4945875a3b2c13f85aa90bb0f2442e493399c223e647c89c701aa23f2487c40712c523e606980d71239238e0ed8e8b00b603c2454c2ef05ce24fa441c2151be1220610a887998ae358c43bc057044121b613d83c9001a3ab415442c787160b1a435c0d50aba0742434c2ed1359219610282ac90bb0aac42dc31f075921661e482e7108a2744429c1fb104921161778972907b0dc46c440b38166112e23f844a90771bac1ee483586be0f72418c3b50db21fdc37583de8c2309fc308447b879207ec23d833e905315048bc42b187420ac2412c27b0555207e12190f49037174c40f4817883e3f62409c5d12149203e2128fd4901710947db45fb85ce17ea403c55b1e051c9e2af87268fe70ee43f947f9803a35c23f2c3c91c811f5612590ca8f9b012c82b45d5877a1752205c3c108151ec602c88388f3f00bc858478780a243da3c1c5c923151cce016905c8e570154429470389c240a237ec2391ead1b8e1e887e68803171c20046b9878e456a32dc26521f5191e1e8917c8bab14fc8c445a58a7e40ac8c445a38ac613ec2be45398a7204f41e081c48b170f2c0a7867d067516261d882ed07b1161629d9178880f14fc203452386e20f82264c6b9039d00961cd838f0555001604c8025000912262ac8165039d11ee1d0839108d707ec155446785a60b5c04e884488bf0ed487e440b8a82071a0aec62702b9101e05881c6880300e4153821087f700dc7f5438d808a117a1c4cf071e8240da16cc02f0b7a0ffa11ac055024a067c0c2404d837a06fc02641f989ba1a3a0b6c5c51fc904d635785790d8d040e184863281f73dec10c408380b603da03dc05310ed00fe2de803e801b05b4006805910da100200dc163163d00360068a6301f621b400d807b01062d2c5a7810308c622045674103837a06fc41d883d0031020e212841b17c901ee00d80fb00ea0e9c1ce81bb00ae014c168807b01062f9456c8103084a04d2041c053159e01d407d801b00f60e7402b83a700a60b444368b5b037e06ec20d87d5026a02040448103018a031c0418287087a35642d8803e826b1f54040885b10e901ee1ce8057074e014c16881bb1766) (ReplayFast.packedGroup 6 0x3c062438b87160f4460a438b80ea043441e838b110222cc3848638916726ec162890a9103043455d837913290e2e03a810d107a0ddc1ba8d7112e60e2c0358880907b12b41ba81cc88f725ec459893f139601ac09e8585223611ea3d0c4a10a5d1dce52e898a8e871c8c38781988e8318f486f83368e7b361c323868e8e130ec41ef876b0e3e1c243d08ad48e1323f45cb88b28c7b0cdc2e4833a839b27740e689ba8c73262c4d783b507be3a1c5bd450b90061b0a244c06b12e90e2e44c82c581a61c9a0e6c2e705c2262a086c1cd0796043403a89d114fe2b4c1de80af05890b264018e810911073608680750a1625a416489dd071601d44d78275039a1d0c6b28a468a171504164838b0ee60b241c5807513ba0ecc1ef850b0ed50e2e03a89dd0766274c54b8ac0859301d418482c9142e26ec4c583c1015e18e441442c9821a01d41e189d114fe0b244d78969077a0b1613a82c507160732164c9d1078604341648ad286e7016c0bf41cd877a1c4c39e81c1039a0a6a162c3bd06720cec0f8813305890bfe1b9806b03390afe73f8757057e1d7a164c275015e0ef403a8a7f10521c4c38c8741053607c41c58338858b2a740e041cd82662bca086c2c50cfa073403a830905920bfc31e883d0e1202bc1de88c1141a04342c5483d8592035c5038709815e0d7c5f4463d815e0ef433e8309157628342c286399b9a043217fc0751316269c55d83b313ba22b41ef8ebd0b150b264dd897b13960ecc4ee8b5a858b07346e3865d00ea37ac5648c6d015e0ef4184810d1052237c50b829f8d9620f2086c27505c21c4c38c87430ebe1c243a082c9058a079c086829f053618f431c82310b6e00840fb872905fe1b52636c0750cba07345648deb01ae31b26f5c98b135e0ecc4ee83df1baf3a947504dc780ea2aec50b898b10521c4c3a1898b13760b8413a8da7940e359606b916a97bb04f45ee4c6d91f2291a629c5e90d19142e73f8847133d07361e18bb3039a142c33e8075165f249c3d08713165d142e569867d13961614389871f0a1623f2569c0751359133624b816f099907361e18bb303992a7e738880294ff0b844d648f9953e20a20e6cc530cba01d447c8ad318da29fc1df827505c207343f5914498db1c9c4944a9d953a0a6a569cb7b1d02200c5694c538cba01d45644bf387a239e2124c2491bd51c1e05787069593274c54f8ac094ff2a7c5644969815e26ba499c0af11e521b629385190979216638987a18e3e25e2285c8f9104d12b625682e105ca24d2256c93f05d625ea23dc19d1165112e4238a44811b142c3d084ac80eb24cc03a8b6d126629fc23d8613011a0f2413d81fb055202ac62988591d9221b44b487190f2228e429f844a94ff24cc03a8b6d18a624cc53f83b310b23b244368c6c96db1b3c3c9447b81f2023442c89331d9207ec1e4847b17e62db242cc93310b2189c33e807510da28541af8d6497d30ecc1ee876b0eda39fc38a8b7290b324cc1e48be910b135961d9896918f33af41ee485998a62164499867d10da0ecc636ca9712d1314e03a8a1497e700dc7d14be982ba01d436744c9892e15642644b25a23606722c5c53b0b152b5e1d98b2492d30ecc56b853b12d121164228a14811b21b40468075070526564dd8dcd13292e265c48dd7201232225c4cc6d047e092c6e34b198ab6369a56bc3b312d20714203813d11912a3629d83b30b1704f40e2431f908e281a046c0f9063e162c436808d00ea2b5c54688451add2b5e4a78be91181023613d808d130f014c02b82d090db01d455d8a148b170c7c1cc83d30b1621b45468d6f05de30ea436c07501f2253c4608b891215162e18f83d3073201d449983c91576162c4a78a0d121614ec4368ec9067627fc09980b1038622a6891871290db19dc1b18d6f1b0e1a342ee85eb1b0a08e46b2432787420c9c155431f80ea0c7c6b7886d15762a32436c31f129e26ec5f98986863f22a44a782e5137501d61e4893300ea0dd41f3837507920e641cd8e69012d01d64b989331c5a2c641e7827b176e187c31186130d3a01d4754831f060621b47b98f631aa921b64998e2d16320f3c13d8bb70c2601d434e886d06ee03e41698fa915ae01746078ead18a52ede34e83c910ba0aac28d832f0d752c664b98e2d06ee3b845768e2d176e2d14720837712661a741e48bc518f22c64357831f00662e0c5de4ee195da084c43c8ead80d6237263cce2d15da39041bb8bc51632081401882ac978b315c4c3806b11652c66716837701f241e45e28b18976f39045db4b8d991a37c41188dda863f0f2418f8b8c98db31b41198c789c8338b41f18aed1afd38b676c8e2c95af09ec2f08ad714652ef61e4820517792b5e1e48f7320ce081c155464595ae1912716c97315da0d8c6b74c1b8162070a576c2e513a124ce5768c1b12660f3c1e98aa192162a843934b8980d6058c1b08d41171231626a8c7130e3e35426fdc3c1080d24ce57689331429373606b8a069b930f04753493398360f448af837706ea30ec6b882e51b9245844994dc9a2be0ddc1ba8c1b07a230ec4c38d7191fa1ba44594c1b95da306c50a4d5190d6281a686ccab048a31da629cc5714ca31847548245063e314a046c3c9181e0232649c41b192532be6418c8d047232aa572c3c115c902368e0808c995b343471380ff1959))) (q (q (ReplayFast.packedGroup 6 0x27445229139108d1bb60a186ec92f707f406182ac92d32f344e8496782ae04f468a48698d8e21a249fc3d11da924d60b3814091e7150488688d0915b04ec7534869839a1d161e883c507d51c6e2a0910c8cc730ac3b541cd935a073436786628dc3192c4f34663839a21a46bf432186d2242a185ca1506ce2372144c35905f6157c88c872722b21ffc06882730eb6440c16841cd92e60c2c0e6806b13ea0f1c8b280af077a0c8446e813b06da070438987170ea60bec1444321879e02bc1e383e7078e1a7407c837b196a0c84689813b11b917be34785ee8b13101c0e0813b119107364d681cd14fe27420e6c06b13ea07344e844898cc619bc2c6429b8bbe16aa0e6c275039a0a6c3908979124d07360358489039a16244c1897b13160ee44cf86e112d20f62370c76b1cfe211a2c4c4890dc226ec03589b706d216243b5876d1cfe1c5458391788dc31b840358aba8dc312240e6871b04ea0a6c3b683bd0dc11c6e24481cd04ea0a6c3a28da68dc30da41ec429b815e0a6a244c489135912b62a58684891301ac0578489129224fc256827505361d144b3448986162744057806b0dc20dec4fa8275077a1222370c3c71765122646e813b05f61c6a14dc3bd0e2a1cfc14d86f8861712243708ba685370704185829a8dbf014436f87868dc31b8424488f300d6260c76d872116051b86244882916ea2dea244c6e1115a12244d748ad8dc201ac1e0893513b2260c17688ac92d30da44c5493587822cd446fcedb10871db439ec36907b90c86190884286270f04189449b893a126c18346e1926a01ac1e886e112d227dc1dc82fb06b21cf41bd88df027607043898e7f0eae0afc3af86bd0692274c139863522511cf64fb83590e7a27dc17d83b9135e237c595813b03821c4c38b875f0ea6455a595c9f711be0d5c6b74289862e0a243af471b8e36070255dc80713cd265601b8fb28dc3265403589830cda0d648aa41419f4e451a09bc13702821b824cac06b15762cac4f34935932a24d24b3cd6512cd2ffe13d861d055600e45e4c5c3041d2f1676089029747102c7f08826974309ec57687fd0e422bba383c2eb0e0d2dee0358983120620a4389871f10d6279a5bbcc351d812dd638e87f71d810c4e38a87ed1d4e0c4c750499592ea01ac4a4866d13292d761dc853b0286071259acabb13152bb61e085410e2a1fb47674abb8cda23e254ec58f0d01272e1e085411dc5183e2a0860f223125ae09583068ddb1bb418d4899855e0aac31cc039212d04365ff8aed127d033e28f845880eb00ec067406b821a01ac03a8dcd06ea22cc65a80af135901ae035810d80ea21a45ba406b80d603e403a8dcd06ea22cc31c406b821a01ac44c83d3079601d48be837722ca1a3c4e58d8712d626b24e5c67d029e272c14f496b953a1ff438a858506c625aa54ec36316452a5e891876a8c7318e46648c56923b446448e4a5d800e055244cc899124d281e16882d713bb46447c649cb85660cf24ccc2d705a601747cd493396ba28e244cce97148921e62af81ce853f0f2c33e854b0d7501ae03a806b135e0a7c244c933142d0a7e035829f00ea0ddc1ba8b7b091221e462b406b933201ac3658d7f05da2cd2035c9cb13320a7c1ba837700ea03e454b89dd00d622624eeca5d18d9272e4cc829f06ea2dda4ccc075133e45043fe87ed0e2a27742a083c11cca3a9c20589990cba1aac4d381330156184c3b9c54908ba1494261429f853e373450b8abb11be01d44d782ed17450a7e6e68ba100ea1dcc6e68bc31b9a043414f83d300ea03e46b782ed140e156c057882911f232dc389865d139639fc0628fb3153a1b023b9c77318292e866e680751576262c59aca07165720a456acfad0e250a7e14f8ad5142e2aec46f892900ea26bc17683b106e22cac1ec4af395e600d419b4ad5853e24a403a8dcd06ee0dd446f897516f62e82499c2ed15b122664998c56853f0a7c44c807515aa2b645e482ed0dd2242a456ca5907bd226655d88ad12150a7e44c829e926718e459a489986ee0dd461d8075178a2b5407c8dd5113224cc0358cb50c72315a5d0c0f902c601ac69f8ba118ad2f0e1af8bc2915b01d46a8898a853f371c6e688ad12160a7c44c48ad9b8e373403a88ad1bab448c3898828915b262c3b988ad076a0f747438b969b9b04341e18f949b8f01d46e38e79021a01d41e78dc79576262c4858d519aa220a26b8c6171471332646e806b12e531b68a088d090d321a450a4c159316267c1da8be98ab63b4a5e4c8c105da22b25e2cc3b05d62b525bdc9af05d625d25bbc2eb152d07b60f681eb05a52d6e7048dd505323322597ce8f0abe3a12579c3370c7a083256ac8ad0dd223ca569c21d05a92b263508f7e95831f6c16a4a9f910201841684a9d8c6a44f254bcb2314bb2a7c41449dd80ea26bc75087eb1cfe2ddc35f49818d3e26024e5c03700720cf24cac8f912e922ce4b982eb1359220616b822705a121e607c863912d232d241ec5491e8d11ee004808e8717001c078410d87161b3c03a810d107a35fa1c5c075021a20f407c837706ea0e2c1f1847b00d221e45e48973042a35c223dc9731dc22f121c5c10d06ea0ddc1c583cb00ea1e4c1a8847b07d60f44597438b80ea043441e838b07862b62384c00911c50e2e03a810d107a0e2c56c44898912237a31ccc0f0062) (ReplayFast.packedGroup 6 0x378465082311bf924ce1d08393067d24a61bc87e4923b166c251490f8602051c09843479d960d1c1d6490b80b2047a27ec4df09f923ce15e82b91ad1237e15e82b91bfd23461618e189193166c2c7867e9183117c1da8ebe8193027401880c89167003c839479b8022001c0ad47598ab205bc0e942cd87821c543f6840b0f3602ac16644ad8ce212b2376c2fb0dda1d62456c53f0fe5213e17d86ec83370d940cd484b8b921a02422c375060d03b60768372871700241c548438346076a329c6530d0920ce004800701dd03b600a801101d9195e0958657060d0c362ad80d706190b1e10a8363058e34221ddc3bb1de9112e1ed844b0ed51dd63ba9146905b44bc34d479182de0502310c17900a606da1aac35519b9169e2b28a88802f01ac00b89f4821b0f141e78ba0802f1e4400b815d01f2188200bc017021a211450a85a714ad1fd611f8df0821b1e4400b8d7f1b720432144c3b90511112e73f844a8f3308cc64e41f392e607cc4d64791802e22cc6bf4755858637c200bc22b002d1d4e1da86aa87770eec3b34719894204c41d2852e8cab17a432a4475972e1c8c3ad84748ddb09d41db86f888eb0bec1ab8b9a861b18fc23a42c98592451a14ec73f0df20c3414e46cb9df2181c7d246b594ae35c44d6415d879a0572310c4911266368a2f1c3cd0759169e76d876d06d20f822c4c2a90c0e14362e38628895b0ee43768b5c8937126c1d64401802a0044078430b8a92130a166c61305590b16329868083e32bb43b641cd8cb212841834017858a005c0f8806b12920ee40e6827b059a243c3898e7f16450b361e6862711323b220f8c01712ea01ac4a483b903e2237c4a741f1839a1b841624017858a0734035850d002e0b341858aa103e2240c18ac3b3064107c61d783dd0ed61db438a8e7f0e3e101c0f8886b123907c61e6827b122e189c764882503e20aba166c50d002e01ac166830b062a27dc4ec83c106410c56035830b059a0c541d78321952e0f7218ac60f142d0c2e1ac835f13b10b36481890b064224a41dc83dd1d4a2f1200bc50d058a073400b83cd0d9a0f4c03582cd06160dfa166c2c50a1a073400b83cd0d9a0f4c03582cd06173714182d17d0d1d0b361858d88802f0734162827b062a18741e981bb0a1a1b3c200869d0c4e187c1d6875300d6005c13d82a903fa07a41e981bb01f229dc2488933060a04ac70a8cd5059a04145528261193d10060e682c504f60c5430e83d30eaa01ac0e682c50a1a1b3c13d8315055207f40f4871907a606ec53b8305059a1e4477842cd83fe07a407c8257059a12444998e1519aa041464f431583760b141e981cd04f6162434e83ad0a1a01ac367815d095a187c31184010ea606ec1e9869d075a03e47cf849112661ad401b8d591a6e1adc72b84ab0a960c522c4c50d058a0f4c0e6827b0b4e20943aa882500d61c640dd83d30d96212c13d85891dda030c3108a77060a0b342d58ef10bc637122d3c1cd058a143436583d304f6169c78a82d104ae3ba475a8cac8b4f07340fe806b058a143407c81bb07a6212c38c827b0b4e29dc77883050f233ad428686cb1b891d4e78a875305a10c5618a89ec8eab3c5416886070ea708743214719905a20cc42783b915da210a2d3c0eb01d20f4c0dd827b03fe07f40638019060a0b322c4c3d3037603e47cf84911266002c0fe8c130f322092166c27b043a0b342d5862121690c1634f83050759005e2d38017060d143616281cd0a1a0f143b183cf00d61b1c4fa83b90b120a2438c474f8e3e39fc57747198772245c17d8359080e1c4c73f87570d7a0d2431a82131de116263138ec90c3a20940f8c65d015607c41dc82fb06b20c643a787551cfe39c45b9450d80d627d403581cd058a1fd41e281bb079e09ec34e83ad115a0be48b283b906b214342038589119202ac09d87f3055214140f886bf1de60c5a286c06b039a0b143fa83c503760f3c13d869d075a22b417c87170ea61c643c887131cfe0f148b28359077224cc8a08a2f11a202c409d850d062e184c0f888248a1b28bc29f850c8d6b194c86c8a0700163e7a256c8250d6a3c240ff8653095922b61e281bb079e09ec34e83ad05f2189c764861d104a197405581f113ea0f148b283b9115a1d3c3aa8e7f1ce2070409d8c6c915b0ee41e78ef7063121a62ab855b14811fd603587f513ee0f144e58e7f2282279a3fac3c522ca1fd41dc8a57115a23723fac3c522ca1c4c73f914111e6291a370c6c71b710c7e1d7873c858b2744162892710d207343fa806b063e23044db82e70dc123061d788c106a60f743b58e7f138e1afa460c3af05ce0f7c3b583af06d21d9e17d82be863f0f3403589bb13b20ee417d8359057e1c4c3a7840713fe189c764865d063207c415582730ece0c7a3fac86900d61fd446089af136d230643487f505ce01ac46086e186be1b82460c86911821fd24e9c2e707662cf24d7c9d30766237a460c2e707660f7c3b6876b1cfe211c3f68ec1148d1fd603589d9142e0ee47608541133e1fac3fa8a0d1cfe39c48a384071d4e1fcc50889ff0266230424c84f71e25267e5ae8ee50d490c4e1e0831290770d9c63c87f286271ff440283131075262e3248e2286170c2c4fa486980d621a44fa4475885e11fc23a486990d20d644c580f90c9224cc24889691b3d262e0e68ec90cba)) (q (ReplayFast.packedGroup 6 0xa1c5718fcb200e06bc0988019225a02a408a8b9516620d145e94ae381f2300460e811515c62eec5cc8239009602da577d007035e0cea54ac6bd0852271e8498059150210c4548484b87e2026c1d4852b072e07a43d8809301520abc00c84b504111af61018b5885370ea429583a50a4e045408b80a90032271c0988fcb182d080e0f485c30535026e101809b04aa09640f487030b921af2398c04303222f2a35ecb590d7a2d8a101c20316991c4601190648e071a8434f83f115dd1b5e66a8bda84071b5c101809b04aa2c9c54a4693872e0e7c2bc83e70d251b5e04d82590dae1a7c3ed8c2c8daf026c12a8bdf0dae026c12a8703164e30fa381c047013608ac34f869d0b921c4419a870317961bc4783867f094a0662381c19303222c4457a870316351c4634f869d10951b5e04d82550d7b1a5c5ef466197322ea4218c69f0861026e04d8b428a231a7c62942b788361cca04dc2b70f8a3a64101809b14e208ac5488a810d3e07e475a8a7921062a2a15bc203013630e4540869f15220adc20d8a79086317a439842b784561a7c80f8eb5151506662d884291fd1026e04d8e990f8a30e411585b10852144204dcc390852026a0b0cc0b17ce43a456f409b97621a7c34e8cb716c62ec461c8b47008a33cc3e586f5003a1f1c78387c50b620e3415b822b1fae1bf42e981e306a2008c3828fe90e662f2c33086d50862026c40186bc81371c4404d819902c21b5a679c5b10456144266ec69f0d3a32da664c5f5202e30ea65bc32f1095310e8748f6898732ec41318b5897f71a7c3464bb19762080c1374bb197ca17745d84be58b8617da14dc6a10d3e0fc414d4be18bbe09ba5efcb2717c52f3e22483fc979710a48644bb198862c9e1cb839f160b1a741f386c889b71a7c5f2420384ae098410184db160a2d9c88f8b26974b10946004b27964e14842938b3389d61a3a593c41508362f3c5c8834516592c165828411160a105c6104b0584061eec26d4b01884a106c5f347bb88362d3234ac5c90cfd136e1328b588407099410184db17de1a5420a8c2c89b7080c132822b160a3a6412b8b9d177e356c028878718563f5c15a8b67098e136c613469584ca305c101cb051ab63a64130825704561a8459382031602174c3dd869516652ce62f483408f771eec59d8415165a01443c38c2b1fae0ad426384db16711eee2e986a10d2b013c1a282191fae2f7c5f082b522a1080e115825704c22c9c3dd87c71e0e1a542e685d3040632da34ac25704c22c14593869f17622c045b38ba50bd2139c34a4ba59ab608ac74c8fd704320ad434786a1098e10245fd4b0184ae2d0a101c25707e200d4350869f0a32149c0f485ab0b92080c5d28733160208d40cf812509be41a25d8cbb1082e2f2a5fdd15117e92f2e12b8bca9763095c5d88ba900a22fea5e5cb4d00a22d0a5e3c6a11f252ec684c8c20964f2e2c5d88345164e2f2c5dd84e10d1d2c1613082650d3a1de461c8bbf17621a5c5e385c917962eec78685b1094a0ffc25c802d160930e61328257045609843e28b590f77332435087bb203e3e4c5ef47bb87e21a84295869f0756148428c81e90f7619542d585e5203e30e23ddc5c70b921eec2e9869717491eee3dd8cd58d2e30ca664cf4d196f17442e98b90995b176411687cd1d36046a5ebc3c717ad327e02b825b0121327614a81f48e97015c01a825701210bde122829502361d2c17b4c8f8ae6135a644c8910c2e221a642c5db0bce09b207dc5d301f5142e2af8f530c7e3a042854c7d8ac60f440ed4c6f804616d41ff4639865e18e2322c3c91d521912636c051016d315e029808e803b007411b901c8da700843694c3b808a08dc03b4c2b8bb23e423e9c44900521f4c80749f78aae1dc44fb4c1b86b60d7445341f383e627d260ac5430975304e2b08d529813152425d4a5d802229725ecc0c10559169e1e885a697af1b1435b4bc58a8613d47444963879207ec4b14bb3a30e18a4350901a974f0bec49a4ba19ede2e025cdc5df081d2e5e367815c96f70ee40e24a1188522842111c2230442163c86d44cd8ab2133255cc53f183521a68748ab8901708e440545538aa621a22d1c5430b452dd61d3800d0c260e54157429180a20a425b9c05b20e9119e0178faa83db07b42334169809205a2595c3b316552cf609684e891bf109465048d191a233cc68282bb19f1234646f88d11bd10efe1df86a8838f0ef40e34ab1876a2ac259ac00f000e0332595cc79038d12d60a384b4964708546f74b079dca1b62581c00f000e0312577c5ed0b552bb682584e89577092c1188df8954b106c6474a11883a383a503ca11140e3282550cc8908363212544c58f1e210f2e1e586ba94ff112465d4a7582520552539c2e30ee909361268c08948f028c1d64a418a0212f2517cc571aea08fc6b1424d94ea09341288bd8942f0ecc0e34a118852107471e4a07883632524fbc3b507bd27b67a685090e0912d625084b489e317142788630864f0f2419345a5877a0ba42d249e786020e941818bd693b30ecc1ee40bf817e00624e5c5c721f112d6180908c895f12d42574945879225124e3c03314e6024a4ddc033067d26be0d481a320dd25d602c80350121216e01a8aca86530ca442d494f83660cb40db489f86be227a4a4c949129e08cc1258c7c929f31bc11f8dca9293) (ReplayFast.packedGroup 6 0x23da126c47d00ea184c04d829b049a00d402c8975022a21c44258a890419093623e829b00ea16bc009809b0fa609342c38a5b0c722a3c2f88f070f8e407c28685eb152117c6009809b0e6629844e38a648b0f004c2d787d30c26026c128901f0f8e3c1c63784a50b0e18e45b180130e662be4009809b0d3a0cb44a145878026026c1d48397055e1e0c563873315360cb4889424d8be2093404d829b098a18d41d4839f05a6161a14dc001169901d6000829b17e2026c03a8a7913960a1c1598ab300521b7c5f78bb50026193421e87050efa1bfc4cb8adb022a216a03ac09b05662acc01486df17de2ed400986a104a2041403a901f17ea19347c3843d17221c14284c77b187501d62d8809b05662acc01480130f8e1f2c78386f507fe1fe403b84a50316010c596813d00ea2c2a14dc01301361a8434f81e907e2080c2848c230566171c55e87030b562efc0148b9d0b9a179461382bb0cfe2a1401a805912ea0a6c107467f846e041402290ad187514262848fd1168e143611c8b428a13004c04d895c88fb00045f38c1108623002000c00115dd0ade3508f9680031a8423e8f9708fa14242218445056e108c3268c23000213ca284c2b70957108c25544f38d420ea41cf86430c92179c16840018002026c38584f3007214345c582510a1229b2286c0390002026c11f823914e214260298111012113ce5558239154d11f623e82b70846193461884430957004c50e447d88c2004c5104001856e108c04d847d0cfe00042e182b701361d24608400188fa00040168133056e108c009809b0a32149c28685c9098612ac2e884f30d223032279d0650a1213ca255cc051852110c25589608a1b11f415b84230136143433f8c048a1b11f415b84230136143433fc44312c914362e88001056e004c34f869d0cfd11f615b84230d421a7423e850d180d19fe7e284a5095619fc606447d88fa1eec000813308fa21b4009809b12ae12ac60f447d856e108c23e864d102a308a326c6a10d3a143223ec5d1101e000423e864d0ba2004c579869189563f12326c69f0d3a1a5223ec00102660adc21180130136146429384c30c9a1a4427a895312b611f44aa46918b921a8434e862918461a446dd464d894a17447e24001856e108c009809b15de4284577809b0d26434c293851912be12ec15b842300262bc400044f38ba23d32000c09b21a613cc55f84a500261a845578a65065a163c2e3911318460a1c5e088130f8e1f143e48f071ab61d341ff83f90002205c7be8c3108fe402c3264aaf8136434c57984f315ea0acc5574af597b61a5c6114af3813630cc1598ac6957f16c42dc8c2889e7129404d90d30076100c5e4814f15e613cc55f8af5056616e461944f38b86004c04d85210a4e426c450874909e625640b38b3a95eb004c04d8abf05662a1c5e0804700463fa408591b295e7004c04d8af18886254a4afc95f15df0adc5a84ae780522f3a4afc693056e108c350869d12be110c57385c30c5220562e1801301361a8434f81e9178220542d585e10bb62e7c39d8c30957f170c350869d0c522afa573c4450886026c8698ae7155e026c86982b317b633546114aaf955e2b1c34b8abc95cf026c86980130d3a299419685c7128630ca4afc09b056e108c00989528d270adc58786930846004c04d89528d27026c2218445162e0acc54d42b7856e257c57386930d2e2f5211ac4c704691a4e573895f056e2bbc15b869295df1a5c5f14ae78dbe2d62571c047003e064c03c495f95c61f6e31e8b6a856f2b9c66e82b70c7a30fa15bc2b716cd17ae34f87da856f1a7c3468ae70c7a17ac5d68ae719ba004c36f863d15de257c34784c718561e1478382b692bf2c5439987791ab62fec2f5895f17392bbe04d832d035a0e02573c01301361a7c6108cdd183e2b9c588860114c92b9e34f87db17321ccc3bc8d5b12bf30ac263868e9287257c4ab867312852b8e60f87bb8b921eea54ac7d315790ade61f82b71639299601d90bc8f77026c34f869d21a61eea49cc2bb127121c61d483971df91eee436867e8e8318f45fe401380261b7e04d81dc8d7b10845a8463d8af21a743634423813614ac28c84590566115a009cb590d7a004c5a6842314c9177615d8461139111be23789c880271af45a6841b0d7a18f4029805700aa026c00985dd03ba2cda2eecb430d421a7c0f486df15ce170c2d585dd15e11b7e5a6839f07520b441cf852103be1a8434f852703d22d642e185ab0bba176c279887116bd18f601a86bd01360ea41cb80930c7a16542ce820d041e1b7c41c82af16aa024c2ce86df072e0e9457781351f8e1eec61746df872e0e9457a8b0115de3f1c5f78419180918f629583a9013600d404886df152a005404986bd072e0e940f48af5200e06bc31e912d0e82082231ec09b006a024c35e852b0752024436f8a9515ea06bc80386a1072e146434e83a508b22b8c579863d0c520aba54ac839022a02a236fc09b006a0e9429381e900322a545aa41e383c61b7a57acbeb08323002571c09b07520e5c104820f0b8e0aba54acfcb200e04c235ec3f10d4214ac1d585210a3207a435e8429152a1954571805915212b8e35e842903d22a542128ae30d420fc429085190a560eac32a8a9095c707a434f86a107e216ac2f2870301360ea429583a50a4e00d44ba8093041a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a643e8816108922adc7e4803115be024c3e6825b172905864b089310c36096c0b087cd1729040e2da8001016e3564221898f052e2a8c081822b04a208e45348b6f00ae00c428680928207000434e85f521021f1c0168f0715fa0fe419884a50c6502de2da802f052a463a03ac0010d3a301c5bf8c23005e16f4122842500ea02dc7a687c71e0e3d041d581f7094a040a05bc5d31b7617ac5cf407587e2308c00086a10d3e172c61980750b9a174c2d581eb173d01d60008b7f0b7a00bc7a687c71e0e3d041d5867103ed004e8d38b6b00021a841d48397073e01d42ef82b7002618f485981dd0bee0b6c11582670b7e0aac5a384db183a2de45cc8c190bba011405b44db800229b4534879515150ade2ef8c428027177c26d801320c62eec80883a9073e0b4c00083970556307415b8c01084e2a0215bc62b132e0a5415b8939173d18ae49782b7132d004e26d80010d420ea41cb8521073e146434e82670c560b4c1558bbb183a000435e8b7917322a040098c188d7b00046ac8b950d7a301a3caca870d7b0aec14a897c89b710c45b340b7852a02da009c295002501d65b584db00ea077215bc22d048629b203ac2670c7a2d341d4839f056e0b4c3ca86bd14fa29b403a8a708f2b0ea41cf82d30f2a2d7a26dc6a11f2e2dac26d8b4d03ba1a7429083a9183a0e7c169852709d20d44364879514f20dd41bd89b294f3290c31f89ce93672eec20289b305762e624d9c8b1174e26ca315c5bf0d8e18ac31482a908aa15ea339c02f1e0e3d041d5867303ed29ce08b8bec93c700cc02a819f011d1e5e513879713c5120e2418e6e94c3126427a84ba838704f40e14a5b87420e4c19b4145848a0a4c0a240bf87e202ec05f4a2f9a8231640c68d148cab04ec32a4a1187e2171c8e3404d87e2013400149cb939611242218cd2939739342228cd8938f28bc4e38c61046e359a4e3c251047231524dfc38707b9256e1d98834909b0f4c89548418aca0fca3dbc4270832316a1f8c8410a6a0fc4426424981a2092229ac5350f6d1d5667e87551c4523ce1e78ef0849323cc612423d972608c41258e02845f08f41178241048a08b46f9422f92b608bc124499780022de24b0c0011ab20a545dc495f848608b41228c7e8f5f1ebc757495b9bce08cc703495586e22caa43ac8751931254e1e2893e928716c4017824521010fce07383f291ef11142218cbe90eb106c655487194fe3672436c74120763b6242dc13d1571212e00083a9072e0aaa40dc58b027a2c921f4cadd07d1205e63c81c48e7b10a45524663875e198c39e48158d9e005a3c8c2fb06b21e42404cdd91b9e08dc63947f9876a3aea3e9c54b09791f261da8b8e8f770dbc539479d8ac213a23c1c56109d51df61e890dc8ef71a74364474988aa18b23a0c3cf1eed1c2e2db8c9c8d230f4c8be4595883636921facd8d083a317a1f9c3d31d150fc61f883f507e62d4c5a584190d210fd61f88b4d083616545ac43f38e160fcc1fa87410e921d2e2b785750a5d1d261f88595083d1d061f983f50ae215dc297470b8e161a446d74711852632b2385c3f10832365a2cec13d1a3116562ce85950bed1c0e2148c928dff0f240fd8b831d6d1bce58385d48d2b07940f386f88d231a445a78b510d2a368a36fc3d303b51b5e0998dc88d2b15d42b788088d270f0c1f5444787821c543f6844708151a462bc8b690af215b42b98b6b10111986303860b05ad196e2c785990c5919564a3813d113917c602b901488570104080842b00ed010e02185f08c9b356c82d45f18042064412380788bbb35cc62f80ff19c916be5088aa0844b111411245878b6a2b9a20fcda51b32107c6c6450d835e40d46d642038b6e080a284c5430af5137604b83e7078e1b1a255c5b3048a204a23ec6071f4a18a2211c9730be628aa1d5c02f07fd0a6e2a38bd684070a5412081f483d3043c2be409b87823afc40840758bba2a2a009c045021608dc05b40018536000404d84c4800300040f4801300ea0a6c10183ab0e223c1c3e3881b0cc10eae5df8b9d004616d4221810b0a120ff20f4c29b040601d400080130756308c01185b103d22e7c5e082f5847e174c0858cc883d30eac0f4869f0d420a6c1f8847d186217942d585c9186601d4011820318460004009809b0f3a1c2c15a842317822ba4085804100ee1bc43798f070e9a1ccc17a8c19162e0f5c36b81ad070511f61d5829b08fa2e7c60c80650bda3c4426e8dba88fb0eac14d8203184616c403a8013008a1f045e0442388460a6c101807503d22efc5e0823f0b8e1c0c5c544238536080c03a800108f2108c128864d18450eae00084790846193203ac29b000211e421180750756193454343ab88fa0fc4350852b0756148428c81e91832171c32a8c2088fb10545b3424d835e024a03ac0010886000423c84aa80030004009809b08fa01d4309824d0b0e14345f78a850b6a2d1c3d88a950b5d143604d85c3040629e432d8f7310e214345fa458788fa17c400085868be309342f88203177e2f1c613801301360ea41cf8fd1173a0b4c49c45f184062efc11b8fd1173916be81f8b5e849b11f4000824d0b0f1d045f5424d849a11f45e38c3d0c7a307207dc23f008a03ea126c24d168d143601a86350026026c1d48521073e1d2c565809117222b6c16d8055058626fc43a81df01aa) (ReplayFast.packedGroup 6 0x8411685bd05221bbc3948779008207d43cf8ceb050e10f453442918bb2014474c8fd704323e0c6de413980a236d42d9864d027231a401082f5004e0a446d041399b6a19342ec84671b4204e430c464d883636d230ccdb508360a4666185b30bb201441168a7f18d200843f78e990c320e3467582b502260274078805b1a9a193414880788fdf16cc3f74a7f8b66176411687110fdf1f142fa47119d323fbc37e8cea88cf08b43f78ceb0e22330c0188fef02221ca43bc84668eff3a746e04711845a089216dc117022a330c3888cea846b08d469080dd0e521cbc6d68d5b0efe30ac16c84c7094a069427f423585b61e1411a8c2a94fb29c453bcf6b1b5929c65388fc11b5929c66a683451b0d29b601f8f8b0b9529a608980ca94c302842278f50944f0cbc84b4a238016001c0c24139848a04e2150c1bd08c62dd2000c0010541070e29d81c28e63094c3984703884a1c0a00ec0450039279e1ab8ba68b9701142e545a789ea169a434c54314c1074e2af81d289b70e6c26d452180be21a2228c4510a410a461168290853b0edc14e44d18aaa134240fc2e315310e8e1d189e68c970d7c3254027804e207a194c0010651136e1d484da8d5b0f3431386ac8bc70d6451142bd857a342c15c8e04828b1a742f1410982120512511c2fb028126d631f8dbe849309244da4a1b82220aa2508c04f1fae36f24daccdf19ce0aec67049b38772101a2d2c36f0b4926be251911c933713e45b84997834606bc276498f876614fc0e249438cba250a4b0c3b3128925762b181da8fab08b41228e008f2b14242a1913e8f1f1e5465f878f0faa32ca4a2cdd707b913260b784c8854b0ecc152494382662f1249cc0af038124c631f80d91d050af631a8755057a0aec67b483b8abe09d48ac4809901220ec6f68231191524be6f182391b9d20fe6ef8e090526333241dc243045a320241bc15f0281208616690cc902f205c20e84271a61205e6268419189d20361dc883a8fab0a5465a47958f1e35741498d768f1f0a6414b8d568e873224439447d85ae11f416840c7801e001c06346d587a2458a369c16f1d451b2e40681ce8d7b095c5d5468b801e001c345469f8a7e02c459544778aaa1204202847683af0f4c07381d68d17158c28680e303b11a0e1b891471ce6276233ac3b522160f7a287c3b3015e143c0e3467384f60b4430e8a110551199e1d988168c7b18fc3c746318ac61f9c1f881da8c571d0c0e745f18e2a1fb475545eb811606e22eec3b306e20a9663c858a85430a8415283ac8b9708dc7eb45ab80520ffa1d5c09d006e0fc209fc2ed136a45e2015c02b1e0e3d0409f83aa80830104345456980be3cca080cda119d6040463445318a6215a2002cdc9000a102a2d3c5612089165e2a2848b0afd148630480a108750fc61f88e8c8a330fc42d3451187e225120f7c3f103dd0d1e1f883468a1b0fc456644f387e229da26dc3f1143507b61f881ec88fb0fc48e3417d87e205f2232c3f11e2d118e1f8912c88c30fc47cc445787e219d2218c3f10b5500661f8801887d30f0c1f443f99e620e962cc843a872f0e5c68284631c7d0e5e230846519fd0e2608a8aca85e7047404742db824a067c0198388856f447c27541e18a42149c2888b3282c3146434e8527097a18ca081c9f9130a185c4f24013873e2dac0098397160901d60cf8682807f0114369401396d6004c31e8b5480272d1c0098b5900ea0004350869d02c2356401785bd048a00fc60585cf02060b6c80f89430f8e10f47838f410c620eac0fb85c5094a289c606410380023564122802f07520e5c14382a90f5a1cb47a0874d0f8e407c5808ba5085229f40188059035e040c0478b9501f20aec179403f8002356434e81e114fa10a401f82870c5e1b2c21e82b50f3e1de474c82b6807f10a40008d59005e1a7401f87ad087a1ca423e8e99056a0ade1c6843083c30784350839f0d3a192415b859723063be431490e9050e10f4580803e83c300041d4852b072e146434e83a482c301d400083a90a560e5c28c869d084a05840f0883f056e0e9622c9020856f0adc27983f100620e942938111013a26bc04742b780a613ca0f0cb5f07f2173c21285b10d421a74122894321d610f43e387c51e82046c14386310b8a2d8c0178f4103ee3c1c1d581e10d3a19cc3338a230c6e1b520b0c01300ea10943508161056e115c7c38a8a88af00045348245005e16c4350869d0b9e407c4a187c7087a3c1c7a083ab023607dc14386310b8a19c454742b7856e0fe60008b3e856f042c00981610faa3f445a64161884a0004136816116de09144ae4161884a08e44ae410387e200c41d2852703d6096c2f88057193e4224098912c80eb146429584570026000403a81030b960adc0b083f91ab20b6c05b43f982c2110c2128a1c82c300041d483970556058215bc3f10a3214ac22b800107520e5c15586a10d3e17342d582b716fa301414a844310410ade0f585d307f22e5422188368207004c03a85190a56115c00083a9072e0aac15b81030ba60fe42188443131e0a545c385eb16dd10c660885eb17290fe621282db96022e942188c10856f00041d483970556004c0b0cb7d180a0a54221899a820716d428c852b08ae00041d483970556040c20d842516022e942148d5912c229f401782450f5a01640d787290e5a)) (q (ReplayFast.packedGroup 6 0x10f40cc84a50b6209446d68045102636848da8dc4808b174402387c50f96356c37a91c91796131c0c584fe805b1abc0b6402b84960acc6af40299afa1f1c3c286f1004e31a4011801d1b6a16c4128901f008236f467590e91b2a011c2e888131b5a10245e58da1098e062c28085791b89009e00e8db5004e35ac02b8045005200ac3e3901f044e36f2015cdad004e35ac02b8029200e34840168045003a36d42d887cf1e0e3d041ff8733094a37040288d87035e0fb4450802b1abd014602b801d1b6a16c47ac8d5f1b8a00d42e4820d1fda0a1c2f388c91b7a1a8c35786051b7500a66d680271ad600a46ca80451afa00746da85d104ae357c05b8dbb04b6361c34b8dc11b8a1abc02587c7095604d46d0404b9e0e3d043cf82d9023610f4252828709e1011600e8db5008a357c1228d7c808b009c6b58057003a36d401a8d7d019236b2017c245019200d46af40298272009e00e8db5004e08e46be4027805e357c00e8db50b62009c6dd85c71afa01146ca91d71b7a181c0258da100ee33ac0148cc3054e1d22014c5b10dfa01442e987390f12102439a8f070ff611a423682b90052026407e85ab0e0a078c3e18537092e05ac3d340779afa01146ca804b1b4204542498dc50af236b2025c01d1b6a174c2d888130f8a203c3888cc2808b35f4025804519d5012e00e8db50b62012c3e080ac808b35f400e8db50b6243a46de87c1009e07d2013c02f1abe00d400e8db50ba616c42fa87c70f8a3c1c74c85871986009c6ca804504c235f46c386fd068a33ac6a6811114ed011600e8db512ea1ec40888da11afa202c6754027803a36d42e985b10bea1f1c783858719861f143888d7c803b077400e8c69004e09346b5404384ce077200ec0271ad601146c3801d083a36546be80211abe170c2fe401d808a361c0138d6b003a010c6af85c304c635f42e58f731b7900760138d6b046a1ce437a87351e0e009c6b580451b0e42fc1318d210e66370431c8cc3003a35f2022c0271ad60114011823b0086357c06d80770e6a1ce478386f50f1201e46d6818b032606446908d4d024a3fcc79b8d951b8230ac73085b90aaa0ff47f4842f0a6e129c3d740db804e35ac20e8d951b5a3fcc03ec3451a9901de0138d6b04760114011807d0ef21e046ad86f700f201dc6d6818b032203e406e8d4d1fe6365461584c716e501f603e8d9501b642e46a640db804e0d146b5407d8086357c0138d6b047601140118b6516ce0d143c38d4d056a01f43c586f7048e01e403b8dad1a42062c07c803b024a3cdc6e085b91fd212940ac83250666036c06ecceb01fe35f206dc05b01b603b203ec0271ad608ec3c382b5068a30ac730807d1b760bc45fb407d8aaa008c2da8c6f07fa125c29b842f0f4d010e10c80278bc20774115825f04b209746348d5f1afa361c0118027083a36546d68ff321663534675819108661bc47a085bb0efd009e06e8d2103ba09646af85bd04be31a4011825d1b0e35f411581eb02d2365402380271986010c3788f071e821e7c101811b04ca10f46dd82871b42042c03e81811b79010e011804100860892132c1dd04b2357c2de8d7d04be31a40b48d95008e009c661802304ba361c1158203023636ec143845500fa29a46de831119d505a60ee825f18d2008c12e8d871afa09646af822b02d21bc47838f4105b2080c08d85bb094a36ec14382651b8105a60ee825f18d2008c6be822b008205a206ec1dd04be31a4011825d1b0e35f412c8d5f0456064c06e872f0dea10cc675824721663652123c41d15c5037612380dc82173684634810b1af909967e98dc4849b099411ac02f1abd08966a683ab19d508660178d6a82733f446b540c98456093c06440db81e2075452340c9849a361a01fc26503b900be6be8021804231a406d8ceb007e368408a802e807f036c675803f1b2a03248748dbc8193036c675802118d208b42eb80c9044a330c018811120ee29f46da40c9807e36540108c6900b2109409c402f81b633ac017802118d200fc6ca822d216640fc6da80c90f5a1ca474c8a1103eb353484c8dac81930a1c14a82931b76330c22a80c881b70084634802f007e365402c80db1b42202c09ccf3d1b69036e0108c6901b6330c025803f1b2a08b481f81171b7a3f5c39a8f410e16046c6dd828708aa032a06dc04b004231a401f8d95045a21543948e991fae02b681f8dbc804300fc6ca8021015a36d42ef8dad1e7642cc6a68ceb01b603fc09c8cc282d342cc67540ad8b7a011401f8d950ba610a405b81f50f8236ec15a80ad1b79036e15c803f1b2a08b40b4870b1b7607d406d8db483eb08b42e98429071a3a643f740db807e036c6ca4169857201145b28b670e521cbc74c86f51fae08640208dbd0b9a109c6d68da114c2103c26b8c8f08a6123209cc02f057208b442a809902d21ca201fc03f027210746344139807e04e42ec8051045a00bc2de84191b4236b416d8fc11b0e07d439a8f41213e1c2c08d85bb198636ec1438dc108aa196c74e41f584321f341a282b519d63534029902f1ed500fe09c803f18d2119c6d082db045a29c411a8d8704ce068c04a403f827217640288021007e36840fa8cc3004e041433f85b714da0ad46dd82f11b7900fe01081390bb20144116873b021636f401f85db0de21bbc7a08e990e1608643808dba83eb) (ReplayFast.packedGroup 6 0x294051849b0a5d0c364a985630a8a1b8c1e88377061a13ec74f870915950c361e283d10376238c05280a307460eb2102c88d040a03a417a80eb111a0f443718305139e28dc3da89ab12a645845918970840b273c102892481d303ac446846901d20ed42a084830a1e19d41ef86130ed61db438f87150fda0c3450b8ec104f602ac848861d12020e3c3a7448387a60c14010447f89f61302074c0eb05ea11a4446847f01d22424502886b0e421c543f688290816204476089890156184c84889d681d3158c1e98e8b03b603a406e8a0522821ff43f68ea11d82399432e89d7141613ec3bb447f81d60bd4234888d13fa11fc48488a91bf511fe058853d0ac60f4c74581db060a03a406e8a050ab610bc23f91410ffa1fb437d8ccb1c4e384c7508e65092a00dc2bb85790cba12fc50540b3935628dc0598a4288db13ec28444698d92192453c8e2287e318cc6bd83ab8cda19ac4f5438d871a186a192cedd0d490bd61f88ad914a2223437083250a6622342348a430aa2120c3dc83c10e2a1fb435486ab05ea102c6e4865d0c260eac05581330ee511a631784911b3a28dc30b89aa885710ac47d80d71235119e33689f288af21646fd43f18d8e0fc2075ca5511b6115c075888d08d22964233446983fe1dac73f91411339119e1768522861b0c34478446585de25c2231c55b0d61115e075888d08ae0bbc1da897106ba20842a0880d03f627ca22bc0eb076a0f7c3b58e7f2282290a229c1fb1ced10ce09880188863290c435892487fb2b943b6438d8fa21eaa075c8db01d6284a186c86b133903ae186843101d61ba449240eb8dc603440758c7d079e22340098a29071a01b41fe908713561c1c4b84431911a0c3421980f314f2192421889248867158c1e88c7d1166238a102c9790e42081451b443199ce10ae06980d5138910262a087f287ff18d435843fd955a06121f8c64914f236fa186c53507e2294a148c29106190fc644688d900d61c6c4f843ab934a15ac51e438d8e3627ca199c9ab139e201c5214325890e28a2110d161044201847fc43118762211c16f8e7485eb43f4780853085e30ed416dc6bf1ce620d216cc6c51b710ace29f88a9142d0a8609d836d1d61046e1e8856502361df2149c09d03662c34018801885231b9c40088468237046c0ed426581c6037c00c425d8d9a005a12cc6c502b9094e2a386c50af907a62a281e90af509363f687151b92250c75040478ac2011a123c0b70979091633e8ec8847b2ac43fe423b802614ba10cc541043108d659c84ea844f016404742038266080a112c68f004107de37d81f684330ed433389431289081638a8dfa840719f45e241ff86e227620fbc7fd228d07d61b886ca83d70ed41ee41e383c6035c069891e83c7272406a88fe83bf036c0ef41a5807200620ccc429083a391a0c0c5070a0a132a0bec3af027631e40e0416d86be0d941ac88b682d7361420d8d8082d3151c35d4159846e090c6e84139827204ec0a188c4827322e409e89de826b0444607404b80960a8208dc04b0755042e025868a8203012c31840bf809602fa07ec04b07e103b6025851881bb012c28640db809613ca064c04b02f902de0258464815b012c23140998096115a03ec04b08610066025801880f3090c6414077846e31da039c66d1c49015e47b887080a308f45c98dd3047e3792025c59f0b521a340104047893213d4276404587a60512020c1ff104900be2628aec805b153435d402b905a451a011c20503dd00866be801d804200746da8023085231a420d8d9500b200bc6d64021803a36d4011842918d210946d0841b1b2a40fc6de80591b5a00ac6c380211abe00d46be802d0e6a1f3c34b8dc51b8204d46dd900f198620e408b82571ed601f46b5402d803a36d4011842918d2106c6ca80211abe35f481f8dad005a137c6a68a111ad617b435e402d803a36d4011842918d2106c8198d94804300ac6c38023003a36d420d8d951b5a10a46348021034a35341a281388043008c00e8db5084a368420d8d95085231a402c8a73198635f400e8db5004610a4634841b1b2a40fc6de85b1004100ae00e8db5004610a463484251b42106c6ca903f1b7a01646d685b1035e29cc6be8cc30db6357c010d09f00420a4c3968d6b0e9a17b48d5834119d500a601c8f9e804f3f441374023804e31a400e8db50b6200a47838199094a01146ca802b008e012c6e0802d1b76161c66180510bea1f2c37a80231b0e1cc46d68dc51a9a15e427e4023808a3654023801d1b6a00b46dd80231abe02dc6be4023808a3654023801d1b6a16c40138c69009637040148f07005a36ec2c38cc300a217d43e586f503321294011832f23020102028c01d1b6a08ac129824b1b0e18e46af402d8096370400e8db5004e31a401180291e0e1c1421e8199094a00b46e2404b805600746da802718d200a47838199094a1a5c3998dad1b0e37146908579035a140a020c3411afa01046754047803a011c6da402b80563712023c5d3027100ae0138c69003a36d401180291e0e1c146d08445198641946dd802b087a06642d880471b7a173c2fa87cb0dea10ac675809d0096357c01c807280973d0400e8db50b6207dc3388dc10d5e012a015c01d1b6a08ac0154047804e01146ca90e90202047c44240459afa00746da802718d2008c0148f070e0a))) (q (q (ReplayFast.packedGroup 6 0x1e32163c8011d221ffc3ad82c683e307c40f5462d815a0ab2312c55f06be1c9c35f80d10ffe201416a875b0dd6084c4df83488c37207c3b582e30c3517c61e085f08c370d6c1ec460b854e09b22eac83318ad0b36166840e83ef125c0fb45c5952e0c7a199c7150c3500a601488dc85b30ee48ac402980520ccc2e282d9116a1b143a282b38566226a2e2c29b0d72171430983c70d3a18b430588cb115e133c45a82750baa0ef4389871f0ebe0be400683ad07a2234c7a9889a899f1b14267461b8a7e285a199c61b116a18943b58e7f0665186e30d88cb1186215c326c35f0d3d186e23885c191362a5c312455189d613bc24f8eb5158112a635785fe88a70f3435d829f11310c9e1938898888f0f3431185c10d750c4e798834112150b362b482198bca3f4416a402991ba232c10c802911c21bcc457429181aa234a014c8cb059a238442b8dfb01621c4c575871f0c260c4c44d86e300520a42189c857021a25e445a42cd9196238414782cd116a192446988470c7e1ff42238d9e859b11c4086889a824721b47d4400582460012148c29111690ace28588d28433232c10c88c310ae23844e9883101621a7c45a88af15d6306c1a9827b0c26114c45d42198432230c47088dd08e21bcc45a88af0566236c8a389f70ffa0c4c17188bb059a07ec45342b391c211c445a88c311a614f42ad842f108e1ff438a87ed049a1bec4c78b810952235a10cc64d1136086444d8bd111b5086610c88e10a7a230c46986f30566142c56888af015622d4570861a8433238446e88c3117615441a982188c9b233445e88950c77157c1784603a28e059c3d445cf8b9e180a31bc599146518c60738a9f03ad18ae78a80ad079a3ba4339462592b6230a30dc8e10ea6230a2eac5d5115d186607080e5003118360b183650c55181e043826c8c0b18fc48f45d19146050c44e4491800e1242218c49908610d9e0de871882fb0d9c0be45cf8ba203e42e742a187720a82300c4c7044904d6029813486533b6413d83cf16ea0f1419445fd909621722fdc18b0ca917d605e81208baf09f413f843a8ba700cc08c45d1937a0b844c645cf8bf60bb44be45bb801a16ec5ba45cd8bbe13a22e5c24b1bb5094612882371c05090e12882431bc90af615e8754857747442e782bb1641171e23082a884df0dec1374491801607f4248402984f60f1401445c38d66187c88e45bd80b63c6a2ddc61310c5035e06b88e886530ca415445b989321f4a2dbc5150a2613aa2dac3d10c8e0e041f345b38b2618022d8c01502a516a624c85a90b3e023a2d7c5e91e0916ae13e80a8895b1abc25645a9806612f22cfc05500b2354a2cac1fb05e915ae824856a8b0f3f442b54519855e1464314456b97c209bc5f2826881ff33a46bd80ff18cd00a63a380290555154646b88e1133e22ea0c8c191189514de13d83c51d2a1d1a0c3c18718bd0a162c78284839b14a40e645338b2a3632298c1bd1e7108a6824822909dd148e06980d7112d00761e783c51f521d0400e8ee91dce2b244ee401d879e09ec4408fa90022007228cc2af0b8e0aa20e6c527039a0eb2287c71f10f113f627e8db68a1b0ecc1b8881a8a1302942974507893213a40318fcc8a030b9c177894089fb106c6cb4431879a145424f86b708623c2211ac1770aca08d47dd404584f60112279c1bd0f4113c609c8d2289973f446fb44c186fe05b46c144ad855e0ab401d84608957172413644a78c1a126e052843a892b29ec1544491860e166c7f644878a2a425223fc7031c7111a623080a883bf0f4c0ef4199833221d2233cfd121d23bc2232c015094244721c6c179071910c63118684885710ec2d085990d190fc61cd8c3708c1036e2b283d31d16076c0bd80da87bf0d8c68443bf82f239aa1d5c0f51c150e360b9801885230a444694333908e234a186c05f003101e603c8dd285eb296c724833c858b07ec75b82ad0d5e29ea0e4c4510a5d02de2af8354808322345098041086202ce38f876b12b5010650982c5000222345218041016e192a020ca430ab61a741e68ec90c4e010433e89f30ee20c7a020c1bb0c9602cc0e483d304f6010441283ad03f6194a162c88d142628dc5218ad5165101f6311861f00f9081654b895a816f02dc4d5401d9dd20c1a000c0010d1e00720e4c465142503ae17d8359095903a631d8637071902de1768a128167273c1738a1281472ffc83190670bc223ca000ca5501d2028c1e780eb111a000473c846711f226aa039c5450ae208ea000c0b300e603a405183cf05ea03ac44683c504f645748b2800101860fc427d89991dd23b9c340820f055611543ca4001878a3b648b283cf22ba09ec3a382a9011218940008a65058a11fc1f840b3911a02cc07480a3079e0bd407583c504f6457476c9165040a0fc427d81c9018e220404e80b70981072613d83c50e8e0aa42e38a65098101ce07580e905ea31f405183c10a82223403990ff061a290c4d59141015e1ff438a87ed039239941df81331496197423f430d8ac60f3c76c89531612210c0ee85af03d101ce44680b301d2028c1e780eb060a0f1413d915d12a6081403989f2840b445c44c40a3814622340798649085629e467d40a3911a0ccc07582f501d208140098c7d02be1b8c1e883c5061a028c1d58ea10fd61d5c75189f28147158c0dd854511c6) (ReplayFast.packedGroup 6 0xd9434c421b86be23020f9c1f3029607cc0bb80850365077e2e78d7e82fb00dc2e940ed8a92091a073c085035210ca064c23f19dd002e0058007031102de02d8f490105018646f8c9a809f36742128db0808b0024411401d809e0f3402286271d9201845ec86ad0736007419783e6803b013c02280610d5a09f413f839b079a0304313861d0a9a25a43248bd91d9200740c580c920fa0fb408c80e301ce02dc04c80ed0b6a2bec52040ed92f6098c12a80ed1e6617ba073c03b01fa1ef428f81da816f062c2818da880c3013c5cb8045809e0f3434e80b704e206ec0be827b109a039c1e98045130219cc1688aad017a02b42f3821b00c201f40ef83270a260f2a0bec271016e00740c5804f04ea1d140be822112d219246b489d1042a25ca145c0bd10c909d605b86cf0f2600740c58bc3053a27fc506853f027a199c50a4271803a1ba4493417d879a07ec1ba82c505ea02f4138830102f909c61ba8b49073639ea0bec155053e19f416287e5015a0c0c040807d043e44920bdca1513a20b8c4b940b7809e02dc064827b0376213402281d71dd225aa064c01d01920a3400e40b7816e27d2064c6e9120502de02780b7003a0f34138817d07a215943be85b503b630dc06f817b019202b4043848d024105f61ab827502fa23f213ac3b90ece11d438988ad122d09c600e89e714a1029e29785c3014d08f62eb852e816f285400e8a3907de27d200ec23d003a237402786ad04fa0e6c31380c1055a3b241e6861d20fa3b5c1f68a270232001c3de81dd01ee147c211864716121a3c72e401d809e08f4014801d0e8a44cc6dc809706ee02da00ec04f047a00a400e915d06ee39e41cc83d1056219241388927148a274451c8973085e18fc06c83631632110c7194271879a1abc19c82a70c92249c52289d1147225cc217863f01b20d8c58c8445199d007602783cd047a00a413a80bd003a09c413d83cf22ca0aac10782798b1e3b9c5194271803a013c05e80b9079a09c405b91770c8e03742a981db0a261aec44c8273051509c6027837b12a619244938a4513a227d42af863f108e0d643ff8e0b0eb6194a00ec04f01720f3434e86130546188c153800d04e218941e79165028a00740728111015a04bc298812b0b8606cc2b384d9004109c613880b70c8e154c13c427186f6022c134913704e109de2a5845284eb013c1e6823d00522dd413a827685170b644fa40b7924e27444fa80b712e509de11e802904ee191c112427993a227d41aa897284ef249c52289d1147227d42af842f0c7e03641aa8b1912e611e48b9423d809e2e5c11e427584f60f3c8b28537055205140058491060e3ba447941f3a2fe12d41324137966a091a05ac2191e61013e05a8a15009e04dc1bb915d13a207cc4b9836304ea249c3238a450c921a3c71a4275816a2854027813703e625cc8ae89d1135a0b742af8275179a1b0a13ac97313a22f3416341f3935a013c09b83bd016a28548ae89d104ea0ddc1e3808b127e249c88c87fd0ffe200c37c86e51d0207cc1a181d301b229120f9ca2b0ad61cf434d4137809e26b405a8a1511ba04dc4b9836103e627441e786e9124e18c41f9884103ae09cc2a78a5102be1afc0a0802b0ffa1ffc1c386030e7e1d6c24b834d149a08e411987d9053d07ce4b982dd148a156c31f8654826f013c05a8a1506ea39ec84383d113a20d94493911902c61ffc401875b1d020d340e982c305720a2a027c9f5135a02d450a8299062225cc0f9836b05f60c6c4e8804f124e191c0eb883714a1013e17d836b076e21242af911922b21ff43ff827904ee1d443ad8319062e0d2c1a4866f009e085c09b431b85f61bb41ef4311816a285414c89ad13ea0edc1e39165127e274441d8926853327d446e89ad076e0a644e88275148a156c8ac429993ce2944420828d88ea249a145c3ab1c1905f623a89b682eb0e1c76140b5816a28e44d682990622249c1e980e7076205f48be81d714a205d40b880bf224225cc174835b0ee905f61eb88dd06ba05f44fa82a516da29320bec8dd06ba0bec14683b103fe05f43b5828b0ebd0c461af89ad07620c8214ec2a514990a361d883d9051a1db214cc9ad13a20c44522428d82760bec3a8871503820c5c18d8299051a0a7205ac3d7087a08f4225853f016a2552225c3d70d9e10f411e83710a7e0a9440689a70f26260a1f7c53f10190cce26683ef0eb108d611a917e85fb0e641d0830308f908f611e8a38826f04dc2c6848905fa0c6211eca15066600a42d2844b14ae249c29e86910c4a294435a823d228d189613d86bc8b4b1894225c3330d9a1b621ffc0b9015a0e3403f81b686672854014833308960ffc2d2444b876625cc4e882e3089516964b985a51359112e1af844a866700a4370833307ff1894315892686670ffc493869101ce2944890914701560ccc3fe43ff935a0ec41ff46e18d9e1b664e88649136a2912312c3b307ff157c312835f07fd1af60eb83d301ce05c40ba8631015a4482359c07f003118ae0eb83d301ce05c40ba862a8d57051c0a5801885630e6c1cc83791691079e19e86af056107960f281e70ebd1a960ee819887770d641dd45238a4622c406a88928d2f057c346c5571d5e1e8c87e468b8aae1e94757467f8a8e1b142bf42df84ea0b7c7494675986a1b6232ac2c70d85194e1ac82d905f6)) (q (ReplayFast.packedGroup 6 0xf443638692826b1b346df410b89f203ee238810b22fe05dc0f9823501be08a4250801904ea0c9c0db803b06fa181c859846509dd03be349836a81131394215852e80bb0d9433582210ed205d43ef405382e605248b3401f945e31440c98d0e80370034309807b003602245ba801f0e861ae42a4401f801a184c8d1401b861e006c03d8737037a06fc00c8b03001a184c1d38395055607ec0a980c700ba014c02f800d0c260e9c1ca82ab04563b64131843d15ee298c5a08b4b0cca2d5c00f85d913d901ee18781bd037601ea00dc30f037a06ec00d807b8c32039403d8003006e02fc014837301872bdc531818d163d006e1ca83cf07ce0034309830f074e06f41ca80d1079e006c2dd8b750556030c09a8639009a07b402e805f01de081c31c80ab1ee60034309851b072a1aec0dd89c7086d03be5ba80c3001a184c1d38395055606f429482b517fe083c0a98239061616b407785fb0ba103be57f8b1314be2b1407d401b837e06ec07781bb037a0c3c1b9800d0c2601740298b0314c6006c35c8089001a184c296851b08ba1d0a00dc01b168a08dc5a0401b8376133400d84a48473207411c800700990c3e187837b06ee06ec1e781dd00920fdc878843f051223ba1fbc30f06f60e9c1e782d312760082187c3cf072a0f9a11cc81d17920c3c5418a6b047229ba1ddc5051df5008e1e483ad068e008c05e831a86c3365c20e8c6a867315041dd403d815a00f400c431b87222fe2073c1a301cd086e2b0857f091e0a3c5078a0107ee27ea024c4330092241410d89f906361b544ed431b88660124482831b1176086c4fc85470c0227cc348916922fe26e423c80d1067221f424589e90c7a279219cc049120a0c6c45d860113e61a444dc82e70c9627a218dc37106360f5c0c5837f13de062c4b3431b87ae10cc19c8361063627ca1b0c33908f90c6e27a84c08437086c4ed8433009224144f08c7d02be12244f989e906363bfc3ff91468437086c45d83610913086c45d86a300922414219848913b631f45ee80210b663ec44f784e109ca3052244c21b117610cc1ae81ff054a12243b6421b891a086c4ed448d8866012448283c1067227bc3238c7d0d2e27ca10dc339043627ba19cc049091a2412024c04906710d8634189f2809301241b080968093133c4fc8433009221f4147872701a20474055840b0e2639fc25f914713e50d8626789f90866012443e828f0e4e034408e80ab08161c4c38f811f19b606bc1b044cf8866133c4f4850b137114d629a896882f714d40bd401d8a6a0072014c5350051108e29a84228a9b14d4785454b8a6a21222a4c535111d14f629a8a568a4714d452845138a6a249a281c5351429137629a88dc89a314d44d644cd8a6a2292252c53511d9124629a897288af14d4522434f8a6a274210ac5351471040e29a8a4c816314d451540498a6a27d425288bb0162150c02484fb0afa14744f4886b0e421c5435384dc816327bc0588103137102c605889f30922129445d897901a61c943918e910eb644cc4a5821505ca05bc1a7410393de02c44f984910a7636e44c29179099a1c4a058c53513ea129445d80f90ac213e425f857d04a615144fc89e50162115c4dc8db9019618bc0818cbe894b27a443587210e2a1374099813d13de1344252853513ea13d42dc44d193d221ac3918eff0e4a1b9c06a89f302ca13444f044dd8a6a27d46e48ab913f22794362815d130a13661de8938899b1c7c43589e8897f14d44fa86c5094b14d44fc89f5092e27bc3198bdd0cd622ec27c8daa892f09343fe9118892314d44fa86c51dbe27e2024c2250a6a123448289f509f6150c252818b105e126424889db0d8a27e41e085410abe17c489187210e2601240e74491891a0814482448d85c60892244c24d13dd11f634188ba88cb16cc7774139829e19f425f410982720422229cd35083634c2084ccb11a26344468b81091a35112e3b681fe888b09ec2c4861c88870024003829d01ed10de4778ba312ed0a5e1c7907a80d714d40354295907e0a5414b8cc6886b43fc79990330f3606ca219c53513e90fce056812087db19741efce311cb901860308429084e392a1ecc3d912de19b44a343d98cd619c44a64325864a446200bc535002d097629a825c876f30d435443b18a6a20521d5c88b05da26a21c3c85705da22ba1b5c381012d0d8643c816311750d6e8198f33069b017c08c434b8c4e423a1a1c60511fd0ce610289da864f05dc0d943218a9612ea18ecbaf02310bd605c827b053a12d4056838d00fe253c73b40ed85ea03b218dc555063907161bc81c4853b02f414e4247825e091a18cc69d0b850c5e1e48594862306f42324307822a2eba17ac1bf05e90c0e0ad81bd204d0c0657d8f1285eb1524297843701d9026627b84990aca05dc2758fcf0bd206ec34e883d086a026460442e389ee126411a42dd911218fc43d428d80162cd479480cc817702ec14680e5017e452400c42d989c2008205dc28101c210dc05d80a8858f180400042c3879e1372121c2c304863432161ce210b963232158c0351375094665782510fea38820c8c18f03210a7e4208224853b09ec1e491c08533148c428428d823e047403f80be84eb021435941d180a6024a0e2c08b224901260e88005809200140e242718b362a72123c659060d08fe1c58c568443) (ReplayFast.packedGroup 6 0x13e05d83cf01de11c478c8077009e021c09085790ae209346a98224809f421c2a180bb079e03bc08480e1000601dc8b186190252013c09085790ae2004c297843b0b42164434084ba809f150c05d83cf01de042430c8127210e11c478c80290006458c03b862f01f20f5c08a80131f7a0eb41f2814305a6097c12b8153009e015c0b382f682a7244417b8d4a828743c47738f65042209aa084c00300ee0f3c16882d71102047408c821d210e15c4043864302a604a48c240ef8292053430c9121110102ee1e7916308e200dc59a80cd002a038489e8881210e054c1bd84fb011606dc7738ee9051a1a044344077879e36e404b83eb07220e4c077837b017601dc0848149029a18644408b35063904266dc83cf22c6025c1f5839101de02ec03b862f06f60774349911303520e4c3cd83fb049a06643c7897f01d6264203bc28f012e0f3c077858109f606bc08f80d109f20dec166869322c636e4104847100ee27042f081990486042203bc2cd079e1a4c31981a7102e01dc0d6820702862532103cf751b8506b647589470c1e25ba0d3c63302121e5c404410992ae239c19989588177122c2cb80bb0b0214740d381ad026103be1e783eb072211c419b80ef1e4a04242a2848b0b2e452c103851d0306116409880be82130a3c084424d9e5e3cc2084c3cf07d603bc792833707261a4c04b8db922c60f5c084824d1e7a0d642a1857f0a3a3bac261435986c213c2126c12106b20384066803908e23f0c01480f90c0e3f44114862f049a0bdc488913109e10bde69f8d3d05ee3522084c3cf012e0fac1c980ef06b20cdc1c8847104c2099c04381110c3204248988183204504261e780290d260ad4084830b1a6e109469c435985a2096c08f433b851e048219bc3cf0d26055c8988224864b055c0c3431f91de25b41928976845b19b43388a4e80f3151c00e407784a2441c03c8b8d045a01da104c2091f7200d40904295852a2d6a187c11b126e185c4bb430b8276012217cc2f90836106472a42f99c76109472242df8ae6135216dce29083a3242159c4f50b4e195c6a9407980f237c2125c6cd131508ce0ab83851a59079e3c9838303cd08c615988b4819303246248cf5046233c2064c0c9188e08cc62240c98496032215fcd5915761e6463d41358c9204d2152c515210908a63818228849b352c631818d1a3908f65ee8a1882cf059c0b1891484730e0c19b42359a32317c0c68d46845311fc2138419192d086e3008a28842b0e9c11e42078a2e4152101c48722d1033e2a280cf227502a613e80b9015210e428c41f780fe021408b811508d209d208dc05d0c0228da02ec11b0052085402e8a3b07820d943b48a35049a1ff48a08a3080bb017410a8561030a094c500405d842a13d451a81851402046c01481f7147601740af816318fa24620fbc1851402085427a85470d8a086a0c2c1f7147608540c2811b00520dc40ff82a50ed628d473f86bf0a0a20343338203009107de0c2811b005208545ee8a35049a112a0c2c185146d054624c8f190979046e0a882150c0228dc3238237123228ec08d8497146905460a88a37140206161d9855705b5054610a8151009228041d984f9040a2464348917f138603441af861b12ca0de46c141518612054410a8a01030a08dc51d86470c1e24620c2ca01146e0bec3c8891906b2085441b8c7c82a3012417d835f07660c7c3b586630b8a0afc51b89190d22270a08dc5410782399433587eb076e39fc51b91190c8e2462080c01d0a7900ae08d85570a92081c42f802b1122131c36a887f0202222c2a385630a760ecc69d835f0eea451c34181f70092454c3ff8857085a197477f83a31d5e057c0ed83d310f6173c3dd892910cd046e2a4802b1122081c42f811b0daa21fa08dc88d0236054442b411b840e217c348811a82a30404185411b840e217c2a4802b1122151c8b4917f08f20344015889110f60d7c44482dd0ab60b7c58c8873085e221c764865d22a504062a4820710be00ac4488101023621fc1af81511da6156c44441518a92081c42f802b1122040408d83b310fd046e2b182528203152427d8857040e217c015889109ea1b540a8887e80570404015887f030a222c08d845e830b1524103885f0b4644c442b81518d062232080c02b0d461b22015c02b009219b4114885706da04ec2a087f0805700ac445820710be08a442b854918fa057c02e402b8a9200ac0809131111904062a483c10a8200ac4468101178a1974354811b8fd639fc8a0888882031524103885f005622347de84790932150c1e086e301a20f442b181bb0236054408080db014a222416e86490a5e01cc2ad914116322b0c44384411cf900ae11488570a92081c42f836507860f042a08c7d0dc6016c26383b7126a00ac0c2865d05f2049419d83751ec108a6103885f07a208a473c80488453081c42f864716ee2232103c229040e08e4446830f078e08d43b1887a840f0c3c10385490d8a0daa11cc23910ae15241878207046e0dae3078890861f081c2e2887e83d7058c33681ea86171774445423988ea081e2a480490abe081443f820711220a6c33e888b0992223411b8857027a183211bc56109f2094a0f5c3b503d61b2c1dd876c846b24c444442299122081e2a482071116125c5e8888c840f0f040f9cad121f9064e00e86c682eb)))) (q (q (q (ReplayFast.packedGroup 6 0x231a087d131002d037606e914f0436005c11b80dd226218cc3cb8dc281bb0374085c6c5002d0376516810b0c8e28a41e08541002e158c63e815f16ee0edc087899313c20ddc1e1865d18fa05c41e883050dc6158c32381bb0026254c55481dd01ba0fc41f680a5075a15d427d83a2821f1a2c33a8a1d144a043c236410b945a086c36389132232125c3fe916d144902c62b080b0811302245168541076a042c00b83d706be0bc44b0866711822fa42ab865d026601045e28a1e81130ecc0a080890216221432681848113005c0a98a2102ce28942ee8089118d059e12289e106d22fa20a9c10b1da2192c510415189ea3c4a085c10b02830814489410b8436288408588c702770d741d98be88217005c1eb810a811b0d9411091530fc214140464135a262086a097cf33001e00444d74123846a00a200fca2f0322007a081c6890051039e07384528203147c2be40e7884a106469940d98aae0dc476940b189ea07a2044c5630112086a035c06b0055028e1e280a2813308b4024408989f207a2016c4f90365008e0258022802f005c26e802d0dd2144a016c089002e137422b802d069e211c3fe87150ea2213c15084d10cba022400b84dd08121fcc29e853f016100b6044801709ba279c29184570ab602641dc813b108200ac35f87fd0e2a1d4420489b303820a8429e811b015e19741e3854d005902c6764811a8133022400b84dd01320d3c1d8802b0162279c420852281630ec401581010112140c00b84dd06ae07ac28940998112140c1d7801709ba0d5c15a84570a6a118a044c049011201ac015801d013205d42894099802e1ba426e4089809201ac01581010a06005c26e87c90ed639fc8a08456802f048c015801700d6012200bc12300560ec4044852302460ee417d802b002e03641a8837b07c612442ab91470282039c1aa91590ffe20040af8ff9069e09cc3ad86e701a20d2422b821305a618d423b80b081130224323851301b20dec24883770092048c015801707c6157c1aa8289069d0226091802b01b20d44281808900d601241d783dd0ed61db434f871f0e2a046c5ae810308ae0264435851281130224091c12300920bec0a8834f024604d40244123825e007406c835106f20ddc368849102a6048c441834e824703641bb850302020f0400e8351025e048c1bc815307b61dac73f8541221e1fe4334865f09221b442a582b502ce134430a842303ba399c70182170f7e1f5c8a0864082cf03641bb850302020f041a8837902a60ff41ed41538a061244080817b05d213441e481f08247192409186010a45054606c83510246148c0a0815f02de075c289412f844a0074091812f0d9a0d3c06c813500920de481691010a6a39b209ac339020104be00e80d906ee0dec363849110ee088c89382428247040406c86910a26048c1bb860f0091048e28181010d2218ec28940e797a2144a06cc22501b20d3c07385030d22081428940e781b20b0c1a740d981ce03448bf851301b2115a073c2b50a6a048c073801d056a2cbc28986470269039e01582e70a06191c28980e7165d048e07381230c8e144c15a8e8f1002200c7488e810596074c32483451c15048e07382b504960074015806b0a0601241d783530d62156c22b40e7856a14d2044c25d005501de1b6804880bb0cec02e807f079e02241268076811301fc1e783a107260a041f382750942039a03bc4f90ac20214045831d060e0384152838d09d501760a18077011213fc2bc805c8113089403b8013067611c42b0805d0aee045406185511806015400a81bd0111030e10c841280bb01ec1e791630c5e015c02e4089830605fc0448b3c81830c94014407b879e458c1e2827b1db2030c03d82a904c20954884844505a501ee00983cf22c601dc1e280c3210e3b641bd814302ae030403d81530b26184c006802904f60eb41238845002204ac0918613001a01dc11a856f0aea072203dced901860dec0608029017a050c843815704f60f1403b8471079e0aac425826104aa0b4c16884a700f6039430c83ad1e3604bc0a84153805211c43098629001a1a843308609159216f4088824702a31d2c11a40c384f60f3c00980c322ba054c0a88bae82a701dc00980c322ba0f3c13d82791db20f140a1847102a601ec0728467075a091c0b381a7036604ac32b879d0311069e2988a6521ae0aa20b3c0e104f615e42b78575024214bc06084a70c6e10ea0a9c27b11022a7c08f879b0af206ca061c3cf04f609e476c814322c60e04556829d0652055430c80c103da2ebc54f80290eca030c2fe41239db209ec1e281230db6286a0a8c085022214da0a1c225051e3ef2084c68f05f103be6cf8d930842319205dcc511a8a10846a1404f8176150c02783a700ee15c41d482830502122c21d852f09320892027c54300ee0f3c8b18471009e02ec24585790ae203bc0148109210e050c11a811505a2096c34441438a86060c5e2815104e2049e7828506821300a4183823503062a7c072815081df01dc00985710af211c41e7915d01de0c1c0d981b9153e0f9403d80e5075a093409582b3031103be1bd85ea809f013c24580bb9f7a0892027c3cf0176013c07289870231013e05d83cf22c601dc317847107ae03bc0148f19009e09e45338109200a0482084c47101f215e42b88307049a07746a98a0702a5) (ReplayFast.packedGroup 6 0x128c342801107aa008a03bc01d051e015a02dc41f0111015e00e805b0696038c06f8109024201dc08d8079079a1a7427f856122961abc02b8125010202b4188827f08d6431a092c11b00ae02f4044802903ba024c1b28059070605aa090c079003a1b148a64109803a016c04581dd011201e409040e78c020dbc4b840df80b60d2c071801d00d201e47d0857b0b02158436280e701bd01de071834b003a016c03c829b00ee15ec2b0812501bf042406f80288213022c044903303ba0422092c01d00f201dc2bd85611f42038c02d834b053601a4073c72b01ce00a404580892066077420f40e7830a351c286817e80ef01e41e686bb0c26003435b80e30696016c00e856f00ee00cc0d5815514ea062203bc077003a0f3403c86b70ade038c02d834b0d76187c14d869d0112039c090d16920660422073c613001a039c044802909fe0c44090816d02d200d44998bbc82430d94185838502f608ca073c089010e0204045802909fe0c440568019023a1bfc052830b09ae039a03bc079079a1aec31186b70696016c07c82872022010c0ee8f650456022c18b825f00ee00a2071c34b00b6007403c83cd0256048407186bb0d6e1e540b281dd007e04940438081027302b42e340e380b60d2c0958121202201e4223802901f20a1c33e80e30972010c0ee85f70456097c2ed8077861601dc6928d2f1a4e31b469440e3869604ac02d867d003a00a40348079054a12f409980e28257016c03c801d08da13ec045808500fe14742c08321027212f433c86af041e05243164121803a3ef402d8079079a00a408d812b0d8a054c35d8157011240cc0b284c3093a048400e8079079a1aec362805b02da1bfc0b4803503cd05b615380ad067a02041c14169823a1bfc0e84165803a15bc309800d0d3a12c425b831908a2029408e415780f2007402d8029023604ac3628153054a12ea0a9c01d1f7a14fc03480790cfa0124185807702a63e845bd87170e1e06541f7817e82a712e4044903301cd04ae00e8fbd00b601e41e686b70b021e4c25c80892066048618580e681fb460479840ef96ea077401f808701020aa423085d7062212bc27f40e582ae29d410a8eb6814f2dd403c83cd0d3a005424e80a681c7046c02480770a7e2c945bd40df8b3a061202dc05b00f2018422387dd00b602de1fa808880b7016c08f407b8c460f3417e8239190a2b4a02dc01d00f217d402d91690449016e071805b003a01ec14f834b016e0dfc0b681b10306137c0a98088816f016c07280e10032037c05b804b079a09ec1a580790d3a0d1c0f782cf01de0c4427f40ef80b602dc070827b053e0d2c00e83cd0b22166430f8169055618440de81fb030617e40ba40e381be02dc02d80e50096038413d829f0696007403c83cd0d3a038c0ab844303de006407e8a750a5e10ec3048169037a0aaa071c0df016e016c07280e10696007403c869d22d21aac0908569017a04d41818447074a17da06fc01d0177158411240b780b60394070801d00f60a7c1a58079079a13ec27a82cd026a111c2fb85990876060c05b856f0d6e1e4c25c81d6816f012c03c869d095e12dc09283f280b70d2c00e80790d3a04ac27d84f50ad204d422385f70b3202ec02d80b70ac6037c0ea812108763acc05640bb80f204d4223801d025617dc2cc834b0d3a038c02580bb0ac6037c0ed812108760e6405684b7204502ee04484fb005213d405d40e3803a04ac044834b09f600a427a80e30177192407780bb0686059453c412b8696007403c83cd0d3a04ac02281ad0392074c04180f700be070435d86b70c26187c2b7800d0876048429782a3028a19642519169005205540c68088838301e409581d301ee017c09a84471032020c1a581c50381075e1bf81b0838b04d404481dd224a07147ee8029031b205c05d87b7031a31720e9c0b902410726095801d00f20f54362914b044907068c085f6835b005400880f682570d2c00e8079079a1a740dd86d50ac6037c07181210afe02b40d6812b073207540e086bb0c3e0c4411241b1836200a40b68a2e838301e41e6869d0d5e0aac2e481bd0a5e3d6c094868503f60cbc0d8802902ce28ba0dec525087604c419a90c6825706ec00e8145025625720d6c39b0bae3aca0c8c0bd0321069e0fe81919e8a01120c4c015063101860308088830b283c3418a4a82ff24340b28a1282f71094695417589be04d2092c49d098501ae03c854700d502a629284a10b56006203ac03500b2447c81990110ac2049403a83c903f60244049811d227612d400c81f708c202a429282af132e1abc1ef41258af213e417940758826163c01a820f04c2166c81980592022447c03a81250b1e166c34383de80eb150c24c804700ea12f2092c3cd006a083c0ba86af0d0a0abc02385b9024a11820bac26107bd05c627e808882df1014044416786c60d9444f4153a2ea0b6a0a0c199011101c60388088826b08a404440dd940e0222058c0a50619022604489fb002e037410d80b102a63ef206ec13502ce037429c8a2481bb005c0a08c7d0ac60374014816f03d1059e00b81410daa28b209ac017026a22a436a8912826b04d40a0c9130dd2050209ac135002e050410d8fbd145a2f745124135802e0a3c8b7801702ce04d400b8c7d01ba05be16c84fe82cf005c2b181e902a70a3c247414181ba)) (q (ReplayFast.packedGroup 6 0x3b40ee85610352040402c87b1223e40f47e8841322f6163c1b3804b010a02fc08a81f7016a092432d820d020d030e6aa892c809706bc0ee81011fa2016481e81cb1d8a25d467280c3009504060808da4824302a46cc404b849235540258860820f35543c7892c820705bc6c64101813e363207dc515090e447c3c140efa0663632076c561054a0adc03c40e78a2e040205fc017035e01fc0d1913b0a3a01dc05f890f06f9039604088ee803b254400e802a81c706a40d781a3002e035c2b181db07a60e2c82840d78ac6076c1cc9051010a045413282a50261034e2ab8ed2819f1f5449740c1a23e265a044c429011101be0378088817b121404440bb8902022205cc427011102a62128088814f1074044409f88360222043c419011102062f9808880cf13dc033407d86be2fa203cc4f9040501de24580ce80d701ac1e5400587820012036c6270631019e24c850701d9015e13d83c5079e0eb2025c04b01ae2392025c0d301aa24f201ec06d0111008e227883c803f0e1c461401d85de0b944de400d879a1a7400e807900ae122c03b800d022e045400f903300b2104c2b08599062200f42be8075055a0c6c15486af04fa0854230802304ea138c01982b1070a040a01ec01d00ae003400f84130b1e166c8198059022e2dd42458079079a1a742bc84d709f213d435b85d70d0a2ef475b8092803f007400680770112007c01e808b09f206bc0ee804b02d6039c7b8404b803e015c00e8579001a00f404581dd1b6d00f634e83cd00f2007402b800d003e15e435b8f090c3e122c2b6811701de15e40b84023810e020400c401f844a003400f803300ae045408b801d091601e434e8561004600f452e80e5012500f6019807f033e02a42754023803a015c00680790ac215f41e6848b022e167c43480a70959007e00e80570916008c0068079044a15841e68115022e1a7401e801f0c3a1544601861f062100f604487e707360aa401f8532803f0034044801f008614ca00fc01d00ae122c0118029001a01e411285610afa045c5ba811500ee1a743448055007a021c16280a9003e13a432b83d5028900f601180770112059c0ee816a8047007402b800d00f208942b0857d079a122c08a81170d3a022c042807f03ba02a410a84eb055e068c254401f842a04b4230400d801a089200ac61905a90036011801d00ae122c03c83cd0d3a158400a857909f213d478486b70052184c30f800d0622019c16f801f1e6e055405e803d05520e6c4ae4015803a15840118057091601e41e6869d002a12641908215024219f40258587013e2262025c08909d23bbc503401580f2007402b848b0ac2022434e804b002a004418884f30b2216641fc85f7140d012e00e856100f215f40118077079a1a7405c80fb037206dc03e803d02f20e341ff804b0a12046205cc023003a015c24583cd005203040c38155017a00ec14586af092901f600e856100f215f41e6802300ee022407d81b9036e00f4271815b07fe281c16281dc804701dc00e80570112122c03c83cd0d3a008c35d86b70c26187c31185710af20034033852f0176037c083849f00fa02e407d80e30366138c0bc8a07015a077408c8263034e171a071c089007a056c1bc832d03ba281c2068138817315e424580df020e15c404480290246055405c80bd007a0aa41cd80e303b5048e04480e30469041e48e810681bf04a40968108817700740118869044902e619690ee8047007405d8022807b00ec0c8817c804700f409080df0cfa008c00e8057091601e434e84bd0172184c30f86af001a44d4297843b001216c205cc03d00f2008c09080df003a015c24583cd0d3a08540448277055e0aac13180b9017a281c11281230b32103418880188247049c7984121803a015c2458079079a1a7431185c91e120aac2b8821481bf007402b848b0046037c2b0810723020cc409080b6820f02242fb840f140d037e03c801d00ae122c01e80230d3a085406f852f0afa007402b848b079a1abc15782ab01720cbc863843a81bf007402b848b00f21a7410a83cd01120e740258b75001a184c1558bb70c72098c8c08685020e103c32790e0807b00f401180b6807b00f402b801d0ca2008c03b848b1fa2048c34280df06f9048e24c84b3024343fc084c1b30245037e03c8447095500f602b801d00f20f3406f86510a521474011808909161a7433e832306620cbc33d82ab055a0e6c13e827f022614443f3810903ba281c097840d062200f2084c379005208d40c180e389c60fd206fc51d0046007403c809f8d5e15f203dc9cf0d0626f2011c077003a015c044848b00f20f3434e85790ada3c24309861f0c46003403384af1eb6008c3428ff500fa09ec19782a90226086403d83790d49019e228843b014a0462011c079079a015c00e85791e12184c006848b0ada022434e8023073609f42eb8215013e12bc7ad8f890232076c07b805f06c1008e03c83cd00ae00742bc8f090c260034311861f091615b403b869d004613e418880df017a044c22882a7015a1ecc2978f5b05be323c033843100fa087c191823881bf01e41e68057003a15e47848613001a187c2b6848b0d3a0aa408c832f0862126c29740238112008c154835b0dba0662011c613001a044c228802303b214bc2578f5b1f11008e309800d0172114429784af1eb6) (ReplayFast.packedGroup 6 0x15400b402d805a005a081c103002d014e0298016819f033c00b41d59826005a0e9d061002d03b6076801683a3096400b41cda0be005a02ec05d002d072636a801680f301e400b41c7a296005a0e2c237002d01de03b80168383329400b41bd892e005a0d9c67f002d06c61298016808f011c00b41af8b2e005a0d6c869002d06ae63e8016834f0a6c00b41a5991e005a0cdc6e3002d06664158016832b45a400b41938d72005a0c8c28f002d0636828801683133ef400b41878ac2005a0c2c56f002d060e2b68016830313d400b417f89f6005a0bdc543002d05d62b1801682db122c00b416b8b02005a0b4c57d002d059e2bd801682cb15dc00b41638ae6005a061c571002d02162a3801680eb151400b401b80ea022c00d4075a022005c89d8085011601fc03a80530af501d600b8389022e40fc7e88413016a055403a82490f1e0ab40614161836a06cc045804a82af022464341558cb6003414241539b62112465e4151800200aa0a4c5e5028b3cc40a1c059069904ce2ef83128263017c79a412f817a00aa096c4f9002d023e79881190d92003459a405580aa023a095c163033504a62e48fb0824f09ec23382d0824b05047e882508247155c06340a7814e32a2047c543011e288c27a85a8824304842fb40e79b62027c6c840758826163c819811700b200d487c820f012601d425a84f901ce07da05ec0bd0235029e0538e42824316cc01040e38af2038a086c5770475041662e80a71b15040e0278579020103ee06080fb0152318207dc0b901f503e663580a71b2d03d665180891cb1031e1af9110818303ec62e40b19b46021c6cb40739b6e02a46d140539b5e15dc0908da4809f013c05480871b1d013e6c5809f1b350076469801d00a6230a00ec017018e013c2bc801c809f02c446d80c7002e1b144708073009e235a039c01707823b7c34680c11135013e05888db002e234c027889b0dc615a4081404f802e031c36288e103961c9c1188073021a013a063c0b111b6005c063889b01ea336c469802b00fa21ac45787210e4602bc38a875b0816161447088d7053619f4369804881eb005c07a856d003b234c05888db002e13fc01081f9003a050c01540f5818e226c00b80290b2e00ac03e88af11a602bc05888db10d61c8439187151dfe071c0b78180818f02c446d8017005215142b18c7d0afa234c208816f1b2d02c600b8561005203e42cb80c7016200ac03e889b026622bc07a84d881f3005c07c889b18fa008423284e1082e040207cc0170d8a23841e0849703e6235a058c0b111ae005c29d85610052165c01580c7113601f4457917901eb1c4c38f8073104d031e00b85610052151463e82d90af902c624c802902a2005a03ec07d1b72170203ec0f3053233b2039c89b052200aa02bc3710629014e1d9807c8037077408040018002041c01084650d1e0efc82081008003008400d902d002e041c07c81230d1e16cc07a8fdf046e015c0298f0d000217fc1bb83e30132370a000c123078a000407c8e7907ce026402580f301fd014e34782370ac2150c8988fbd0932014c295884b00e62eca02bc201087e2502029c68f09323ef48988543046e1584297805707320e6c1f180530162008c226829681630f145d9907d0556028406381a480af1a3c11b85b31cf23ec4434401b8036041c02b85ff014711940104057802e0f3c8b18e7904e23c14010402f9ef2056a00dc017079e458c73c810706f6012c08283c504f6028c0938561039a02c4319801b036600bc4e383d91b55006e1e2827b079e07341bd81a10f3613b444090f303c2006c02b40b1820a0f1413d8017079e39e48b18127039a041c83081290161041600b83cf22c639e408380f902560414092816104e23c1409685611f7a019c247412d802e458c0934125978a049a082c12b06f6012c00b83cf22c639e43198125020e000407c8c6701fe04145868f9b198104ae1bd804b002e0f3c8b18e7901f204a4058863318ce03fc0828995198102c60d0837b0096005c1e791631cf2041c0a4814d024e158402385b303c23ec45b080b101fd04a600b83cf22c619740928869024f03e41634125802e458c73c8098820f005c27c822481b7028406d40fb8112366a04ec10718c2027c62d401d817605bc6c54001802e120c07c80010b9e007404e8601008102762b181bb09f245f40bb917f071610041c7839b073e02741bc80b102b606cc1498f848163150c24c8d53016214ba04ed17d073e0e6c8bf817709f2158c310899b036e006404e80a51d6e03ec1718302803b03e4280801c8003005c07c864717e61b5463e800102be178c0244123824625f4175894082470b841728936820f02240538d8e81e3283c177896c81b7113c21d409d813a3e6c06d80f081db158441e40e581160772071c1930925035e8198569023d02fe6d180a9010e02fc6db40cf8ada12ba060c15f18f902fe5cd8d968097068c00b804b044a08dc1bb8c7d009202fc477860f12ed02fe0d781a3002e012c1bb8225017e15840608081009606bc0d1801706ee089405f84c5046e07741528499051e18cc04c8975019e387a05fc049046e15840ee8c7d1aa618cc04c831f010236ca025c017034606bc0d4804b20a2035c0718aca8097077402581af01ca3692025c1dd009606bc8198100809706bc0d1801701f6))) (q (q (ReplayFast.packedGroup 6 0x23441cb89c8806f002410980d10006384415c8037007e177c2ed8e3705aa11bc727403f824200de001802500b6104c00185e91ca5009606880248013000c00484cb001202a401b8fd11bf900de068800920220096001811e80130094001805b010e00246fa40258006016c0048df6802f334c0438cd0802b02a470b400f800604cc072400b8006059c0c380d68013178409040078932011a001c0030fd2000c004800b02da046c00780e3000e005a007c003001e1fa4080400f800e000a004c00302da0554791400780160522001c0030012001c007800d81c605c2003c00b0289000e0b6811b0016166400681630306038c0128013006e3f441ad814309a60c440018007011e005424d82bd0ec100de0b681550012046c005815301ce027c2248cb8804b002c006818106b605b407181550012046c00bc153013e365a008c0e3028100360068fd1001f0024080400d801a003c08a88d0801f0024092400d82da0024006807f001e00444e38940802305b42cc800b00fe046424d81db06b610340018025030e0384355810909c6005c008400d8012003408a8124801b007416a89c9032204ec4de400982da04840aa85e10322002c0068115006e01fc00e82d5007e010c4688008806f04842f0800d022a0b540b681550322002c02180e3007e0774045801d057a002615689bd12fa0dc414a40078306058c00480070876000c047400b8016060c08b8187006e2e6c06180a6806f002c0618183006d002e005816302ca045c02680a700c7177c090404d82c6059401bc117002332a40448e5e8017002c06d85990022038c09081171b6e00660448c6a8023036c2cc81170022048406e401181b616642c8816d022e02841fc840f00c645ec77781248017002c08b800d8242177c05b80e301f1002e00585290a4e045c089800d003a004404e84d71fa241341668249032201ea008c11702490036006800b022e05b400880dd009a00dc08b80dd1fa205b42718109036e003c00c837c809b045c06e8fd102da037c137804d0932138c08481b70032435a026c11701ba05b401bd0ff0159004608b80e30022166c0cc8140802304b40bf80e3022e128c0088f3302810036006816d01e900360b68155022e0034207809c801b05b40368169001614a42938117034a0272005c08f018205a40df81bb022e044c0b68127001a2cd4066803702120134023800a809b013409480dd1fa240f405a826d233246844a0412783221b22060c08f01c62da2047c0170a5e1f6c0b4406d80da023c071804f0b7e3bbc010406d811e038c0eb8225011e04bc071806d00b2103409080c080db023c09684d3025e06140718f3d1e620a1432d8b4f018211ec036408f811e042c14281210272049c2098060824f123c09c808f02160a14090862f0626104c09b81268273023c08582850242016c0c8808f02160a140908146811f023c09081390bbe0392047c14b011e04bc0a78061223e394a0a7c08f091d052e0478147891e016a047c15501ea023c2098102811f03d40aa80dd0682023a09cc0f5091d02ee05d8e2a826f0d047e8860b023104a60ab8e16824f049c0ee80e31b49049e07181270112317a093c1dd01c6123c0aa84130201049662f80891b49043e5c4815912be31d207ec0a919ad03d60aa8120818b061c0bd85a88037061c096801b005502ee04f8e2e814b028c096806b08060402041c187071a1394025407983c600aa035c06b223e0082035c12d1b19019606280cb0142073202ec0af1319014e05d802a809701d40df8ecc808f061c09084650b99011624c81d2807739440548e5a8073065404280750fc6062401c812d02d601840d4819f00f23f8c09685fe807300e4096816b03123f8c0104039807200ec09681b5032a01d404287e300b6139c1ef403b832a04b4025826700a500e6096819500ea02143f18060804b04b40c3801b00c200e409681db030e006c798859902aa00940b9817709c6011c316817b021e00ec0228119026e036c0df8016808b148404180a5002d00ee05a80e10a420fe400b4039825a076c0c3801b1fa23cc42c78155001e083c10580390076046414b83270089011e0bb81db082e018c03f8061008e3f44798858f02aa003c107820b0072046414b8045824e0112023c0fd1fa209b40c8837d07bd009601281db001e01fc0b081b7008e3cc42f48065006e05f41be81ab00ba0112012c17902c2011c3cd401980fe03d40d0801903b6253c1bb8ec70656052c0a38331002601ac09482ad004a39dc09c8113074e103417a86450d92049415e89408253355418740ad808e01fc0ed8161036e0b040568377066201ac3648e62815b1e6c799404780fe003c0b081b70032053c0c8837c804f011c2d781ac803301fc030400f8032003c0b0401980fe018403f81db004e105c031837900263f4479890ff04da163c0c3817309c6013400c821100120fe4029852e803301340fe80ad0032046405280171cc5003e0ed807f036e0de4007859b0b1e17a42f6826d00760844006868100ca06b41124065886a056c0c380df09d9003e0ed8f3100fe06dc1bc81db001e0044003814300ca09b4207815b030e05ec24c8137035a3f3c006812883b701fc06e40e59b1a021c6cc407f81ca006c03f81871e6604020ebc15506250436120824f1bc1005e086801680ab) (ReplayFast.packedGroup 6 0x5e0028046801b007c0068005002e116c04480650062010a00bc059220a005c031806c801b00b4025800d20660052006c02d0096002c01a80288017002c0068020805b0014016804d00b2441402a80851975013603a804f08aa011e4d08a0900e601c465a402d81c6007e00f8189005300144d08a09147e01cc0388046803f041c002804114120ecc549801f02450016002802d0dd200a2016c20500022822002c057000a08940c080231412177451f4023820e0072002c00500ae1dec5a982251412008c51f85dd003a0294025402380ea013401180ed089a0c04025802d0069015e0e88001003a29245ee80a1044900160ae8a4902ba028c03a81cb00ae001400381c100f9015e1e0855f0396062c5ee8057037a000c501815f03e9028e0e580010dd201f2050c1bd147d018601e813d032d010e05b8f3d00c1003e42d800e800f001c0214067800e019a03fc00700fd017602e800e80cb001c0324053800e014a03dc07b001d015605e800e805f001c0178054813f03c4007407d800e01f2011c02f0045007e003801e80df01bc007403d807a003a04ec0070ba9026e00383aa813300bc0d94097800e00bc2d44041800e010204ac00713c5024e01781b081230bfc007408f827e003a045c69f001d02260038b02810f21ac00740838b0a003a040c407001d01e6414800e80ef001c04a4073815e003a038c2ed001d01ae06a800e80b3001c0654051805e14ba026c02f02cd011601780448097021c05b4035800e00d2022c56921fe076201fcba101362cac3b6865d0c2602ac38a86d712c500362328417001900d603f803e80671f6c067402f830e0892015ce7f0ab61b040f280e88033001c079400f800e00aa004c0991a3d001e0048007001e1054010400f8146003a001c0190016007401a804b000600646a7818b012a00cc017825b031602541158171207e01645398db71ada35fc6b08dbf05763312019c18b006a000c00c80450066089c0b84045808a353a01ac0030032353c0288035031602541338044806b012c001801900160254133809700d6060c026809504ce025c03e803480d700a403a81691c3a05d403e801e80a30064016805100060254133803318ae063404b807d003e00d470e40518032000c016809504ce0d946c4404b8032002c025802900ea013e0e380be8097000c00c8d4f02d602c403980591f824004022cd89031e348a001c0450006018c0394045800602c2017c02f04c2025200cc0191b6e018c07c4043808200ee000801c806b041c04a87e90086077a013c351012d0056051800d809e00340804011a156009c00e8035002201c403b4011806a00548558011026900d611581dd004e08ac01a8015009d00de1e083b3143100d60018094804f005401b8027020e08ac0ee80dd006a00bc0168ab4806f08ac0ee8015006e00bc08380bb021a011201bc10701b90096185801c802b3f44031822b002a271c02c803500f10056031808b002a08ac0838fd1070608ba00ac0630076022c269841103f208ac00a8107030e3f440d58037000606bc11783e307ca042c1898013004a1034464804b01ee09341d08381067e40540874037811610440d580630076041c7e8840300ea08ac035875d00a20afc01b84d7026203245c4895f01120a64040808281130f3c04440519fa2038c028408b80c600ec201822b001201ac04340899fa2086416a82d11dce136a035c06b0129021e031812480773f4411590331292041c01d408380e231c203cc093004e0242033ca5d1ffd011e5c28ebd15ad01160838d72805f068c005402d833e002a013c1070011001e00180068037021c0a6818700cd002e005840300d640ca005c00b0146040a005c021001611948198170801704b403581c1080616da003c00b00c603ea000c225025a00040ee801b000207741bd812d008e04842f084a1000e02941348c410371006e84380788003009c096801b000235ca013c027025a0222013c12d00c2000c0228083011600b40e280dd06ee009c2c18647005e03fa045c083025a03741bd8377008a009c0e283d901060dec09680dd098a271a022c083025a0ddc0e281a1008a02240008633013235ea044c061000600aa043c12d0089020e09681b701ba002427381511c3501e60048bf301e6020c16e800100f23382041c649010600046bc4083801200aa033c08300cd015e04388cf140a015c48d40878112021c44b800511a9022645f82c9120d021e1b882c901a60ed449040858006123a03fc181018900fe24c8047007d00162a083c10ab2183c76f91710e4e1ff440187150d2a3a0400281ce80f701bc03bc081194101b607e8cd280b7061c275904109d900be419802e8017002c082404d8dbe08fc0c6404384be175416a403f8302049201dc01509fd00de05c80a915090056010817f002a02540c08ddd03f2027200ac0030302035c00a40258006047c08e805910dd005600181dd009d002e043800a801f000c027400b8172316a004c00f0006018400480150016340200ac00300c2002400a800b822205ac03b800a802b02a4681400b80da010a004c03f0006016c01280d70012084c0688003007e016c2f282d5006e005415c800b03120214464803b139a19ac4ea4025800600fc012841300b5010e4e5811a807f048401b8009042603442ef85db05aa)) (q (ReplayFast.packedGroup 5 0x8c000c0030002066c002856900290016001800103560b640044001800e001401e800118b9001623c8007007a0012004c007007a317a000c00100a6247a003c18b000e01fc11240078002001c491818b00ee01a400180670012042c01380eb103601241de837507d207ec47a40098002001c4918001000e2f744954007800607240d5800706120254004818b000600bc0d540098c660c2c0044007800e000c1e88e7b0091001e0c58076800b001463540038006001c0078371001a004452789a90a82023a008c3710a762a3438e87f708be023c4d8400f800e000c11e8a0e801b00340c58371001e0094010400f86e20a1c0068007006e000c0078011149e027c2a083e10ed61db438a87ed010220445c0865f0cd200ac51f4011951a04f438e80910fee117c4bb400f86e2001c00185dd006e293c2a0803f07b90036003803700061c3438787150ede162c0ff8a0e800f000c0068011141e04f4003870d0e2a003c08d8ec90cba0232003c0110006283c09e8006802300440c5802506e207fc3b7870f0041004600680030bba0dc41e681ff0ed6022c73f811b1d92189c33b801112da07ec41289cd108e28fa006c003001a0ecc1b885dd1352026c0478505018d00360018a0f00ba04f40e187170e1e001e1b280208007000c1d9818b000e060401a400781b20102001c001031600f40018041121a001c504816f001a038c0228d96801b01040b78053001a40cc6c5400d80a600f462e4007831600f40018041007a28240b780ef008228240b78c950582329a000c013000e00040068053007a0012006c013000e062c000806b0396014c04e800c8027001c01e8001031601ac0e58c6b013a33b2003c001000e02cc0434007803a00ec0098bd1000d004e009800100a6041c035855d010e1c943738017010a01d400c8a0f0932006c02d81d50806017c239842d159e014200cc001002e021405280870e421c54029810700d6072c07580830092263400f8eb900320034683401f92a2077403d40178002021c390871500a6041c03581cb0072062450780a501d6020c64d8d010092263403780190792214c4a8400d99ca038c671400598ba038c62f400382f6060404b8c5e8003000c524800d0002001400e89a100f21c5c387803d0255000e001800d034e064c085809901262da4042844d0065000e001800d0002001451f801f002e020a010c03d0339007e4558bdd1345005e38e87f714920f0487e8a3e80070034085800302be005c2878712802f0034000800510f21c8c3878a3f00c2020c455400d800a003400b8089003e29cc02580e30006104407c401f820e012c05286010081) (ReplayFast.packedGroup 0 0x300960004005801c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29596 : (runProg 6 (evenMask 217) (s29596,get4 s29596 0) p29596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h34 h44 h56 h60 h63 h64 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R (R Z5721 u56 56) u120 120),Z923,Z923⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6604 u44 44),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7620,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z173,(R Z4859 u100 100),Z173,Z173⟩,⟨(R u93 Z1082 93),(R Z6004 u44 44),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2037,Z6815,Z2037,Z2037⟩,(R Z2994 u124 124)⟩,⟨⟨Z360,Z5241,Z360,Z360⟩,⟨(R u93 Z1286 93),Z6184,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7145 u44 44),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3382⟩,⟨⟨Z560,Z5434,Z560,Z560⟩,⟨(R (R Z1463 u91 91) u124 124),Z6386,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R Z2486 u80 80),(R (R Z7435 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z983 u91 91),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1825,(R (R Z6648 u44 44) u59 59),Z1825,Z1825⟩,⟨Z2770,(R (R Z7677 u64 64) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R Z4942 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z6046,Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z6863 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5290 u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1336,Z6238,Z1336,Z1336⟩,⟨(R u109 Z2320 109),(R (R (R Z7200 u16 16) u59 59) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3462⟩,⟨⟨Z594,(R (R (R Z5484 u56 56) u103 103) u120 120),Z594,Z594⟩,⟨(R u93 Z1493 93),Z6434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7466 u16 16) u59 59) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,(R Z5823 u103 103),Z1000,Z1000⟩,⟨Z1934,(R (R Z6710 u59 59) u64 64),Z1934,Z1934⟩,⟨(R Z2810 u56 56),(R (R Z7780 u44 44) u59 59),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z289,Z5007,Z289,Z289⟩,⟨Z1164,Z6086,Z1164,Z1164⟩,⟨(R Z2186 u98 98),(R (R Z6943 u16 16) u80 80),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z476 14),(R (R Z5336 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1359,(R (R Z6298 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3531⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z5547 u56 56) u100 100) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6476 u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7486 u16 16) u59 59) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4785,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,Z5964,Z1029,Z1029⟩,⟨Z1983,(R (R Z6787 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u60 Z2949 60),(R (R Z7830 u44 44) u59 59),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z329,(R (R Z5052 u56 56) u120 120),Z329,Z329⟩,⟨Z1204,(R Z6142 u44 44),Z1204,Z1204⟩,⟨Z2225,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2225,Z2225⟩,Z3327⟩,⟨⟨(R u27 Z515 27),Z5383,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1421 27),(R (R Z6338 u16 16) u80 80),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2409 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z6528 u59 59),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7546 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,(R (R (R Z5728 u56 56) u103 103) u120 120),Z930,Z930⟩,⟨(R Z1789 u33 33),Z6614,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2713 113),(R Z7638 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z181,(R (R (R Z4879 u56 56) u103 103) u120 120),Z181,Z181⟩,⟨Z1096,Z6014,Z1096,Z1096⟩,⟨(R Z2053 u56 56),(R Z6823 u88 88),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z2998 u124 124)⟩,⟨⟨Z369,Z5262,Z369,Z369⟩,⟨Z1307,Z6198,Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z7168 u59 59),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨(R Z564 u91 91),Z5458,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1470 29),(R Z6402 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4408 u56 56) u120 120),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z988 u91 91),(R (R (R Z5775 u56 56) u100 100) u120 120),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u34 Z1834 34),Z6664,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2781 u120 120),Z7697,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z244,Z4957,Z244,Z244⟩,⟨(R Z1142 u88 88),(R Z6054 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2146,(R (R Z6868 u44 44) u64 64),Z2146,Z2146⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z5305,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,Z6250,Z1344,Z1344⟩,⟨(R u109 Z2324 109),Z7239,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨Z605,(R (R Z5490 u56 56) u120 120),Z605,Z605⟩,⟨(R u93 Z1497 93),(R Z6444 u59 59),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4693 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1004,Z1004⟩,⟨(R u34 Z1943 34),Z6742,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7792 u59 59),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z5024,Z296,Z296⟩,⟨(R Z1172 u31 31),(R Z6094 u59 59),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2204,(R Z6971 u88 88),Z2204,Z2204⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z489,Z5347,Z489,Z489⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R Z6306 u16 16) u80 80),(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u109 Z2360 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3545⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),(R (R Z6486 u59 59) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z7490,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3795⟩⟩,⟨⟨⟨Z141,Z4799,Z141,Z141⟩,⟨(R Z1036 u88 88),Z5976,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1990,(R (R (R Z6791 u16 16) u59 59) u80 80),Z1990,Z1990⟩,⟨(R u60 Z2957 60),(R (R Z7842 u59 59) u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z340,(R Z5200 u103 103),Z340,Z340⟩,⟨Z1212,Z6152,Z1212,Z1212⟩,⟨Z2236,(R (R Z7079 u16 16) u80 80),Z2236,Z2236⟩,Z3337⟩,⟨⟨(R u27 Z524 27),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u60 Z1426 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7419 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R Z6574 u44 44),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),(R (R Z7571 u44 44) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z5738,Z934,Z934⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6624 u59 59),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2731,(R (R Z7660 u44 44) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4899 u56 56) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1106,(R Z6024 u59 59),Z1106,Z1106⟩,⟨(R (R Z2080 u103 103) u120 120),Z6831,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨Z380,(R Z5271 u100 100),Z380,Z380⟩,⟨Z1322,(R Z6208 u44 44),Z1322,Z1322⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7188 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3437⟩,⟨⟨Z573,(R Z5466 u100 100),Z573,Z573⟩,⟨(R u93 Z1485 93),Z6416,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4516 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R (R Z5792 u56 56) u103 103) u120 120),Z992,Z992⟩,⟨(R u45 Z1879 45),Z6676,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2785,(R (R Z7716 u44 44) u59 59),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z262 14),(R Z4971 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1146,Z6066,Z1146,Z1146⟩,⟨Z2166,(R (R Z6902 u16 16) u80 80),Z2166,Z2166⟩,Z3197⟩,⟨⟨Z455,Z5318,Z455,Z455⟩,⟨Z1349,Z6264,Z1349,Z1349⟩,⟨(R u45 Z2330 45),Z7257,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨(R Z612 u80 80),(R (R Z5504 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R Z6452 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R (R Z7474 u16 16) u80 80),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4734,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1008,(R (R Z5853 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1960,(R (R Z6764 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u113 Z2927 113),(R Z7800 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,(R Z5031 u103 103),Z300,Z300⟩,⟨(R Z1195 u88 88),Z6114,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2215 u59 59),(R Z7002 u44 44),(R Z2215 u59 59),(R Z2215 u59 59)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z505,(R (R Z5369 u56 56) u120 120),Z505,Z505⟩,⟨Z1413,(R (R Z6320 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u45 Z2384 45),(R Z7376 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3564⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z5577 u56 56) u120 120),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1582 93),Z6502,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R Z7499 u59 59),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3813⟩⟩,⟨⟨⟨Z161,(R Z4805 u103 103),Z161,Z161⟩,⟨(R Z1041 u88 88),(R Z5984 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1998,Z6800,Z1998,Z1998⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z349 u103 103),Z5216,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1222,(R Z6164 u59 59),Z1222,Z1222⟩,⟨Z2240,Z7089,Z2240,Z2240⟩,Z3352⟩,⟨⟨Z539,(R (R Z5404 u56 56) u120 120),Z539,Z539⟩,⟨(R u60 Z1432 60),(R Z6354 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2469,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2469,Z2469⟩,Z3617⟩,⟨⟨Z883,Z5638,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6584,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z7577 u64 64) u88 88),Z2628,Z2628⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4300 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z959,(R (R Z5748 u56 56) u120 120),Z959,Z959⟩,⟨(R u34 Z1819 34),(R Z6636 u44 44),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2756 u56 56),(R (R Z7669 u44 44) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4932,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z6034,Z1114,Z1114⟩,⟨(R u109 Z2110 109),(R Z6855 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5281 u56 56) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,Z6218,Z1329,Z1329⟩,⟨(R u109 Z2316 109),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5476,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R Z6424 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R (R Z5807 u56 56) u120 120),Z996,Z996⟩,⟨(R u109 Z1917 109),(R Z6696 u59 59),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2802 63),Z7770,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z276,(R Z4981 u100 100),Z276,Z276⟩,⟨Z1154,(R Z6074 u44 44),Z1154,Z1154⟩,⟨Z2178,(R (R Z6937 u16 16) u80 80),Z2178,Z2178⟩,Z3208⟩,⟨⟨(R u14 Z466 14),(R Z5330 u100 100),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1355,Z6280,Z1355,Z1355⟩,⟨(R u45 Z2335 45),(R Z7282 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3505⟩,⟨⟨(R Z617 u80 80),(R (R Z5517 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6464 u88 88),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R (R Z7479 u16 16) u80 80),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4768,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,Z5954,Z1019,Z1019⟩,⟨(R Z1972 u98 98),(R (R Z6782 u16 16) u80 80),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2939 113),(R Z7818 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z320,Z5042,Z320,Z320⟩,⟨(R Z1199 u88 88),Z6134,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2221,(R Z7017 u44 44),Z2221,Z2221⟩,Z3320⟩,⟨⟨Z509,(R Z5376 u100 100),Z509,Z509⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z6328 u16 16) u80 80),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2395 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3574⟩,⟨⟨(R Z772 u80 80),Z5603,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6512,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2591 49),(R Z7509 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩⟩,⟨⟨⟨Z165,(R Z4818 u103 103),Z165,Z165⟩,⟨(R u29 Z1051 29),Z5996,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2030,(R Z6806 u88 88),Z2030,Z2030⟩,Z2989⟩,⟨⟨Z353,(R Z5227 u103 103),Z353,Z353⟩,⟨Z1254,(R (R Z6176 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2275,(R (R Z7111 u44 44) u88 88),Z2275,Z2275⟩,Z3366⟩,⟨⟨Z547,Z5418,Z547,Z547⟩,⟨Z1453,(R Z6376 u44 44),Z1453,Z1453⟩,⟨Z2478,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2478,Z2478⟩,Z3632⟩,⟨⟨Z908,(R (R Z5648 u56 56) u120 120),Z908,Z908⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z6594 u59 59),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7606,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,(R Z5725 u103 103),Z924,Z924⟩,⟨Z1765,Z6606,Z1765,Z1765⟩,⟨Z2681,(R Z7622 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z175,(R (R Z4860 u100 100) u103 103),Z175,Z175⟩,⟨(R u93 Z1083 93),Z6006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2039,(R Z6817 u64 64),Z2039,Z2039⟩,(R Z2995 u124 124)⟩,⟨⟨Z363,Z5242,Z363,Z363⟩,⟨(R u93 Z1287 93),(R Z6186 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7152 u44 44),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3384⟩,⟨⟨(R Z561 u91 91),Z5438,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R Z1464 u91 91) u124 124),Z6390,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R Z2487 u80 80),(R (R (R Z7437 u16 16) u44 44) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4384 u100 100),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z984 u91 91),(R (R Z5766 u100 100) u103 103),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1828,Z6656,Z1828,Z1828⟩,⟨Z2778,(R (R Z7684 u64 64) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4945,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z6048,Z1131,Z1131⟩,⟨Z2133,(R Z6864 u44 44),Z2133,Z2133⟩,Z3158⟩,⟨⟨(R u1 Z408 1),(R (R Z5294 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,Z6242,Z1337,Z1337⟩,⟨(R u109 Z2321 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3463⟩,⟨⟨Z599,(R Z5486 u103 103),Z599,Z599⟩,⟨(R u93 Z1494 93),Z6438,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4605 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1001,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1001,Z1001⟩,⟨(R u34 Z1936 34),(R (R Z6712 u59 59) u64 64),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7781 u44 44) u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R Z5008 u56 56) u120 120),Z292,Z292⟩,⟨Z1167,Z6088,Z1167,Z1167⟩,⟨(R Z2187 u98 98),(R (R (R Z6944 u16 16) u59 59) u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨(R u14 Z478 14),(R Z5342 u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u27 Z1363 27),(R (R Z6300 u16 16) u80 80),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2356 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5555 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z6478 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4790,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,(R (R Z5970 u16 16) u80 80),Z1030,Z1030⟩,⟨Z1984,(R (R Z6788 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u60 Z2950 60),(R (R (R Z7832 u44 44) u59 59) u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z331,Z5193,Z331,Z331⟩,⟨Z1206,(R Z6144 u44 44),Z1206,Z1206⟩,⟨Z2230,(R (R Z7074 u16 16) u80 80),Z2230,Z2230⟩,Z3328⟩,⟨⟨(R u27 Z518 27),Z5385,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z6340 u16 16) u80 80),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 Z2412 109),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5615 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R Z6532 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2612 113),Z7554,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4013,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z5732,Z931,Z931⟩,⟨(R Z1791 u33 33),Z6616,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2714 113),(R Z7639 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z184,(R (R Z4885 u56 56) u120 120),Z184,Z184⟩,⟨Z1098,Z6016,Z1098,Z1098⟩,⟨Z2071,(R Z6826 u88 88),Z2071,Z2071⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z372,Z5263,Z372,Z372⟩,⟨Z1315,Z6200,Z1315,Z1315⟩,⟨(R u45 Z2302 45),(R Z7169 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3417⟩,⟨⟨Z565,Z5459,Z565,Z565⟩,⟨(R u29 Z1477 29),(R Z6404 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R (R (R Z5779 u56 56) u100 100) u120 120),Z989,Z989⟩,⟨Z1837,(R Z6666 u59 59),Z1837,Z1837⟩,⟨(R Z2782 u120 120),(R Z7698 u44 44),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z247,(R Z4958 u103 103),Z247,Z247⟩,⟨(R Z1143 u88 88),(R Z6056 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u34 Z2156 34),(R Z6873 u64 64),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5308 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z6258,Z1345,Z1345⟩,⟨(R u109 Z2325 109),Z7240,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨Z606,(R (R Z5495 u56 56) u120 120),Z606,Z606⟩,⟨(R u93 Z1498 93),(R Z6446 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4694 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z5839 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1948,(R (R Z6749 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7797 u44 44),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z5025 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1173 u31 31),Z6102,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R (R Z2210 u44 44) u59 59),(R (R Z6980 u59 59) u88 88),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z5348 u56 56) u120 120),Z499,Z499⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R Z6314 u16 16) u80 80),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u109 Z2361 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3546⟩,⟨⟨Z724,Z5567,Z724,Z724⟩,⟨(R u93 Z1533 93),(R (R Z6488 u59 59) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2574 u98 98),(R Z7494 u44 44),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3799⟩⟩,⟨⟨⟨Z158,Z4800,Z158,Z158⟩,⟨(R Z1037 u88 88),Z5978,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1994,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1994,Z1994⟩,⟨(R u60 Z2958 60),(R Z7845 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z343,Z5201,Z343,Z343⟩,⟨Z1213,Z6154,Z1213,Z1213⟩,⟨Z2237,(R (R (R Z7080 u16 16) u59 59) u80 80),Z2237,Z2237⟩,Z3339⟩,⟨⟨Z525,Z5398,Z525,Z525⟩,⟨(R u60 Z1428 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7421 u16 16) u59 59) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5632,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6576 u44 44),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z7572 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4274 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R Z5739 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6628 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2734,(R (R Z7665 u59 59) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z191 u100 100),Z4923,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1107,(R Z6026 u64 64),Z1107,Z1107⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6848,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z383,(R (R (R Z5273 u56 56) u100 100) u120 120),Z383,Z383⟩,⟨Z1323,Z6210,Z1323,Z1323⟩,⟨(R u109 Z2313 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩,⟨⟨Z579,(R (R (R Z5469 u56 56) u100 100) u120 120),Z579,Z579⟩,⟨(R u93 Z1486 93),Z6418,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z5797,Z993,Z993⟩,⟨(R u45 Z1886 45),Z6680,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2786 u120 120),Z7723,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z263,Z4974,Z263,Z263⟩,⟨(R Z1147 u88 88),Z6068,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2172,(R (R Z6932 u16 16) u80 80),Z2172,Z2172⟩,Z3198⟩,⟨⟨Z459,(R Z5319 u103 103),Z459,Z459⟩,⟨Z1350,(R Z6268 u44 44),Z1350,Z1350⟩,⟨(R u45 Z2332 45),Z7259,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3498⟩,⟨⟨(R Z613 u80 80),(R Z5513 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6458 u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z5855,Z1009,Z1009⟩,⟨Z1965,(R (R Z6779 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u113 Z2928 113),(R (R Z7801 u44 44) u59 59),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z308,(R (R (R Z5032 u56 56) u103 103) u120 120),Z308,Z308⟩,⟨(R Z1196 u88 88),Z6118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2217,(R Z7009 u44 44),Z2217,Z2217⟩,Z3317⟩,⟨⟨(R Z506 u78 78),(R Z5373 u100 100),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1414 27),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7393 u59 59),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3566⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z5579,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u93 Z1593 93),Z6504,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),(R Z7500 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3816⟩⟩,⟨⟨⟨Z162,(R (R Z4809 u56 56) u120 120),Z162,Z162⟩,⟨Z1042,Z5986,Z1042,Z1042⟩,⟨Z1999,Z6803,Z1999,Z1999⟩,Z2965⟩,⟨⟨(R Z350 u103 103),Z5217,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1224 u56 56),Z6170,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2241,(R Z7100 u44 44),Z2241,Z2241⟩,Z3353⟩,⟨⟨Z542,(R (R Z5408 u56 56) u120 120),Z542,Z542⟩,⟨(R u60 Z1433 60),Z6358,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2472,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z2472,Z2472⟩,Z3618⟩,⟨⟨Z894,(R (R Z5639 u56 56) u120 120),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6586,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2648 60),Z7582,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z4314,Z35,Z35⟩,⟨Z968,(R (R Z5753 u100 100) u103 103),Z968,Z968⟩,⟨(R u34 Z1821 34),(R Z6638 u44 44),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2757 u56 56),(R (R (R Z7671 u44 44) u59 59) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z218 u13 13),(R (R Z4933 u56 56) u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1116,Z6036,Z1116,Z1116⟩,⟨(R u109 Z2115 109),(R Z6856 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R Z402 u88 88),(R Z5286 u103 103),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1330,(R Z6228 u59 59),Z1330,Z1330⟩,⟨(R u109 Z2317 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5477 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z6426,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4558 u100 100) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R (R Z5812 u56 56) u120 120),Z997,Z997⟩,⟨(R Z1920 u103 103),(R Z6698 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2804 63),(R Z7774 u59 59),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z277,(R (R Z4987 u56 56) u120 120),Z277,Z277⟩,⟨Z1155,Z6078,Z1155,Z1155⟩,⟨(R Z2183 u98 98),(R (R Z6938 u16 16) u80 80),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3209⟩,⟨⟨(R u14 Z471 14),Z5331,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1356,(R Z6288 u59 59),Z1356,Z1356⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7291 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5537,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z6468 u44 44) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7481 u16 16) u59 59) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4774 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,Z5956,Z1023,Z1023⟩,⟨(R Z1973 u98 98),(R (R Z6784 u16 16) u80 80),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2942,(R Z7820 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z321,(R (R Z5043 u56 56) u120 120),Z321,Z321⟩,⟨Z1200,Z6136,Z1200,Z1200⟩,⟨Z2222,(R Z7018 u44 44),Z2222,Z2222⟩,Z3322⟩,⟨⟨(R Z510 u78 78),(R Z5377 u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1418 27),(R (R Z6330 u16 16) u80 80),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3575⟩,⟨⟨(R Z773 u80 80),(R (R Z5604 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1628 u31 31) u64 64),Z6516,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3830⟩⟩,⟨⟨⟨Z166,(R (R Z4822 u56 56) u120 120),Z166,Z166⟩,⟨(R u93 Z1070 93),Z5998,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2031,Z6810,Z2031,Z2031⟩,Z2990⟩,⟨⟨Z354,Z5229,Z354,Z354⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6178,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2281,(R Z7114 u88 88),Z2281,Z2281⟩,Z3368⟩,⟨⟨Z551,Z5426,Z551,Z551⟩,⟨Z1456,Z6378,Z1456,Z1456⟩,⟨(R Z2483 u80 80),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3633⟩,⟨⟨Z920,(R (R (R Z5713 u56 56) u100 100) u120 120),Z920,Z920⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6596 u59 59),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7611 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3886,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z926,(R Z5726 u103 103),Z926,Z926⟩,⟨Z1770,Z6608,Z1770,Z1770⟩,⟨(R u49 Z2682 49),(R Z7629 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,(R (R (R Z4864 u56 56) u100 100) u120 120),Z178,Z178⟩,⟨Z1091,Z6008,Z1091,Z1091⟩,⟨Z2043,(R Z6820 u88 88),Z2043,Z2043⟩,(R Z2996 u124 124)⟩,⟨⟨Z365,(R (R Z5243 u56 56) u120 120),Z365,Z365⟩,⟨(R u93 Z1299 93),(R Z6188 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),(R Z7154 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩,⟨⟨(R Z562 u91 91),(R (R Z5439 u56 56) u120 120),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R Z1465 u124 124),(R Z6394 u59 59),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4390 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R (R (R Z5770 u56 56) u100 100) u120 120),Z985,Z985⟩,⟨(R u34 Z1830 34),Z6658,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2779,(R (R Z7685 u59 59) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z4947,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,Z6050,Z1139,Z1139⟩,⟨Z2136,(R Z6865 u44 44),Z2136,Z2136⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5299 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z6246 u88 88),Z1341,Z1341⟩,⟨(R u109 Z2322 109),Z7216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨Z600,Z5488,Z600,Z600⟩,⟨(R u93 Z1495 93),Z6440,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1002,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1002,Z1002⟩,⟨(R u34 Z1937 34),Z6734,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7785 u59 59),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z5014 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1169 u31 31),Z6090,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R Z2188 u98 98),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3306⟩,⟨⟨Z483,Z5343,Z483,Z483⟩,⟨(R u27 Z1368 27),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2357 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3538⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5560 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z6482 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4791 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R (R Z5972 u16 16) u80 80),Z1031,Z1031⟩,⟨Z1987,(R (R Z6789 u16 16) u80 80),Z1987,Z1987⟩,⟨Z2952,(R Z7838 u59 59),Z2952,Z2952⟩⟩,⟨⟨Z332,Z5194,Z332,Z332⟩,⟨Z1207,Z6146,Z1207,Z1207⟩,⟨Z2231,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2231,Z2231⟩,Z3333⟩,⟨⟨Z519,(R (R Z5386 u56 56) u120 120),Z519,Z519⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2421 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5621 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1645,Z6570,Z1645,Z1645⟩,⟨(R u113 Z2613 113),(R Z7556 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5733,Z932,Z932⟩,⟨Z1811,Z6620,Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R (R Z7641 u59 59) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z188,(R (R Z4890 u56 56) u120 120),Z188,Z188⟩,⟨Z1101,Z6018,Z1101,Z1101⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z6828 u64 64) u88 88),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z374 u16 16),(R (R Z5264 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1316,Z6202,Z1316,Z1316⟩,⟨(R u45 Z2303 45),(R (R Z7172 u59 59) u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3433⟩,⟨⟨Z567,(R (R Z5460 u56 56) u120 120),Z567,Z567⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z6406,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4452,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z990,(R (R (R Z5784 u56 56) u100 100) u120 120),Z990,Z990⟩,⟨Z1871,(R Z6668 u59 59),Z1871,Z1871⟩,⟨(R Z2783 u120 120),(R Z7711 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4961,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1144 u88 88),Z6058,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2159 u44 44),(R (R Z6883 u59 59) u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u65 Z447 65),Z5313,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z6260,Z1347,Z1347⟩,⟨(R u109 Z2326 109),Z7242,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩,⟨⟨Z607,(R (R Z5499 u56 56) u120 120),Z607,Z607⟩,⟨(R u93 Z1499 93),(R Z6448 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R (R (R (R Z7472 u16 16) u44 44) u59 59) u80 80),Z2522,Z2522⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4696 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,(R (R Z5843 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1953,Z6755,Z1953,Z1953⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7798 u44 44),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),Z5027,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1193,Z6106,Z1193,Z1193⟩,⟨(R (R Z2212 u44 44) u59 59),Z6987,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z500,Z5350,Z500,Z500⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R Z6316 u16 16) u80 80),(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u109 Z2363 109),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3547⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z5568 u56 56) u120 120),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1535 93),Z6498,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z7495,Z2575,Z2575⟩,Z3800⟩⟩,⟨⟨⟨Z159,(R Z4803 u100 100),Z159,Z159⟩,⟨(R Z1038 u88 88),Z5980,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,(R Z6794 u88 88),Z1995,Z1995⟩,⟨(R u60 Z2959 60),(R (R Z7851 u59 59) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z347,Z5203,Z347,Z347⟩,⟨Z1215,Z6156,Z1215,Z1215⟩,⟨Z2238,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2238,Z2238⟩,Z3341⟩,⟨⟨(R u27 Z528 27),(R (R Z5399 u56 56) u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u60 Z1429 60),Z6350,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2466,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2466,Z2466⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5633,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6578,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z7575 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4276 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R (R Z5743 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1815 u100 100),(R Z6630 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2743,(R (R Z7666 u64 64) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z192 u100 100),Z4928,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1108,(R Z6028 u64 64),Z1108,Z1108⟩,⟨Z2083,(R Z6849 u44 44),Z2083,Z2083⟩,(R (R Z3051 u91 91) u127 127)⟩,⟨⟨Z386,Z5279,Z386,Z386⟩,⟨Z1327,Z6212,Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩,⟨⟨(R Z586 u16 16),(R Z5473 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1487 93),Z6420,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7459 u16 16) u59 59) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4553 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R (R Z5798 u56 56) u120 120),Z994,Z994⟩,⟨(R u109 Z1905 109),Z6690,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z7728 u59 59),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4975 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1148,Z6070,Z1148,Z1148⟩,⟨Z2174,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2174,Z2174⟩,Z3206⟩,⟨⟨(R u14 Z460 14),Z5322,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1353,Z6270,Z1353,Z1353⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7266,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3500⟩,⟨⟨(R Z614 u80 80),Z5514,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),(R Z6460 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R (R (R Z7477 u16 16) u59 59) u80 80),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4743 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,(R (R Z5858 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1966,(R (R Z6780 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R Z7806 u59 59),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z309,(R Z5034 u103 103),Z309,Z309⟩,⟨(R Z1197 u88 88),(R Z6122 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2219,(R Z7015 u64 64),Z2219,Z2219⟩,Z3318⟩,⟨⟨(R Z507 u78 78),(R (R Z5374 u100 100) u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1415 27),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2393 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3569⟩,⟨⟨Z767,(R (R Z5582 u56 56) u120 120),Z767,Z767⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6508 u44 44),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2587 49),(R Z7501 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3818⟩⟩,⟨⟨⟨Z163,(R Z4816 u100 100),Z163,Z163⟩,⟨(R u29 Z1044 29),Z5988,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,(R Z6804 u59 59),Z2001,Z2001⟩,Z2978⟩,⟨⟨(R Z351 u103 103),(R (R Z5218 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1226 u56 56),Z6172,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2269,Z7101,Z2269,Z2269⟩,Z3357⟩,⟨⟨Z543,Z5410,Z543,Z543⟩,⟨Z1450,Z6366,Z1450,Z1450⟩,⟨Z2473,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2473,Z2473⟩,Z3619⟩,⟨⟨Z906,(R (R Z5643 u56 56) u120 120),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2651 u56 56),(R Z7598 u44 44),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4330 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z5757 u56 56) u100 100) u120 120),Z969,Z969⟩,⟨(R u34 Z1822 34),(R Z6640 u44 44),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2760 u56 56),(R (R (R Z7672 u44 44) u64 64) u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4939,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1117,Z6038,Z1117,Z1117⟩,⟨(R u109 Z2116 109),Z6857,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5287 u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1332,(R Z6232 u64 64),Z1332,Z1332⟩,⟨(R u109 Z2318 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5482 u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1491 93),Z6428,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3690⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4560 u100 100) u103 103),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z998,(R Z5817 u103 103),Z998,Z998⟩,⟨Z1924,(R Z6700 u64 64),Z1924,Z1924⟩,⟨(R u63 Z2805 63),(R Z7776 u44 44),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z285,Z5003,Z285,Z285⟩,⟨Z1158,Z6080,Z1158,Z1158⟩,⟨(R Z2184 u98 98),(R (R Z6940 u16 16) u80 80),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z472 14),(R Z5332 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1357,(R (R Z6294 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u45 Z2337 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5538 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6470 u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R (R (R Z7484 u16 16) u59 59) u80 80),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4775,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,Z5958,Z1024,Z1024⟩,⟨(R Z1975 u98 98),(R (R Z6785 u16 16) u80 80),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2946,(R (R Z7821 u44 44) u59 59),Z2946,Z2946⟩⟩,⟨⟨Z323,(R (R Z5047 u56 56) u120 120),Z323,Z323⟩,⟨Z1202,Z6138,Z1202,Z1202⟩,⟨Z2223,(R Z7030 u64 64),Z2223,Z2223⟩,Z3323⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5378 u56 56) u100 100) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1419 27),(R (R Z6334 u16 16) u80 80),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2397 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3578⟩,⟨⟨(R Z774 u80 80),(R Z5608 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6518,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2603 113),Z7516,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩⟩,⟨⟨⟨Z167,(R (R Z4834 u56 56) u120 120),Z167,Z167⟩,⟨(R u93 Z1076 93),Z6000,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2032,(R Z6811 u44 44),Z2032,Z2032⟩,Z2991⟩,⟨⟨Z356,Z5230,Z356,Z356⟩,⟨(R u29 Z1261 29),Z6180,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7117 u64 64) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3373⟩,⟨⟨Z556,(R (R Z5427 u56 56) u120 120),Z556,Z556⟩,⟨(R (R Z1461 u91 91) u124 124),Z6380,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R Z2484 u80 80),(R (R (R (R Z7432 u16 16) u59 59) u80 80) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3635⟩,⟨⟨Z921,Z5719,Z921,Z921⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6600 u64 64),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7612 u44 44),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R Z5727 u103 103),Z927,Z927⟩,⟨(R Z1788 u33 33),Z6612,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2708 113),(R Z7637 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z179,(R (R Z4872 u56 56) u120 120),Z179,Z179⟩,⟨Z1095,Z6012,Z1095,Z1095⟩,⟨Z2048,(R (R Z6822 u44 44) u88 88),Z2048,Z2048⟩,Z2997⟩,⟨⟨Z366,(R Z5260 u103 103),Z366,Z366⟩,⟨(R Z1304 u91 91),Z6190,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2298 45),(R (R Z7157 u44 44) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3393⟩,⟨⟨(R Z563 u91 91),Z5441,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1469 29),(R Z6396 u59 59),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z7442 u16 16) u59 59) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4392 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u91 91),(R Z5772 u100 100),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u34 Z1831 34),Z6660,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2780,(R (R (R Z7687 u59 59) u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4948 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,Z6052,Z1140,Z1140⟩,⟨(R u34 Z2144 34),(R (R Z6867 u44 44) u59 59),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5303 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z6248 u88 88),Z1342,Z1342⟩,⟨(R u109 Z2323 109),(R Z7227 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩,⟨⟨Z601,Z5489,Z601,Z601⟩,⟨(R u93 Z1496 93),(R Z6442 u59 59),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,(R Z5830 u103 103),Z1003,Z1003⟩,⟨Z1940,Z6735,Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7786 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5017 u56 56) u100 100) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1170 u31 31),Z6092,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2189,Z6948,Z2189,Z2189⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z488,Z5345,Z488,Z488⟩,⟨(R u27 Z1374 27),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2358 109),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3540⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5561 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z6484 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),(R Z7489 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R (R Z4795 u56 56) u120 120),Z139,Z139⟩,⟨Z1035,Z5974,Z1035,Z1035⟩,⟨Z1989,(R (R Z6790 u16 16) u80 80),Z1989,Z1989⟩,⟨Z2956,(R Z7839 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z334,(R Z5198 u100 100),Z334,Z334⟩,⟨Z1209,Z6148,Z1209,Z1209⟩,⟨Z2235,(R (R Z7078 u16 16) u80 80),Z2235,Z2235⟩,Z3335⟩,⟨⟨(R u27 Z522 27),(R Z5392 u103 103),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1425,(R (R (R Z6344 u16 16) u59 59) u80 80),Z1425,Z1425⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6572,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z7567 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4254,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R (R Z5734 u56 56) u120 120),Z933,Z933⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6622 u59 59),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2726 113),(R Z7654 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4894 u56 56) u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1102,Z6020,Z1102,Z1102⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6830,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z377 u16 16),(R (R Z5269 u100 100) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1321,Z6204,Z1321,Z1321⟩,⟨(R u45 Z2306 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩,⟨⟨Z568,(R Z5464 u100 100),Z568,Z568⟩,⟨(R u93 Z1484 93),Z6414,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4453 u56 56) u120 120),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z991,(R Z5791 u103 103),Z991,Z991⟩,⟨(R u45 Z1873 45),(R Z6672 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2784 u120 120),(R Z7712 u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4962 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1145 u88 88),Z6060,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2165,(R (R Z6886 u16 16) u80 80),Z2165,Z2165⟩,Z3195⟩,⟨⟨(R u65 Z452 65),(R Z5317 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,Z6262,Z1348,Z1348⟩,⟨(R u109 Z2328 109),Z7244,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩,⟨⟨Z611,Z5501,Z611,Z611⟩,⟨(R u29 Z1501 29),(R Z6450 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4704,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1007,(R (R Z5848 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1954,Z6756,Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z7799 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z5030 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1194,(R (R Z6110 u16 16) u80 80),Z1194,Z1194⟩,⟨(R (R Z2214 u44 44) u59 59),Z6988,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z501,Z5368,Z501,Z501⟩,⟨(R (R (R u27 Z1386 27) u31 31) u59 59),(R (R Z6318 u16 16) u80 80),(R (R (R u27 Z1386 27) u31 31) u59 59),(R (R (R u27 Z1386 27) u31 31) u59 59)⟩,⟨Z2382,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3563⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z5573 u56 56) u120 120),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1581 93),Z6500,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z7498,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3811⟩⟩,⟨⟨⟨Z160,Z4804,Z160,Z160⟩,⟨(R Z1040 u88 88),(R Z5982 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,(R Z6799 u44 44),Z1996,Z1996⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z348 u103 103),(R (R Z5204 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1218,(R Z6162 u59 59),Z1218,Z1218⟩,⟨Z2239,Z7082,Z2239,Z2239⟩,Z3351⟩,⟨⟨(R u27 Z531 27),Z5401,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u60 Z1431 60),Z6352,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2467,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2467,Z2467⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5634 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6580,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2626,(R (R Z7576 u59 59) u88 88),Z2626,Z2626⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4280,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z5745,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1817 u103 103),(R Z6632 u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2754,(R (R Z7667 u44 44) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z193 u100 100),(R Z4929 u103 103),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1111,Z6030,Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z6850,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z392,Z5280,Z392,Z392⟩,⟨Z1328,Z6216,Z1328,Z1328⟩,⟨(R u109 Z2315 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5474,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z6422 u44 44),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4554 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R (R Z5803 u56 56) u120 120),Z995,Z995⟩,⟨(R u109 Z1906 109),(R Z6694 u59 59),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),(R Z7769 u44 44),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z270,Z4980,Z270,Z270⟩,⟨Z1149,Z6072,Z1149,Z1149⟩,⟨Z2175,(R (R Z6935 u16 16) u80 80),Z2175,Z2175⟩,Z3207⟩,⟨⟨(R u14 Z465 14),(R (R Z5323 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1354,Z6272,Z1354,Z1354⟩,⟨(R u45 Z2334 45),(R Z7271 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3501⟩,⟨⟨(R Z616 u80 80),Z5516,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6462 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4747 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R (R Z5864 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1971 u98 98),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2934 113),(R Z7816 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z310,(R (R Z5038 u56 56) u120 120),Z310,Z310⟩,⟨(R Z1198 u88 88),Z6126,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2220,(R Z7016 u44 44),Z2220,Z2220⟩,Z3319⟩,⟨⟨(R Z508 u78 78),(R Z5375 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1416 27),(R (R Z6326 u16 16) u80 80),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3572⟩,⟨⟨(R Z771 u80 80),Z5602,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6510,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z7506 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3820⟩⟩,⟨⟨⟨Z164,Z4817,Z164,Z164⟩,⟨(R u29 Z1050 29),Z5994,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2002,(R Z6805 u64 64),Z2002,Z2002⟩,Z2979⟩,⟨⟨(R Z352 u103 103),(R Z5225 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1227 u56 56),(R (R Z6174 u16 16) u80 80),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2272,(R Z7106 u64 64),Z2272,Z2272⟩,Z3359⟩,⟨⟨Z545,(R (R Z5413 u56 56) u120 120),Z545,Z545⟩,⟨Z1451,Z6368,Z1451,Z1451⟩,⟨Z2475,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2475,Z2475⟩,Z3620⟩,⟨⟨Z907,Z5645,Z907,Z907⟩,⟨(R u34 Z1723 34),Z6590,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7605 u44 44),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4332 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R (R Z5761 u100 100) u103 103),Z972,Z972⟩,⟨Z1824,(R Z6644 u44 44),Z1824,Z1824⟩,⟨Z2769,(R Z7675 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4941,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,(R (R Z6042 u16 16) u80 80),Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z6862 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z5288 u56 56) u103 103) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1335,(R (R Z6234 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u109 Z2319 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩,⟨⟨Z593,(R Z5483 u103 103),Z593,Z593⟩,⟨(R u93 Z1492 93),Z6432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3691⟩⟩,⟨⟨⟨Z88,(R (R (R Z4574 u56 56) u100 100) u120 120),Z88,Z88⟩,⟨Z999,(R (R (R Z5819 u56 56) u103 103) u120 120),Z999,Z999⟩,⟨(R u34 Z1931 34),(R Z6708 u64 64),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u63 Z2807 63),(R Z7778 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z286,(R Z5004 u103 103),Z286,Z286⟩,⟨Z1161,Z6084,Z1161,Z1161⟩,⟨Z2185,(R (R Z6941 u16 16) u80 80),Z2185,Z2185⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z475,Z5335,Z475,Z475⟩,⟨Z1358,(R (R Z6296 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5543 u100 100) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z6472 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4780 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z5962,Z1025,Z1025⟩,⟨(R Z1976 u98 98),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u60 Z2947 60),(R (R Z7822 u44 44) u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z328,Z5049,Z328,Z328⟩,⟨Z1203,Z6140,Z1203,Z1203⟩,⟨Z2224,(R (R Z7069 u16 16) u80 80),Z2224,Z2224⟩,Z3325⟩,⟨⟨Z512,(R Z5380 u100 100),Z512,Z512⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z6336 u16 16) u80 80),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3589⟩,⟨⟨Z776,(R Z5610 u100 100),Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z6520,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2604 113),Z7517,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3858⟩⟩,⟨⟨⟨Z172,(R (R Z4855 u56 56) u120 120),Z172,Z172⟩,⟨(R u93 Z1077 93),(R Z6002 u44 44),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2034,Z6812,Z2034,Z2034⟩,(R Z2993 u124 124)⟩,⟨⟨Z359,(R (R Z5231 u56 56) u120 120),Z359,Z359⟩,⟨(R u29 (R u27 Z1267 27) 29),Z6182,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7138 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3375⟩,⟨⟨(R Z559 u91 91),(R Z5433 u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1462 u91 91) u124 124),Z6384,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R Z2485 u80 80),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3639⟩,⟨⟨Z922,Z5720,Z922,Z922⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6602 u44 44),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7614 u44 44),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29596 ok29596)
